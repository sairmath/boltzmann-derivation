module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourIsolatedOutputEdges
public import Boltzmann.Molecule.Cutting.Prop1218StageFourFreeBondPorts

/-!
# Original physical phase at parent-convex retained ports

For a convex selection of ordered original atoms, each selected top port
reads its immediately preceding original bond: either the anchor boundary
or a selected predecessor exactly one index above it. Selected bottom ports
already read their own original bond. The actual physical cut reader thus
retains every literal selected port phase without a diagonal assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open OvSegment OvSegment.OriginalPortBridge OvSegment.OriginalCutIncidence
open OvSegment.AffectedSegmentPorts OvSegment.GeneralCutRaw OvSegment.GeneralCutLinePath
open OvSegment.GeneralCutPhaseReader OvSegment.AtomAncestor
open Definition812OrderedCut Definition812OrderedCut.PortIndex
open MoleculeData.GeneralCutComponents

private theorem ordered_convex_selected_port
    {q : ℕ} (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c : Fin (q + 1), a.val < c.val → c.val < b.val → c ∈ A)
    (port : Incidence.OrderedPort q) (selected : port.val.1 ∈ A) :
    Incidence.portEdge A nonempty port =
      Sum.inl (bondOutputEquiv A nonempty ((bondPortIndexEquiv q).symm port).1) := by
  classical
  rcases port with ⟨⟨atom, side⟩, valid⟩
  cases side with
  | bottom =>
      rw [show (⟨(atom, .bottom), valid⟩ : Incidence.OrderedPort q) = Incidence.bottomPort atom valid from rfl,
        Incidence.portEdge_selected_bottom A nonempty atom selected valid]
      apply congrArg Sum.inl
      apply (bondOutputEquiv A nonempty).symm.injective
      rw [Equiv.symm_apply_apply]
      rfl
  | top =>
      change 0 < atom.val at valid
      by_cases atAnchor : atom = anchor A nonempty
      · subst atom
        rw [show (⟨(anchor A nonempty, .top), valid⟩ : Incidence.OrderedPort q) =
          Incidence.topPort (anchor A nonempty) valid from rfl,
          Incidence.portEdge_anchor_top A nonempty valid]
        apply congrArg Sum.inl
        apply (bondOutputEquiv A nonempty).symm.injective
        rw [Equiv.symm_apply_apply]
        rfl
      · let previous := Incidence.selectedPredecessor A nonempty atom selected atAnchor
        have predecessor := Incidence.selectedPredecessor_mem_lt A nonempty atom selected atAnchor
        have adjacent : previous.val + 1 = atom.val := by
          by_contra notAdjacent
          have gap : previous.val + 1 < atom.val := by omega
          let middle : Fin (q + 1) := ⟨previous.val + 1, by have bound := atom.isLt; omega⟩
          have after : previous.val < middle.val := by dsimp only [middle]; omega
          have before : middle.val < atom.val := gap
          have member := convex previous predecessor.1 atom selected middle after before
          exact Incidence.no_selected_between_predecessor A nonempty atom selected atAnchor middle member after before
        rw [show (⟨(atom, .top), valid⟩ : Incidence.OrderedPort q) = Incidence.topPort atom valid from rfl,
          Incidence.portEdge_selected_top A nonempty atom selected valid atAnchor]
        apply congrArg Sum.inl
        apply (bondOutputEquiv A nonempty).symm.injective
        rw [Equiv.symm_apply_apply]
        apply Fin.ext
        change previous.val = atom.val - 1
        omega

/-- The existing whole-cut physical reader preserves every literal
selected port phase for a parent-convex original atom selection. -/
theorem p1218_generalCut_convex_selected_phase_port
    {M : RawIncidence} (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (selection : Finset M.Atom)
    (convex : ∀ a ∈ selection, ∀ b ∈ selection, ∀ c,
      Relation.TransGen M.Parent a c → Relation.TransGen M.Parent c b → c ∈ selection)
    (d : ℕ) (source : Definition73AllEdgePhaseConfiguration d M)
    (port : M.Port) (selected : M.portAtom port ∈ selection) :
    generalCutPhaseReader hpath hacyclic selection d source
      ((generalCutIncidence hpath hacyclic selection).portEdge port) = source (M.portEdge port) := by
  classical
  obtain ⟨entry, rfl⟩ := (affectedSegmentPortEquiv hpath selection).symm.surjective port
  rcases entry with untouched | block
  · change generalCutPhaseReader hpath hacyclic selection d source
      ((generalCutRaw hpath hacyclic selection).portEdge untouched.val) = source (M.portEdge untouched.val)
    rw [generalCutRaw_portEdge_untouched hpath hacyclic selection untouched.val untouched.property]
    exact generalCutPhaseReader_named_untouched hpath hacyclic selection d source _
  · let segment := canonicalOriginalSegment hpath block.1.val
    let maximal := canonicalOriginalSegment_isMaximal hpath block.1.val
    let nonempty := affectedClass_atoms_nonempty hpath selection block.1
    let chosen := affectedClass_selected_nonempty hpath selection block.1
    let indices := originalSelectedIndices hpath hacyclic segment maximal nonempty selection
    let hasIndex := originalSelectedIndices_nonempty hpath hacyclic segment maximal nonempty selection chosen
    let coordinates := orderedOriginalBondPortEquiv hpath segment
    let coordinate := coordinates.symm block.2
    have indexSelected : coordinate.val.1 ∈ indices := by
      apply (mem_originalSelectedIndices hpath hacyclic segment maximal nonempty selection coordinate.val.1).mpr
      rw [orderedOriginalBondPortEquiv_symm_atom]
      exact selected
    have indexConvex : ∀ a ∈ indices, ∀ b ∈ indices, ∀ c,
        a.val < c.val → c.val < b.val → c ∈ indices := by
      intro a ha b hb c first last
      apply (mem_originalSelectedIndices hpath hacyclic segment maximal nonempty selection c).mpr
      exact convex _ ((mem_originalSelectedIndices hpath hacyclic segment maximal nonempty selection a).mp ha)
        _ ((mem_originalSelectedIndices hpath hacyclic segment maximal nonempty selection b).mp hb)
        _ (transGen_parent_atomBondCountIndex_of_lt hpath hacyclic segment maximal nonempty a c first)
        (transGen_parent_atomBondCountIndex_of_lt hpath hacyclic segment maximal nonempty c b last)
    let bondIndex := ((bondPortIndexEquiv _).symm coordinate).1
    let bond := bondIndexEquiv segment bondIndex
    have localEdge : affectedClassPortEdge hpath hacyclic selection block.1 block.2 =
        Sum.inl (originalBondOutputEquiv hpath hacyclic segment maximal nonempty selection chosen bond) := by
      change Incidence.portEdge indices hasIndex coordinate =
        Sum.inl ((bondOutputEquiv indices hasIndex) ((bondIndexEquiv segment).symm bond))
      dsimp only [bond]
      rw [Equiv.symm_apply_apply]
      exact ordered_convex_selected_port indices hasIndex indexConvex coordinate indexSelected
    have literal : M.portEdge block.2.val = bond.val.val := by
      have portEq : coordinates coordinate = block.2 := coordinates.apply_symm_apply _
      have coordinateEq := (bondPortIndexEquiv _).apply_symm_apply coordinate
      rw [← portEq, ← coordinateEq]
      exact orderedOriginalBondPortEquiv_edge hpath segment bondIndex
        ((bondPortIndexEquiv _).symm coordinate).2
    change generalCutPhaseReader hpath hacyclic selection d source
      ((generalCutRaw hpath hacyclic selection).portEdge block.2.val) = source (M.portEdge block.2.val)
    rw [generalCutRaw_portEdge_affected, localEdge, generalCutPhaseReader_named_nonfixed,
      Equiv.symm_apply_apply, literal]

/-- Restrict the same physical reader to the actual standalone free
carrier. Every native port reads its literal original edge phase. -/
theorem p1218_actual_free_convex_phase_reader_port
    (data : MoleculeData) (wf : data.WellFormed) (selection : Finset data.incidence.Atom)
    (convex : ∀ a ∈ selection, ∀ b ∈ selection, ∀ c,
      Relation.TransGen data.incidence.Parent a c →
        Relation.TransGen data.incidence.Parent c b → c ∈ selection)
    (d : ℕ) (source : Definition73AllEdgePhaseConfiguration d data.incidence)
    (port : (generalCutOutputData data wf selection true).incidence.Port) :
    p1218_actual_output_phase_reader data wf selection true d source
      ((generalCutOutputData data wf selection true).incidence.portEdge port) =
      source (data.incidence.portEdge (generalCutOutputPortEquiv data wf selection true port).val) := by
  let R := generalCutOutputRealization data wf selection true
  have incident : (generalCutOutputData data wf selection true).incidence.portEdge port =
      R.edgeEquiv (R.portEquiv.symm port).edge := by
    simpa only [Equiv.apply_symm_apply] using R.portEdge_map (R.portEquiv.symm port)
  change generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic selection d source
    (R.edgeEquiv.symm ((generalCutOutputData data wf selection true).incidence.portEdge port)).val = _
  rw [incident, Equiv.symm_apply_apply]
  exact p1218_generalCut_convex_selected_phase_port wf.linePathWellFormed wf.parentAcyclic
    selection convex d source (generalCutOutputPortEquiv data wf selection true port).val
    (of_decide_eq_true (generalCutOutputPortEquiv data wf selection true port).property)

/-- A unique-boundary fixed cut generates the required convexity, so its
actual free output retains literal port phases with no diagonal premise. -/
theorem p1218_stageFour_free_phase_reader_port
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (A : Finset data.incidence.Atom) {e : data.incidence.BondEdge}
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e})
    (d : ℕ) (source : Definition73AllEdgePhaseConfiguration d data.incidence)
    (port : (generalCutOutputData data wf Aᶜ true).incidence.Port) :
    p1218_actual_output_phase_reader data wf Aᶜ true d source
      ((generalCutOutputData data wf Aᶜ true).incidence.portEdge port) =
      source (data.incidence.portEdge (generalCutOutputPortEquiv data wf Aᶜ true port).val) := by
  exact p1218_actual_free_convex_phase_reader_port data wf Aᶜ
    (p1218_stageFour_complement_parent_convex data.incidence hbond A boundary) d source port

end Boltzmann.Molecule.RawIncidence

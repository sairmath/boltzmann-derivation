module

public import Boltzmann.Estimates.Prop1218ActualInitialGainPrefix
public import Boltzmann.Estimates.Prop1217InitialGainRetainedCoverage
public import Boltzmann.Estimates.Prop1217ActualInitialGainTransport

/-!
# Unary charges from actual retained isolated initial support

Partition actual mixed-supported retained lines into the old linked set and
its complement. Each line in the complement pays with one ORIGINAL gain
bottom carried by the same actual O-prefix. Retained-region geometry proves
these endpoints distinct. No partner or link is created for a gain mark.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents OvSegment.GeneralCutInheritedEnds
noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

variable (source : InitialGainMolecule) (target : LabeledMolecule)
variable (trace : ODeletionPrefix source.molecule.data target.data)
variable {view : target.data.layers.Refinement} {gamma : ℕ} {K : LayerSelectionConstants}

/-- The unary branch contains only retained lines not already charged by
the old initial-link alternative. -/
def q1217HalfGainOnlyRetained (sel : q1213OriginalHalfUpper target view gamma K) :
    Finset target.data.incidence.Line :=
  q1217HalfInitialGainRetained source target trace sel \ q1217HalfLinkedRetained sel

/-- The original linked branch is part of mixed support on precisely the
same retained selection. -/
theorem q1217_initialGain_linked_subset (sel : q1213OriginalHalfUpper target view gamma K) :
    q1217HalfLinkedRetained sel ⊆ q1217HalfInitialGainRetained source target trace sel := by
  intro line member
  obtain ⟨retained, support, relation, linked⟩ := Finset.mem_filter.mp member
  obtain ⟨original, rfl⟩ := trace.lineEquiv.surjective support
  have old := (q1213_actual_prefix_initial_support_iff source.molecule target trace original).mp linked
  exact Finset.mem_filter.mpr ⟨retained, trace.lineEquiv original,
    Finset.mem_map.mpr ⟨original, (q129_mem_initialGainSupport source original).mpr (Or.inl old), rfl⟩,
    relation⟩

/-- The two actual charge branches partition the supported retained set.
Their cardinalities add exactly, so no gain is counted as a link as well. -/
theorem q1217_initialGain_retained_partition (sel : q1213OriginalHalfUpper target view gamma K) :
    (q1217HalfLinkedRetained sel).card + (q1217HalfGainOnlyRetained source target trace sel).card =
      (q1217HalfInitialGainRetained source target trace sel).card := by
  have subset := q1217_initialGain_linked_subset source target trace sel
  have count := Finset.card_sdiff_of_subset subset
  have le := Finset.card_le_card subset
  change (q1217HalfLinkedRetained sel).card +
    (q1217HalfInitialGainRetained source target trace sel \ q1217HalfLinkedRetained sel).card = _
  omega

/-- Actual corrected initial data pays for the retained lines by the old
linked branch and the disjoint unary branch, up to the unchanged actual
O-prefix exception count. Neither coverage nor either count is assumed. -/
theorem q1217_initialGain_actual_charge_coverage
    {parameters : MoleculeData.Definition320Parameters}
    (member : source.ExactIsFRepresentative parameters)
    (empty : view.deleted = ∅) (sel : q1213OriginalHalfUpper target view gamma K) :
    (q1217HalfNoneRetained sel).card ≤
      (q1217HalfLinkedRetained sel).card + (q1217HalfGainOnlyRetained source target trace sel).card +
        2 * trace.stepCount := by
  rw [q1217_initialGain_retained_partition source target trace sel]
  exact q1217_initialGain_actual_half_coverage_steps source target member trace view empty sel

private theorem supportWithin_Y (lowest : target.data.layers.bounds.ellLo = 1)
    (sel : q1213OriginalHalfUpper target view gamma K)
    (line : target.data.incidence.Line) (retained : line ∈ q1217HalfNoneRetained sel)
    (support : target.data.incidence.Line)
    (relation : support = line ∨ target.data.incidence.LinesConnectedVia
      (view.atomsThinIio sel.zetaU) line support) :
    support = line ∨ target.data.incidence.LinesConnectedVia
      (proposition1213Y view target.wellFormed.bondOrientation (q1213BoundaryLines target sel.boundary)
        sel.lineSet none sel.zetaU) line support := by
  rcases relation with same | joined
  · exact Or.inl same
  · obtain ⟨a, b, aMiddle, _, aLine, bLine, connected⟩ := joined
    have aY := q1217_half_none_retained_captured lowest sel line retained a aMiddle aLine
    have closed := q1213_actual_Y_component_closed view target.wellFormed.bondOrientation
      (q1213BoundaryLines target sel.boundary) sel.lineSet none sel.zetaU
    have bY := (target.data.incidence.opt1_mem_of_sameBondComponent closed connected).mp aY
    have within := target.data.incidence.opt1_sameBondComponent_restrict closed connected aY bY
    exact Or.inr ⟨a, b, aY, bY, aLine, bLine, within⟩

/-- Every actual unary retained line reaches an original gain bottom in
literal Y. A nonempty selected atom or connecting path makes that bottom
nonempty; independent empty gains remain in the separate empty ledger. -/
theorem q1217_initialGain_gainOnly_endpoint (lowest : target.data.layers.bounds.ellLo = 1)
    (sel : q1213OriginalHalfUpper target view gamma K)
    (line : target.data.incidence.Line)
    (member : line ∈ q1217HalfGainOnlyRetained source target trace sel) :
    let Y := proposition1213Y view target.wellFormed.bondOrientation (q1213BoundaryLines target sel.boundary)
      sel.lineSet none sel.zetaU
    ∃ ending ∈ (q1218ActualInitialGain trace source.gain).ends,
      target.data.incidence.edgeForm ending.val ≠ .emptyEnd ∧
      (target.data.incidence.lineOfEdge ending.val = line ∨
        target.data.incidence.LinesConnectedVia Y line (target.data.incidence.lineOfEdge ending.val)) := by
  intro Y
  obtain ⟨mixed, notLinked⟩ := Finset.mem_sdiff.mp member
  obtain ⟨retained, support, marked, relation⟩ := Finset.mem_filter.mp mixed
  obtain ⟨original, originalMarked, same⟩ := Finset.mem_map.mp marked
  subst support
  have originalSupport := (q129_mem_initialGainSupport source original).mp originalMarked
  have hasGain : source.gain.LineHasGain source.molecule.wellFormed original := by
    rcases originalSupport with linked | gained
    · apply False.elim
      apply notLinked
      exact Finset.mem_filter.mpr ⟨retained, trace.lineEquiv original, relation,
        (q1213_actual_prefix_initial_support_iff source.molecule target trace original).mpr linked⟩
    · exact gained
  have targetGain := (q1218_actual_initialGain_line_iff trace source.gain
    source.molecule.wellFormed target.wellFormed original).mpr hasGain
  have located := supportWithin_Y target lowest sel line retained (trace.lineEquiv original) relation
  let ending := target.wellFormed.lineEndWellFormed.bottomEndOf (trace.lineEquiv original)
  have owner : target.data.incidence.lineOfEdge ending.val = trace.lineEquiv original :=
    target.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf _
  have hasAtom : ∃ atom, target.data.incidence.AtomOnLine atom (trace.lineEquiv original) := by
    rcases relation with same | joined
    · have selected : line ∈ sel.lineSet := by
        unfold q1217HalfNoneRetained at retained
        split_ifs at retained
        · exact retained
        · exact (Finset.mem_sdiff.mp retained).1
      obtain ⟨atom, _, onLine⟩ := (Finset.mem_filter.mp selected).2
      exact ⟨atom, same.symm ▸ onLine⟩
    · obtain ⟨_, atom, _, _, _, onLine, _⟩ := joined
      exact ⟨atom, onLine⟩
  refine ⟨ending, targetGain, ?_, ?_⟩
  · intro empty
    obtain ⟨atom, onLine⟩ := hasAtom
    have belongs := (target.data.incidence.mem_atomsOnLine _ atom).mpr onLine
    rw [target.data.incidence.atomsOnLine_eq_empty_of_bottom_emptyEnd
      target.wellFormed.linePathWellFormed _ empty] at belongs
    exact Finset.notMem_empty atom belongs
  · rwa [owner]

/-- Choose the actual unary endpoints and derive their injectivity from
retained-region geometry. Every paid end is an original selected gain. -/
theorem q1217_initialGain_gainOnly_charges (lowest : target.data.layers.bounds.ellLo = 1)
    (empty : view.deleted = ∅)
    (ordered : ∀ a b : target.data.incidence.Atom,
      target.data.incidence.Parent a b → (view.thinLayer b).Le (view.thinLayer a))
    (sel : q1213OriginalHalfUpper target view gamma K) :
    let chosen := q1217HalfGainOnlyRetained source target trace sel
    let Y := proposition1213Y view target.wellFormed.bondOrientation (q1213BoundaryLines target sel.boundary)
      sel.lineSet none sel.zetaU
    ∃ first : {line // line ∈ chosen} → target.data.incidence.BottomEnd,
      Function.Injective first ∧
      ∀ line, first line ∈ (q1218ActualInitialGain trace source.gain).ends ∧
        target.data.incidence.edgeForm (first line).val ≠ .emptyEnd ∧
        (target.data.incidence.lineOfEdge (first line).val = line.val ∨
          target.data.incidence.LinesConnectedVia Y line.val
            (target.data.incidence.lineOfEdge (first line).val)) := by
  intro chosen Y
  have actual (line : {line // line ∈ chosen}) :=
    q1217_initialGain_gainOnly_endpoint source target trace lowest sel line.val line.property
  choose first gained nonempty located using actual
  refine ⟨first, ?_, fun line => ⟨gained line, nonempty line, located line⟩⟩
  intro line other same
  apply Subtype.ext
  have region := proposition1213Y_subset view target.wellFormed.bondOrientation
    (q1213BoundaryLines target sel.boundary) sel.lineSet none sel.zetaU
  have support (p : {line // line ∈ chosen}) :
      target.data.incidence.lineOfEdge (first p).val = p.val ∨
        target.data.incidence.LinesConnectedVia (view.atomsThinIio sel.zetaU)
          p.val (target.data.incidence.lineOfEdge (first p).val) := by
    rcases located p with equal | joined
    · exact Or.inl equal
    · exact Or.inr (target.data.incidence.toy_linesConnectedVia_mono region joined)
  have otherSupport := support other
  rw [← same] at otherSupport
  exact q1217_half_retained_support_unique lowest empty ordered sel
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp line.property).1).1
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp other.property).1).1 (support line) otherSupport

/-- The unary endpoint is retained as a marked free bottom in the actual
cut and is intact in the same prescribed entry. This consumes the actual
endpoint produced above and the already established real cut readers. -/
theorem q1217_initialGain_endpoint_actual_entry
    (lowest : target.data.layers.bounds.ellLo = 1) (empty : view.deleted = ∅)
    (ordered : ∀ a b : target.data.incidence.Atom,
      target.data.incidence.Parent a b → (view.thinLayer b).Le (view.thinLayer a))
    (sel : q1213OriginalHalfUpper target view gamma K)
    (line : target.data.incidence.Line) (retained : line ∈ q1217HalfNoneRetained sel)
    (ending : target.data.incidence.BottomEnd)
    (marked : ending ∈ (q1218ActualInitialGain trace source.gain).ends)
    (supported : target.data.incidence.lineOfEdge ending.val = line ∨
      target.data.incidence.LinesConnectedVia
        (proposition1213Y view target.wellFormed.bondOrientation (q1213BoundaryLines target sel.boundary)
          sel.lineSet none sel.zetaU) line (target.data.incidence.lineOfEdge ending.val)) :
    let Y := proposition1213Y view target.wellFormed.bondOrientation (q1213BoundaryLines target sel.boundary)
      sel.lineSet none sel.zetaU
    let A := view.atomsThinIcc (layerSelectionLowestThin target.data.layers.bounds) sel.zetaU
    let free := generalCutOutputData target.data target.wellFormed A true
    let atoms := generalCutOutputAtomEquiv target.data target.wellFormed A true
    let freeView := q1215_actual_output_thin_refinement target.data target.wellFormed A true view
    let nativeY := Finset.univ.filter (fun a : free.incidence.Atom => (atoms a).val ∈ Y)
    let entry := Finset.univ \ (freeView.atomsThinIio sel.zetaU \ nativeY)
    let native := q1217ActualReachedBottomEmbedding target.data target.wellFormed A
      (q1217_actual_half_band_descendant_closed target.data view empty ordered sel.zetaU)
      ⟨ending, q1217_half_supported_line_reaches_band view sel line retained _ supported⟩
    native ∈ (q1217ActualOutputGain target.data target.wellFormed A
      (q1218ActualInitialGain trace source.gain) true).ends ∧
      free.incidence.SegmentIntact entry native.val := by
  intro Y A free atoms freeView nativeY entry native
  refine ⟨?_, q1217_actual_inherited_support_entry target lowest view empty ordered sel line retained ending supported⟩
  rw [q1217_actual_output_gain_mem]
  have decoded : ((generalCutOutputRealization target.data target.wellFormed A true).bottomEndEquiv.symm
      native).val = generalCutBottomEndEmbedding target.wellFormed.linePathWellFormed
        target.wellFormed.parentAcyclic A ending :=
    congrArg Subtype.val ((generalCutOutputRealization target.data target.wellFormed A true).bottomEndEquiv.symm_apply_apply _)
  rw [decoded]
  exact (q1217_actual_whole_cut_gain_mem target.data target.wellFormed A
    (q1218ActualInitialGain trace source.gain) ending).mpr marked

end
end Boltzmann.HardSphere

module

public import Boltzmann.Molecule.SmallCutGeometry
public import Boltzmann.Molecule.ActualAllSelectedState
public import Boltzmann.Molecule.ActualTerminalCutClass

/-!
# Whole-three geometry at the actual terminal owner of an original atom

Whole-three supplies one original atom AND its three nonfixed ports. Every
actual cut is then empty or total. On the atom-bearing child, exact port
decoders preserve the complete edge form, so the degree is transported rather
than inferred from the atom count. The terminal owner follows the existing
atom partition through both actual children and the final component chart.

The public component lemma permits empty-edge spectators. The tree theorem
uses noEmpty only for the existing empty-fixed incidence isomorphism and its
descent. No terminal carrier is replaced or filtered. There is no dimension,
epsilon, fullness, orientation, source-law or AE premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSmallTerminalThree

open Classical
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalAtomPartition ActualTerminalCutClass ActualComponentCarrierPartition
open ComponentRestrictionConstruction SmallCutGeometry ActualEmptyCutCollapse
open ActualEmptyFixedOutputEquiv ActualAllSelectedState
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers
open RawIncidence.OvSegment.AffectedSegmentPorts RawIncidence.OvSegment.GeneralCutRaw

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Restriction to the actual component containing an atom preserves whole
degree three. Other components, including isolated empty edges, need not be
absent and remain in the existing complete-component carrier. -/
theorem component_pieceIsThree
    (data : MoleculeData) (wf : data.WellFormed)
    (shape : data.incidence.PieceIsThree Finset.univ Finset.univ)
    (component : data.incidence.MoleculeComponent)
    (atom : (componentRestrictionData data wf {component}).incidence.Atom) :
    (componentRestrictionData data wf {component}).incidence.PieceIsThree
      Finset.univ Finset.univ := by
  let T := (componentRestrictionData data wf {component}).incidence
  let r := canonicalComponentRestrictionRealization wf {component}
  obtain ⟨original, allAtoms, degree⟩ := shape
  have onlyOriginal (other : data.incidence.Atom) : other = original := by
    have member := Finset.mem_univ other
    rw [allAtoms] at member
    exact Finset.mem_singleton.mp member
  have onlyTarget (other : T.Atom) : other = atom := by
    apply r.atomEquiv.symm.injective
    apply Subtype.ext
    exact (onlyOriginal _).trans (onlyOriginal _).symm
  have form (port : T.Port) :
      T.edgeForm (T.portEdge port) =
        data.incidence.edgeForm (data.incidence.portEdge (r.portEquiv.symm port).val) := by
    have edgeRead := r.portEdge_map (r.portEquiv.symm port)
    have formRead := r.edgeForm_map (r.portEquiv.symm port).edge
    rw [Equiv.apply_symm_apply] at edgeRead
    exact (congrArg T.edgeForm edgeRead).trans formRead
  have member (port : T.Port) :
      port ∈ T.nonFixedPiecePortsIn Finset.univ Finset.univ atom ↔
        (r.portEquiv.symm port).val ∈
          data.incidence.nonFixedPiecePortsIn Finset.univ Finset.univ original := by
    rw [T.mem_nonFixedPiecePortsIn, data.incidence.mem_nonFixedPiecePortsIn,
      T.piecePortForm_of_inside (T.segmentIntact_univ _) (T.segmentIntact_univ _),
      data.incidence.piecePortForm_of_inside
        (data.incidence.segmentIntact_univ _) (data.incidence.segmentIntact_univ _), form]
    constructor
    · intro retained
      exact ⟨onlyOriginal _, retained.2⟩
    · intro retained
      exact ⟨onlyTarget _, retained.2⟩
  have cardinal : (T.nonFixedPiecePortsIn Finset.univ Finset.univ atom).card =
      (data.incidence.nonFixedPiecePortsIn Finset.univ Finset.univ original).card := by
    apply Finset.card_bij (fun port _ => (r.portEquiv.symm port).val)
    · intro port retained
      exact (member port).mp retained
    · intro first _firstMember second _secondMember same
      exact r.portEquiv.symm.injective (Subtype.ext same)
    · intro port retained
      let originalPort := portAtRetainedAtom {component} (r.atomEquiv.symm atom) port
        ((onlyOriginal _).trans (onlyOriginal _).symm)
      have decoded : (r.portEquiv.symm (r.portEquiv originalPort)).val = port :=
        congrArg Subtype.val (r.portEquiv.symm_apply_apply originalPort)
      refine ⟨r.portEquiv originalPort, ?_, decoded⟩
      apply (member _).mpr
      rw [decoded]
      exact retained
  refine ⟨atom, ?_, cardinal.trans degree⟩
  ext other
  simp only [Finset.mem_univ, Finset.mem_singleton]
  exact ⟨fun _ => onlyTarget other, fun _ => trivial⟩

private theorem pieceIsThree_of_portEquivs {M N : RawIncidence}
    (atoms : N.Atom ≃ M.Atom) (ports : N.Port ≃ M.Port)
    (forms : ∀ port, N.edgeForm (N.portEdge port) = M.edgeForm (M.portEdge (ports port)))
    (shape : M.PieceIsThree Finset.univ Finset.univ) :
    N.PieceIsThree Finset.univ Finset.univ := by
  obtain ⟨original, allAtoms, degree⟩ := shape
  let atom := atoms.symm original
  have onlyOriginal (other : M.Atom) : other = original := by
    have member := Finset.mem_univ other
    rw [allAtoms] at member
    exact Finset.mem_singleton.mp member
  have onlyTarget (other : N.Atom) : other = atom := by
    apply atoms.injective
    exact (onlyOriginal _).trans (atoms.apply_symm_apply original).symm
  have member (port : N.Port) :
      port ∈ N.nonFixedPiecePortsIn Finset.univ Finset.univ atom ↔
        ports port ∈ M.nonFixedPiecePortsIn Finset.univ Finset.univ original := by
    rw [N.mem_nonFixedPiecePortsIn, M.mem_nonFixedPiecePortsIn,
      N.piecePortForm_of_inside (N.segmentIntact_univ _) (N.segmentIntact_univ _),
      M.piecePortForm_of_inside (M.segmentIntact_univ _) (M.segmentIntact_univ _), forms]
    exact ⟨fun retained => ⟨onlyOriginal _, retained.2⟩,
      fun retained => ⟨onlyTarget _, retained.2⟩⟩
  have cardinal : (N.nonFixedPiecePortsIn Finset.univ Finset.univ atom).card =
      (M.nonFixedPiecePortsIn Finset.univ Finset.univ original).card := by
    apply Finset.card_bij (fun port _ => ports port)
    · intro port retained
      exact (member port).mp retained
    · intro first _firstMember second _secondMember same
      exact ports.injective same
    · intro port retained
      obtain ⟨preimage, rfl⟩ := ports.surjective port
      exact ⟨preimage, (member preimage).mpr retained, rfl⟩
  refine ⟨atom, ?_, cardinal.trans degree⟩
  ext other
  simp only [Finset.mem_univ, Finset.mem_singleton]
  exact ⟨fun _ => onlyTarget other, fun _ => trivial⟩

private theorem empty_fixed_pieceIsThree
    (data : MoleculeData) (wf : data.WellFormed)
    (shape : data.incidence.PieceIsThree Finset.univ Finset.univ)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd) :
    (generalCutOutputData data wf ∅ false).incidence.PieceIsThree
      Finset.univ Finset.univ := by
  let iso := emptyFixedIso data wf noEmpty
  apply pieceIsThree_of_portEquivs iso.atomEquiv iso.portEquiv _ shape
  intro port
  rw [iso.portEdge_map, iso.edgeForm_map]

private theorem total_free_pieceIsThree
    (data : MoleculeData) (wf : data.WellFormed)
    (shape : data.incidence.PieceIsThree Finset.univ Finset.univ) :
    (generalCutOutputData data wf Finset.univ true).incidence.PieceIsThree
      Finset.univ Finset.univ := by
  apply pieceIsThree_of_portEquivs (allSelectedFreeAtomEquiv data wf)
    (allSelectedFreePortEquiv data wf) _ shape
  intro port
  let r := generalCutOutputRealization data wf Finset.univ true
  let original : data.incidence.Port := (r.portEquiv.symm port).val
  have form :
      (generalCutOutputData data wf Finset.univ true).incidence.edgeForm
          ((generalCutOutputData data wf Finset.univ true).incidence.portEdge port) =
        (generalCutData data wf Finset.univ).incidence.edgeForm
          ((generalCutData data wf Finset.univ).incidence.portEdge original) := by
    have edgeRead := r.portEdge_map (r.portEquiv.symm port)
    have formRead := r.edgeForm_map (r.portEquiv.symm port).edge
    rw [Equiv.apply_symm_apply] at edgeRead
    exact (congrArg (generalCutOutputData data wf Finset.univ true).incidence.edgeForm
      edgeRead).trans formRead
  have untouched : ¬ OriginalPortAffected wf.linePathWellFormed Finset.univ original := by
    intro affected
    obtain ⟨_, atom, _, outside⟩ := affected.2
    exact outside (Finset.mem_univ atom)
  change _ = (generalCutRaw wf.linePathWellFormed wf.parentAcyclic Finset.univ).edgeForm
    ((generalCutRaw wf.linePathWellFormed wf.parentAcyclic Finset.univ).portEdge original) at form
  rw [generalCutRaw_portEdge_untouched wf.linePathWellFormed wf.parentAcyclic
    Finset.univ original untouched, generalCutRaw_untouched_edgeForm] at form
  exact form

/-- The terminal is the literal owner under the EXISTING atom partition,
not an arbitrary one-atom terminal. Whole-three is preserved through every
actual empty/total refinement and its final complete-component restriction. -/
theorem terminalOfOriginalAtom_pieceIsThree
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) :
    ∀ (_shape : data.incidence.PieceIsThree Finset.univ Finset.univ)
      (_noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
      (atom : data.incidence.Atom),
      (terminalData tree (terminalOfOriginalAtom tree atom)).incidence.PieceIsThree
        Finset.univ Finset.univ := by
  induction tree with
  | leaf data wf =>
      intro shape _noEmpty atom
      exact component_pieceIsThree data wf shape ((atomSigmaEquiv data wf).symm atom).1
        ((atomSigmaEquiv data wf).symm atom).2
  | @cut data wf selection free fixed ihFree ihFixed =>
      intro shape noEmpty atom
      have small : data.incidence.atomCount ≤ 1 := by
        obtain ⟨original, allAtoms, _degree⟩ := shape
        have only (other : data.incidence.Atom) : other = original := by
          have member := Finset.mem_univ other
          rw [allAtoms] at member
          exact Finset.mem_singleton.mp member
        have atomCard : Fintype.card data.incidence.Atom = 1 :=
          Fintype.card_eq_one_iff.mpr ⟨original, only⟩
        have count : data.incidence.atomCount = 1 := by
          simpa only [Identity.card] using atomCard
        omega
      rcases selection_empty_or_total data small selection with empty | total
      · subst selection
        let child := (generalCutOutputAtomEquiv data wf ∅ false).symm ⟨atom, by simp⟩
        have decoded : (generalCutOutputAtomEquiv data wf ∅ false child).val = atom :=
          congrArg Subtype.val ((generalCutOutputAtomEquiv data wf ∅ false).apply_symm_apply
            ⟨atom, by simp⟩)
        have owner : terminalOfOriginalAtom (.cut ∅ free fixed) atom =
            Sum.inr (terminalOfOriginalAtom fixed child) := by
          simpa only [decoded] using terminalOfOriginalAtom_inr ∅ free fixed child
        rw [owner]
        exact ihFixed (empty_fixed_pieceIsThree data wf shape noEmpty)
          (generalCutOutput_noEmpty data wf noEmpty ∅ false) child
      · subst selection
        let child := (generalCutOutputAtomEquiv data wf Finset.univ true).symm ⟨atom, by simp⟩
        have decoded : (generalCutOutputAtomEquiv data wf Finset.univ true child).val = atom :=
          congrArg Subtype.val ((generalCutOutputAtomEquiv data wf Finset.univ true).apply_symm_apply
            ⟨atom, by simp⟩)
        have owner : terminalOfOriginalAtom (.cut Finset.univ free fixed) atom =
            Sum.inl (terminalOfOriginalAtom free child) := by
          simpa only [decoded] using terminalOfOriginalAtom_inl Finset.univ free fixed child
        rw [owner]
        exact ihFree (total_free_pieceIsThree data wf shape)
          (generalCutOutput_noEmpty data wf noEmpty Finset.univ true) child

end

end Boltzmann.Molecule.ActualSmallTerminalThree

module

public import Boltzmann.Molecule.ActualNormalThreeFixedFamily
public import Boltzmann.Molecule.ActualLowestOPortComparison
public import Boltzmann.Molecule.Cutting.Lemma126

/-!
# The original remainder of a first actual normal O is a three

Fixed ports are compared by their original serial pair, not by equality
of their side or port. In particular the lowest-O endpoint exchange is
retained. One actual fixed copy per broken pair and the native unique
fixed port give one original bottom fixed port and hence degree three.
No earlier-record prefix, physical time restriction or goodCount is proved.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNormalOThreeCount

open Classical RawIncidence RawIncidence.OvSegment
open RawIncidence.OvSegment.AffectedSegmentPorts
open RawIncidence.OvSegment.OriginalPortBridge RawIncidence.OvSegment.OriginalCutIncidence
open RawIncidence.OvSegment.GeneralCutRaw RawIncidence.OvSegment.GeneralCutLinePath
open RawIncidence.OvSegment.GeneralCutRegular
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualProfileCutTree.P818.LowestO
open Definition812OrderedCut

noncomputable section

private theorem native_fixed_on_broken_pair {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (selection : Finset M.Atom) (port : M.Port)
    (outside : M.portAtom port ∉ selection)
    (broken : ∃ atom ∈ selection, atom ∈ M.segmentAtoms (M.portEdge port)) :
    ∃ fixed : M.Port, M.portAtom fixed = M.portAtom port ∧
      M.SameMaximalOvSegment (M.portEdge port) (M.portEdge fixed) ∧
      (generalCutRaw path acyclic selection).edgeForm
        ((generalCutRaw path acyclic selection).portEdge fixed) = .nonemptyEnd .fixed := by
  let segment := canonicalOriginalSegment path (M.maximalOvSegmentOf (M.portEdge port))
  have edgeMember : M.portEdge port ∈ segment.edges := by
    apply List.mem_toFinset.mp
    rw [canonicalOriginalSegment_edges]
    exact M.mem_maximalOvSegmentOf _
  have same := segment.sameMaximalOvSegment_firstEdge_of_mem edgeMember
  have atomMember : M.portAtom port ∈ M.segmentAtoms segment.firstEdge := by
    rw [M.segmentAtoms_congr same]
    exact M.portAtom_mem_segmentAtoms port
  have affected : OriginalClassAffected path selection
      (M.maximalOvSegmentOf (M.portEdge port)) := by
    obtain ⟨atom, chosen, incident⟩ := broken
    refine ⟨⟨atom, ?_, chosen⟩, ⟨M.portAtom port, atomMember, outside⟩⟩
    rw [M.segmentAtoms_congr same]
    exact incident
  let edgeClass : AffectedOriginalClass path selection :=
    ⟨M.maximalOvSegmentOf (M.portEdge port), affected⟩
  let nonempty := affectedClass_atoms_nonempty path selection edgeClass
  let maximal := canonicalOriginalSegment_isMaximal path edgeClass.val
  let coordinates := atomBondCountIndexEquiv path acyclic segment maximal nonempty
  let index := coordinates.symm ⟨M.portAtom port, atomMember⟩
  let selected := originalSelectedIndices path acyclic segment maximal nonempty selection
  have nonemptySelected : selected.Nonempty :=
    originalSelectedIndices_nonempty path acyclic segment maximal nonempty selection
      (affectedClass_selected_nonempty path selection edgeClass)
  have indexOutside : index ∉ selected := by
    rw [mem_originalSelectedIndices]
    simpa only [index, coordinates, Equiv.apply_symm_apply] using outside
  let copy : Incidence.FixedCopy selected := ⟨index, indexOutside⟩
  let ordered := Incidence.fixedCopyPort selected nonemptySelected copy
  let actual := orderedOriginalBondPortEquiv path segment ordered
  have orderedAtom : ordered.val.1 = index :=
    (EdgeFormData.fixedCopy_orientation selected nonemptySelected copy).2.2.1
  have atAtom : M.portAtom actual.val = M.portAtom port := by
    rw [orderedOriginalBondPortEquiv_atom path acyclic segment maximal nonempty ordered,
      orderedAtom]
    exact congrArg Subtype.val (coordinates.apply_symm_apply ⟨M.portAtom port, atomMember⟩)
  have actualMember : M.portEdge actual.val ∈ segment.edges := by
    obtain ⟨bond, edgeEq⟩ := actual.property
    rw [edgeEq]
    exact (mem_bondsInSegment segment bond.val).mp bond.property
  refine ⟨actual.val, atAtom,
    M.sameMaximalOvSegment_trans (M.sameMaximalOvSegment_symm same)
      (segment.sameMaximalOvSegment_firstEdge_of_mem actualMember), ?_⟩
  rw [generalCutRaw_portEdge_affected path acyclic selection ⟨edgeClass, actual⟩,
    generalCutRaw_edgeForm_named]
  change EdgeFormData.edgeForm selected nonemptySelected
    (Incidence.portEdge selected nonemptySelected
      ((orderedOriginalBondPortEquiv path segment).symm
        (orderedOriginalBondPortEquiv path segment ordered))) = _
  rw [Equiv.symm_apply_apply, Incidence.portEdge_fixedCopyPort]
  rfl

private theorem fixed_output_port_form (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (port : data.incidence.Port)
    (outside : data.incidence.portAtom port ∉ selection) :
    (generalCutOutputData data wf selection false).incidence.edgeForm
      ((generalCutOutputData data wf selection false).incidence.portEdge
        (fixedOutputPort data wf selection port outside)) =
      (generalCutData data wf selection).incidence.edgeForm
        ((generalCutData data wf selection).incidence.portEdge port) := by
  change (componentRestrictionIncidence (generalCutData data wf selection)
      (generalCutData_wellFormed data wf selection)
      (generalCutOutputComponents data wf selection false)).edgeForm
    ((componentRestrictionIncidence (generalCutData data wf selection)
      (generalCutData_wellFormed data wf selection)
      (generalCutOutputComponents data wf selection false)).portEdge
      (componentRestrictionPortNaming (generalCutData data wf selection)
        (generalCutOutputComponents data wf selection false)
        ⟨port, (generalCutOutput_port_mem_iff data wf selection false port).mpr
          (decide_eq_false outside)⟩)) = _
  rw [ComponentRestrictionConstruction.portEdge_naming,
    ComponentRestrictionConstruction.edgeForm_naming]
  rfl

/-- A first co-singleton actual normal O supplies the legacy singleton
three and its genuine original fixed port. The port is bottom in the
original CutComponent convention, even when the native fixed port is top. -/
theorem original_remainder_isThree_and_fixed_port
    {source target : MoleculeData} (first : ODeletion source target)
    (full : source.IsFull)
    (shape : (generalCutOutputData source first.sourceWellFormed
      (Finset.univ.erase first.site.atom) false).incidence.PieceIsThree
        Finset.univ Finset.univ) :
    let selection := Finset.univ.erase first.site.atom
    let X := (CutComponent.whole source.incidence).remainder selection
    X.atoms = {first.site.atom} ∧ X.IsThree ∧
      ∃ port : source.incidence.Port,
        source.incidence.portAtom port = first.site.atom ∧
        source.incidence.portSide port = .bottom ∧ X.IsFixedPort port ∧
        X.fixedPortsAt first.site.atom = {port} := by
  intro selection X
  let M := source.incidence
  let wf := first.sourceWellFormed
  obtain ⟨_atom, native, _presentations, _one, _only, _decoded, _kind, _atAtom,
    nativeFixed, uniqueNative, _rest⟩ :=
    ActualNormalThreeFixedFamily.exists_fixed_family_and_carriers first shape
  let original := (generalCutOutputPortEquiv source wf selection false native).val
  have outside : M.portAtom original ∉ selection := of_decide_eq_false
    (generalCutOutputPortEquiv source wf selection false native).property
  have atSite : M.portAtom original = first.site.atom := by
    by_contra different
    exact outside (Finset.mem_erase.mpr ⟨different, Finset.mem_univ _⟩)
  have lift : fixedOutputPort source wf selection original outside = native := by
    change (generalCutOutputPortEquiv source wf selection false).symm
      (generalCutOutputPortEquiv source wf selection false native) = native
    exact (generalCutOutputPortEquiv source wf selection false).symm_apply_apply native
  have form : (generalCutRaw wf.linePathWellFormed wf.parentAcyclic selection).edgeForm
      ((generalCutRaw wf.linePathWellFormed wf.parentAcyclic selection).portEdge original) =
        .nonemptyEnd .fixed := by
    have read := fixed_output_port_form source wf selection original outside
    rw [lift] at read
    exact read.symm.trans nativeFixed
  have unique (port : M.Port) (based : M.portAtom port = first.site.atom)
      (fixed : (generalCutRaw wf.linePathWellFormed wf.parentAcyclic selection).edgeForm
        ((generalCutRaw wf.linePathWellFormed wf.parentAcyclic selection).portEdge port) =
          .nonemptyEnd .fixed) : port = original := by
    have unselected : M.portAtom port ∉ selection := by
      rw [based]
      exact Finset.notMem_erase _ _
    have named := (uniqueNative (fixedOutputPort source wf selection port unselected)).mp
      ((fixed_output_port_form source wf selection port unselected).trans fixed)
    have read := congrArg
      (fun p => (generalCutOutputPortEquiv source wf selection false p).val) named
    simpa only [fixedOutputPort, Equiv.apply_symm_apply] using read
  have affected : OriginalPortAffected wf.linePathWellFormed selection original := by
    by_contra unaffected
    rw [generalCutRaw_portEdge_untouched wf.linePathWellFormed wf.parentAcyclic
      selection original unaffected, generalCutRaw_untouched_edgeForm] at form
    exact (M.isFull_iff_no_fixedEnd.mp full) _ form
  have broken := broken_of_affected wf.linePathWellFormed selection original affected
  have originalKind : M.atomKind (M.portAtom original) = .O := by
    rw [atSite]
    exact first.site.isO
  obtain ⟨bottom, bottomAtom, bottomSide, samePair⟩ :
      ∃ bottom : M.Port, M.portAtom bottom = first.site.atom ∧
        M.portSide bottom = .bottom ∧
        M.SameMaximalOvSegment (M.portEdge original) (M.portEdge bottom) := by
    cases side : M.portSide original with
    | bottom => exact ⟨original, atSite, side, M.sameMaximalOvSegment_refl _⟩
    | top =>
        obtain ⟨partner, serial⟩ := exists_original_serial_port wf.linePathWellFormed original
        have partnerSide : M.portSide partner = .bottom := by
          cases other : M.portSide partner with
          | bottom => rfl
          | top => exact False.elim (serial.2.1 (side.trans other.symm))
        exact ⟨partner, serial.1.symm.trans atSite, partnerSide,
          M.sameMaximalOvSegment_of_serialPortsAt originalKind serial⟩
  have bottomDead : X.dead (M.portEdge bottom) :=
    X.dead_congr samePair (whole_remainder_dead selection _ broken)
  have bottomFixed : X.portForm bottom = .nonemptyEnd .fixed := by
    rw [X.portForm_of_dead bottomDead]
    change CutComponent.brokenForm (M := M) bottom = .nonemptyEnd .fixed
    simp [CutComponent.brokenForm, bottomSide]
  have atoms : X.atoms = {first.site.atom} := by
    change Finset.univ \ Finset.univ.erase first.site.atom = {first.site.atom}
    ext atom
    simp
  have uniqueLegacy (port : M.Port) (based : M.portAtom port = first.site.atom)
      (fixed : X.portForm port = .nonemptyEnd .fixed) : port = bottom := by
    have dead := CutComponent.dead_of_portForm_eq_fixed M full X fixed
    have portKind : M.atomKind (M.portAtom port) = .O := by
      rw [based]
      exact first.site.isO
    have side : M.portSide port = .bottom := by
      by_contra notBottom
      rw [X.portForm_of_dead dead] at fixed
      change CutComponent.brokenForm (M := M) port = .nonemptyEnd .fixed at fixed
      simp [CutComponent.brokenForm, portKind, notBottom] at fixed
    have cutMeets : ∃ atom ∈ selection, atom ∈ M.segmentAtoms (M.portEdge port) := by
      rcases dead with old | cutMeets
      · exact False.elim (old (M.segmentIntact_univ _))
      · exact cutMeets
    have unselected : M.portAtom port ∉ selection := by
      rw [based]
      exact Finset.notMem_erase _ _
    obtain ⟨copy, copyAtom, copyPair, copyFixed⟩ :=
      native_fixed_on_broken_pair wf.linePathWellFormed wf.parentAcyclic
        selection port unselected cutMeets
    have copyEq := unique copy (copyAtom.trans based) copyFixed
    rw [copyEq] at copyPair
    exact M.port_eq_of_same_atom_side_line wf.linePathWellFormed wf.parentAcyclic
      (based.trans bottomAtom.symm) (side.trans bottomSide.symm)
      (M.lineOfEdge_eq_of_sameMaximalOvSegment
        (M.sameMaximalOvSegment_trans copyPair samePair))
  have fixedSet : X.fixedPortsAt first.site.atom = {bottom} := by
    change (M.portsAtAtom first.site.atom).filter
      (fun port => X.portForm port = .nonemptyEnd .fixed) = {bottom}
    ext port
    simp only [Finset.mem_filter, M.mem_portsAtAtom,
      Finset.mem_singleton]
    constructor
    · rintro ⟨based, fixed⟩
      exact uniqueLegacy port based fixed
    · intro equal
      subst port
      exact ⟨bottomAtom, bottomFixed⟩
  have balance := CutComponent.card_fixedPortsAt_add_degree M
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts X first.site.atom
  have degree : X.degree first.site.atom = 3 := by
    rw [fixedSet, Finset.card_singleton] at balance
    omega
  exact ⟨atoms, ⟨first.site.atom, atoms, degree⟩, bottom, bottomAtom, bottomSide,
    ⟨by rw [bottomAtom, atoms]; exact Finset.mem_singleton_self _, bottomFixed⟩, fixedSet⟩

end

end Boltzmann.Molecule.ActualNormalOThreeCount

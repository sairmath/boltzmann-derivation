module

public import Boltzmann.Estimates.Prop1217ActualFixedPairShapes
public import Boltzmann.Estimates.Prop1217ActualFreeBondShapes
public import Boltzmann.Estimates.Prop1217ActualNativeFreeSingletonShapes
public import Boltzmann.Estimates.Prop1217ActualOutputInheritedFactor
public import Boltzmann.Molecule.Cutting.Prop1218ActualFreePairClassification
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedPartition
public import Boltzmann.Molecule.Cutting.Prop1218ActualOutputNoTwo
public import Boltzmann.Molecule.Cutting.Prop1218LowerGoodThirtyThreeB
public import Boltzmann.Molecule.Prop1217ActualPairComponentSeven
public import Boltzmann.Molecule.Definition814GeneralCutRegularContactSupport
public import Boltzmann.Molecule.CMoleculeCSkeleton

/-!
# Nondegeneracy on the literal actual cut of a nonweak {33B} step

The input noAtom/noPair fields are the original, pointwise certificate of
the SAME step and SAME actual datum produced by the nonweak physical tally.
First construct its current fixed output, then cut its literal pair as free.
Actual regular contact preserves every incident port phase for arbitrary
selections; no Parent-convex pair, native ND, or shape is supplied.

The atom-bearing canonical complete component has its whole B shape and
seven edges proved internally. Empty spectators remain outside this component
in the preceding actual free output. This is a structural, pointwise reader
and ND transport, not a wholecell cover or a signed-Q source identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open Boltzmann.Molecule.ComponentRestrictionRealization
open OvSegment.GeneralCutLinePath OvSegment.GeneralCutRegularContactSupport

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem actual_port_phase
    (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (contact : ∀ atom, ((fun e => (D.x e, D.v e)), D.t) ∈
      (presentations atom).definition73RegularContactStateSet D.eps)
    (p : (generalCutOutputData data wf selection side).incidence.Port) :
    let F := generalCutOutputData data wf selection side
    let ports := generalCutOutputPortEquiv data wf selection side
    let nativeD := p1218_actual_output_splittingData data wf selection side D
    (nativeD.x (F.incidence.portEdge p), nativeD.v (F.incidence.portEdge p)) =
      (D.x (data.incidence.portEdge (ports p).val),
        D.v (data.incidence.portEdge (ports p).val)) := by
  intro F ports nativeD
  let r := generalCutOutputRealization data wf selection side
  have edgeRead : (generalCutOutputEdgeEquiv data wf selection side
      (F.incidence.portEdge p)).val =
      (generalCutIncidence wf.linePathWellFormed wf.parentAcyclic selection).portEdge
        (ports p).val := by
    change (r.edgeEquiv.symm (F.incidence.portEdge p)).val = _
    have mapped := r.portEdge_map (r.portEquiv.symm p)
    rw [Equiv.apply_symm_apply] at mapped
    rw [mapped, Equiv.symm_apply_apply]
    rfl
  have sourceRead := congrFun (generalCutPhaseReader_port_function_of_regularContact
    wf.linePathWellFormed selection d wf.parentAcyclic presentations D.eps
      ((fun e => (D.x e, D.v e)), D.t) contact) (ports p).val
  rw [p1218_actual_output_splittingData_phase]
  change OvSegment.GeneralCutPhaseReader.generalCutPhaseReader
    wf.linePathWellFormed wf.parentAcyclic selection d
      (fun e => (D.x e, D.v e))
        (generalCutOutputEdgeEquiv data wf selection side (F.incidence.portEdge p)).val = _
  rw [edgeRead]
  exact sourceRead

private theorem actual_weak_atom_reflect
    (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (contact : ∀ atom, ((fun e => (D.x e, D.v e)), D.t) ∈
      (presentations atom).definition73RegularContactStateSet D.eps)
    (a : (generalCutOutputData data wf selection side).incidence.Atom) :
    (generalCutOutputData data wf selection side).incidence.definition1216WeaklyDegenerateAtom
      (p1218_actual_output_splittingData data wf selection side D) a →
    data.incidence.definition1216WeaklyDegenerateAtom D
      (generalCutOutputAtomEquiv data wf selection side a).val := by
  let F := (generalCutOutputData data wf selection side).incidence
  let atoms := generalCutOutputAtomEquiv data wf selection side
  let ports := generalCutOutputPortEquiv data wf selection side
  let nativeD := p1218_actual_output_splittingData data wf selection side D
  obtain ⟨kind, owner, _, _, _⟩ := p1218_actual_output_literal_decoders data wf selection side
  rintro ⟨e, f, isC, first, second, different, near⟩
  obtain ⟨p, pAtom, pEdge⟩ := (F.mem_edgesAtAtom a e).mp first
  obtain ⟨q, qAtom, qEdge⟩ := (F.mem_edgesAtAtom a f).mp second
  have pOwner : data.incidence.portAtom (ports p).val = (atoms a).val :=
    (owner p).trans (congrArg (fun b => (atoms b).val) pAtom)
  have qOwner : data.incidence.portAtom (ports q).val = (atoms a).val :=
    (owner q).trans (congrArg (fun b => (atoms b).val) qAtom)
  refine ⟨data.incidence.portEdge (ports p).val,
    data.incidence.portEdge (ports q).val, (kind a).symm.trans isC,
    (data.incidence.mem_edgesAtAtom _ _).mpr ⟨(ports p).val, pOwner, rfl⟩,
    (data.incidence.mem_edgesAtAtom _ _).mpr ⟨(ports q).val, qOwner, rfl⟩, ?_, ?_⟩
  · intro same
    have equalPorts := data.incidence.portEdge_injOn_portsAtAtom
      wf.linePathWellFormed wf.parentAcyclic (atoms a).val
      ((data.incidence.mem_portsAtAtom _ _).mpr pOwner)
      ((data.incidence.mem_portsAtAtom _ _).mpr qOwner) same
    have equalNative : p = q := ports.injective (Subtype.ext equalPorts)
    exact different (pEdge.symm.trans ((congrArg F.portEdge equalNative).trans qEdge))
  · have phase (r : F.Port) : nativeD.v (F.portEdge r) =
        D.v (data.incidence.portEdge (ports r).val) :=
      congrArg Prod.snd (actual_port_phase data wf selection side D presentations contact r)
    change dist (nativeD.v e) (nativeD.v f) ≤ nativeD.epsUpsilon at near
    rw [← pEdge, ← qEdge, phase p, phase q] at near
    exact near

private theorem ovParentIn_univ_of_ovParent
    (M : RawIncidence) {a b : M.Atom} (different : a ≠ b) (parent : M.OvParent a b) :
    M.OvParentIn Finset.univ a b := by
  obtain ⟨upper, lower, up, low, chain⟩ := parent
  obtain ⟨port, owner, side, edge⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp up
  refine ⟨port, owner, side, fun _ _ => Finset.mem_univ _, different.symm,
    Or.inl ⟨side, lower, low, ?_⟩⟩
  rwa [edge]

private theorem actual_free_weak_pair_reflect
    (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) {d : ℕ}
    (D : data.incidence.SplittingData d)
    (a b : (generalCutOutputData data wf selection true).incidence.Atom) :
    (generalCutOutputData data wf selection true).incidence.definition1216WeaklyDegeneratePair
      (p1218_actual_output_splittingData data wf selection true D) a b →
    data.incidence.definition1216WeaklyDegeneratePair D
      (generalCutOutputAtomEquiv data wf selection true a).val
      (generalCutOutputAtomEquiv data wf selection true b).val := by
  let N := (generalCutOutputData data wf selection true).incidence
  let atoms := generalCutOutputAtomEquiv data wf selection true
  obtain ⟨kind, _, _, _, _⟩ := p1218_actual_output_literal_decoders data wf selection true
  rintro ⟨different, adjacent, first, second, near⟩
  refine ⟨fun equal => different (atoms.injective (Subtype.ext equal)), ?_,
    (kind a).symm.trans first, (kind b).symm.trans second, near⟩
  rcases adjacent with forward | backward
  · exact Or.inl (data.incidence.ovParent_of_ovParentIn
      ((p1218_actual_free_ovParent_iff data wf selection a b).mp
        (ovParentIn_univ_of_ovParent N different forward)))
  · exact Or.inr (data.incidence.ovParent_of_ovParentIn
      ((p1218_actual_free_ovParent_iff data wf selection b a).mp
        (ovParentIn_univ_of_ovParent N different.symm backward)))

private theorem actual_fixed_weak_pair_reflect
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S : Finset data.incidence.Atom) {d : ℕ} (D : data.incidence.SplittingData d)
    (a b : (generalCutOutputData data wf Sᶜ false).incidence.Atom) :
    (generalCutOutputData data wf Sᶜ false).incidence.definition1216WeaklyDegeneratePair
      (p1218_actual_output_splittingData data wf Sᶜ false D) a b →
    data.incidence.definition1216WeaklyDegeneratePair D
      (generalCutOutputAtomEquiv data wf Sᶜ false a).val
      (generalCutOutputAtomEquiv data wf Sᶜ false b).val := by
  let F := (generalCutOutputData data wf Sᶜ false).incidence
  let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
  obtain ⟨kind, _, _, _, _⟩ := p1218_actual_output_literal_decoders data wf Sᶜ false
  rintro ⟨different, adjacent, first, second, near⟩
  refine ⟨fun equal => different (atoms.injective (Subtype.ext equal)), ?_,
    (kind a).symm.trans first, (kind b).symm.trans second, near⟩
  rcases adjacent with forward | backward
  · exact Or.inl (data.incidence.ovParent_of_ovParentIn
      ((p1218_actual_fixed_ovParent_iff data wf regular S a b).mp
        (ovParentIn_univ_of_ovParent F different forward)))
  · exact Or.inr (data.incidence.ovParent_of_ovParentIn
      ((p1218_actual_fixed_ovParent_iff data wf regular S b a).mp
        (ovParentIn_univ_of_ovParent F different.symm backward)))

private theorem fixed_pair_shape
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S A : Finset data.incidence.Atom) (inside : A ⊆ S)
    (shape : data.incidence.PieceIsThirtyThreeB S A) :
    let F := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let B := Finset.univ.filter (fun a : F.incidence.Atom => decode a ∈ A)
    B.image decode = A ∧ F.incidence.PieceIsThirtyThreeB Finset.univ B := by
  intro F atoms decode B
  have injective : Function.Injective decode := fun _ _ h => atoms.injective (Subtype.ext h)
  have image : B.image decode = A := by
    ext a
    constructor
    · rintro member
      obtain ⟨b, native, rfl⟩ := Finset.mem_image.mp member
      exact (Finset.mem_filter.mp native).2
    · intro member
      have retained : decide (a ∈ Sᶜ) = false := by simpa using inside member
      let b := atoms.symm ⟨a, retained⟩
      have decoded : decode b = a := congrArg Subtype.val (atoms.apply_symm_apply _)
      exact Finset.mem_image.mpr ⟨b,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, decoded.symm ▸ member⟩, decoded⟩
  obtain ⟨x, y, different, pair, bond, firstDegree, secondDegree⟩ := shape.1
  have xMember : x ∈ B.image decode := image.symm ▸ (pair.symm ▸ (by simp))
  have yMember : y ∈ B.image decode := image.symm ▸ (pair.symm ▸ (by simp))
  obtain ⟨m, mMember, mDecoded⟩ := Finset.mem_image.mp xMember
  obtain ⟨n, nMember, nDecoded⟩ := Finset.mem_image.mp yMember
  have nativeDifferent : m ≠ n := fun same =>
    different (mDecoded.symm.trans ((congrArg decode same).trans nDecoded))
  have nativePair : B = {m, n} := by
    apply Finset.image_injective injective
    rw [image, Finset.image_insert, Finset.image_singleton, mDecoded, nDecoded]
    exact pair
  have nativeThirty : F.incidence.PieceIsThirtyThree Finset.univ B := by
    refine ⟨m, n, nativeDifferent, nativePair, ?_, ?_, ?_⟩
    · have mapped := (q1217_actual_fixed_piece_bond_iff data wf regular S ∅ B m n
        mMember nMember nativeDifferent).mpr (by
          change data.incidence.PieceBondBetween (S \ ∅) (B.image decode) (decode m) (decode n)
          rw [Finset.sdiff_empty, image, mDecoded, nDecoded]
          exact bond)
      simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true] using mapped
    · have mapped := q1217_actual_fixed_piece_degree data wf regular S ∅ B
        (fun _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_empty _⟩) m mMember
      simp only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true,
        Finset.sdiff_empty] at mapped
      change F.incidence.pieceDegree Finset.univ B m =
        data.incidence.pieceDegree S (B.image decode) (decode m) at mapped
      rw [image, mDecoded] at mapped
      exact mapped.trans firstDegree
    · have mapped := q1217_actual_fixed_piece_degree data wf regular S ∅ B
        (fun _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_empty _⟩) n nMember
      simp only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true,
        Finset.sdiff_empty] at mapped
      change F.incidence.pieceDegree Finset.univ B n =
        data.incidence.pieceDegree S (B.image decode) (decode n) at mapped
      rw [image, nDecoded] at mapped
      exact mapped.trans secondDegree
  refine ⟨image, nativeThirty, ?_⟩
  intro nativeA
  have reflected := p1218_actual_fixed_thirtyThreeA data wf regular S ∅ B
    (fun _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_empty _⟩)
    (by simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true] using nativeA)
  rw [Finset.sdiff_empty, image] at reflected
  exact shape.2 reflected

private theorem free_whole_B
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom)
    (shape : data.incidence.PieceIsThirtyThreeB Finset.univ A) :
    (generalCutOutputData data wf A true).incidence.PieceIsThirtyThreeB
      Finset.univ Finset.univ := by
  let F := generalCutOutputData data wf A true
  let atoms := generalCutOutputAtomEquiv data wf A true
  let decode := fun a : F.incidence.Atom => (atoms a).val
  have injective : Function.Injective decode := fun _ _ h => atoms.injective (Subtype.ext h)
  have image : Finset.univ.image decode = A := by
    ext a
    constructor
    · rintro member
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp member
      exact of_decide_eq_true (atoms b).property
    · intro member
      let b := atoms.symm ⟨a, decide_eq_true member⟩
      exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _,
        congrArg Subtype.val (atoms.apply_symm_apply _)⟩
  obtain ⟨x, y, different, pair, bond, firstDegree, secondDegree⟩ := shape.1
  have xMember : x ∈ A := pair.symm ▸ (by simp)
  have yMember : y ∈ A := pair.symm ▸ (by simp)
  let m := atoms.symm ⟨x, decide_eq_true xMember⟩
  let n := atoms.symm ⟨y, decide_eq_true yMember⟩
  have mDecoded : decode m = x := congrArg Subtype.val (atoms.apply_symm_apply _)
  have nDecoded : decode n = y := congrArg Subtype.val (atoms.apply_symm_apply _)
  have nativeDifferent : m ≠ n := fun equal =>
    different (mDecoded.symm.trans ((congrArg decode equal).trans nDecoded))
  have nativePair : (Finset.univ : Finset F.incidence.Atom) = {m, n} := by
    apply Finset.image_injective injective
    rw [image, Finset.image_insert, Finset.image_singleton, mDecoded, nDecoded]
    exact pair
  have nativeThirty : F.incidence.PieceIsThirtyThree Finset.univ Finset.univ := by
    refine ⟨m, n, nativeDifferent, nativePair, ?_, ?_, ?_⟩
    · have mapped := (q1217_actual_free_piece_bond_iff data wf A ∅ (Finset.empty_subset _)
        Finset.univ m n (Finset.mem_univ _) (Finset.mem_univ _) nativeDifferent).mpr (by
          change data.incidence.PieceBondBetween (Finset.univ \ ∅)
            (Finset.univ.image decode) (decode m) (decode n)
          rw [Finset.sdiff_empty, image, mDecoded, nDecoded]
          exact bond)
      simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true] using mapped
    · have mapped := q1217_actual_native_free_whole_degree data wf regular A m
      change F.incidence.pieceDegree Finset.univ Finset.univ m =
        data.incidence.pieceDegree Finset.univ A (decode m) at mapped
      rw [mDecoded] at mapped
      exact mapped.trans firstDegree
    · have mapped := q1217_actual_native_free_whole_degree data wf regular A n
      change F.incidence.pieceDegree Finset.univ Finset.univ n =
        data.incidence.pieceDegree Finset.univ A (decode n) at mapped
      rw [nDecoded] at mapped
      exact mapped.trans secondDegree
  refine ⟨nativeThirty, ?_⟩
  intro nativeA
  have reflected := p1218_actual_free_thirtyThreeA data wf regular A ∅ (Finset.empty_subset _)
    Finset.univ (fun _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_empty _⟩)
    (by simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true] using nativeA)
  rw [Finset.sdiff_empty, image] at reflected
  exact shape.2 reflected

private theorem bond_direction
    (source : MoleculeData) (wf : source.WellFormed)
    (first second : source.incidence.Atom)
    (allAtoms : (Finset.univ : Finset source.incidence.Atom) = {first, second})
    (bond : source.incidence.Edge) (bondForm : source.incidence.edgeForm bond = .bond) :
    source.incidence.ParentVia bond first second ∨
      source.incidence.ParentVia bond second first := by
  classical
  let certified : source.incidence.BondEdge := ⟨bond, bondForm⟩
  have endpoints := wf.bondOrientation.parentVia_endpoints certified
  have different := wf.parentAcyclic.parent_ne ⟨bond, endpoints⟩
  have exhaustive : ∀ atom : source.incidence.Atom, atom = first ∨ atom = second := by
    intro atom
    have member : atom ∈ ({first, second} : Finset source.incidence.Atom) := by
      rw [← allAtoms]
      exact Finset.mem_univ atom
    simpa only [Finset.mem_insert, Finset.mem_singleton] using member
  rcases exhaustive (wf.bondOrientation.parentAtom certified) with parent | parent
  · rcases exhaustive (wf.bondOrientation.childAtom certified) with child | child
    · exact False.elim (different (parent.trans child.symm))
    · exact Or.inl (by simpa only [parent, child] using endpoints)
  · rcases exhaustive (wf.bondOrientation.childAtom certified) with child | child
    · exact Or.inr (by simpa only [parent, child] using endpoints)
    · exact False.elim (different (parent.trans child.symm))

private theorem whole_bond_of_parentVia
    (M : RawIncidence) (bond : M.Edge) (parent child : M.Atom)
    (incidence : M.ParentVia bond parent child) :
    M.PieceBondBetween Finset.univ Finset.univ parent child := by
  classical
  obtain ⟨p, parentOwner, parentSide, parentEdge⟩ :=
    (M.edgeAtAtomOnSide_iff parent .bottom bond).mp incidence.2.1
  obtain ⟨q, childOwner, childSide, childEdge⟩ :=
    (M.edgeAtAtomOnSide_iff child .top bond).mp incidence.2.2
  refine ⟨p, q, parentOwner, childOwner, ?_, ?_, ?_, ?_⟩
  · exact (M.piecePortForm_of_inside (M.segmentIntact_univ _) (M.segmentIntact_univ _)).trans
      ((congrArg M.edgeForm parentEdge).trans incidence.1)
  · exact (M.piecePortForm_of_inside (M.segmentIntact_univ _) (M.segmentIntact_univ _)).trans
      ((congrArg M.edgeForm childEdge).trans incidence.1)
  · refine Or.inl ⟨parentSide, bond, incidence.2.2, ?_⟩
    rw [parentEdge]
  · refine Or.inr ⟨childSide, bond, incidence.2.1, ?_⟩
    rw [childEdge]

private theorem unique_two_C_bond
    (source : MoleculeData) (wf : source.WellFormed)
    (noTwo : source.incidence.NoTwoOvSegments) (allC : source.IsCMolecule)
    (first second : source.incidence.Atom) (different : first ≠ second)
    (allAtoms : (Finset.univ : Finset source.incidence.Atom) = {first, second})
    (bond : source.incidence.Edge) (bondForm : source.incidence.edgeForm bond = .bond) :
    ∀ edge : source.incidence.Edge, source.incidence.edgeForm edge = .bond → edge = bond := by
  have endpoint (edge : source.incidence.Edge) (form : source.incidence.edgeForm edge = .bond) :
      first ∈ source.incidence.segmentAtoms edge ∧ second ∈ source.incidence.segmentAtoms edge := by
    rcases bond_direction source wf first second allAtoms edge form with forward | backward
    · obtain ⟨p, owner, _, atEdge⟩ := (source.incidence.edgeAtAtomOnSide_iff _ _ _).mp forward.2.1
      obtain ⟨q, owner', _, atEdge'⟩ := (source.incidence.edgeAtAtomOnSide_iff _ _ _).mp forward.2.2
      exact ⟨(source.incidence.mem_segmentAtoms _ _).mpr
        ⟨p, owner, by rw [atEdge]; exact source.incidence.sameMaximalOvSegment_refl edge⟩,
        (source.incidence.mem_segmentAtoms _ _).mpr
        ⟨q, owner', by rw [atEdge']; exact source.incidence.sameMaximalOvSegment_refl edge⟩⟩
    · obtain ⟨p, owner, _, atEdge⟩ := (source.incidence.edgeAtAtomOnSide_iff _ _ _).mp backward.2.2
      obtain ⟨q, owner', _, atEdge'⟩ := (source.incidence.edgeAtAtomOnSide_iff _ _ _).mp backward.2.1
      exact ⟨(source.incidence.mem_segmentAtoms _ _).mpr
        ⟨p, owner, by rw [atEdge]; exact source.incidence.sameMaximalOvSegment_refl edge⟩,
        (source.incidence.mem_segmentAtoms _ _).mpr
        ⟨q, owner', by rw [atEdge']; exact source.incidence.sameMaximalOvSegment_refl edge⟩⟩
  intro edge form
  have old := endpoint edge form
  have distinguished := endpoint bond bondForm
  exact (allC.sameMaximalOvSegment_iff_eq edge bond).mp
    (noTwo first second different edge bond old.1 old.2 distinguished.1 distinguished.2)

private theorem restriction_owner_iff {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (r : ComponentRestrictionRealization source target components)
    (p : ComponentRestrictionPort source components)
    (a : ComponentRestrictionAtom source components) :
    target.incidence.portAtom (r.portEquiv p) = r.atomEquiv a ↔
      source.incidence.portAtom p.1 = a.1 := by
  rw [r.portAtom_map]
  constructor
  · intro same
    exact congrArg Subtype.val (r.atomEquiv.injective same)
  · intro same
    exact congrArg r.atomEquiv (Subtype.ext same)

private theorem restriction_whole_form {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (r : ComponentRestrictionRealization source target components)
    (p : ComponentRestrictionPort source components) :
    target.incidence.piecePortForm Finset.univ Finset.univ (r.portEquiv p) =
      source.incidence.piecePortForm Finset.univ Finset.univ p.1 := by
  calc
    target.incidence.piecePortForm Finset.univ Finset.univ (r.portEquiv p) =
        target.incidence.edgeForm (target.incidence.portEdge (r.portEquiv p)) :=
      target.incidence.piecePortForm_of_inside
        (target.incidence.segmentIntact_univ _) (target.incidence.segmentIntact_univ _)
    _ = source.incidence.edgeForm (source.incidence.portEdge p.1) := by
      rw [r.portEdge_map, r.edgeForm_map]
      rfl
    _ = source.incidence.piecePortForm Finset.univ Finset.univ p.1 :=
      (source.incidence.piecePortForm_of_inside
        (source.incidence.segmentIntact_univ _) (source.incidence.segmentIntact_univ _)).symm

private theorem restriction_whole_degree {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (r : ComponentRestrictionRealization source target components)
    (a : ComponentRestrictionAtom source components) :
    target.incidence.pieceDegree Finset.univ Finset.univ (r.atomEquiv a) =
      source.incidence.pieceDegree Finset.univ Finset.univ a.1 := by
  classical
  unfold RawIncidence.pieceDegree
  apply Finset.card_bij (fun q _ => (r.portEquiv.symm q).1)
  · intro q member
    obtain ⟨nativeOwner, nativeNonFixed⟩ :=
      (target.incidence.mem_nonFixedPiecePortsIn _ _ _ _).mp member
    let p := r.portEquiv.symm q
    have mappedOwner : target.incidence.portAtom (r.portEquiv p) = r.atomEquiv a := by
      simpa only [p, Equiv.apply_symm_apply] using nativeOwner
    have owner := (restriction_owner_iff r p a).mp mappedOwner
    refine (source.incidence.mem_nonFixedPiecePortsIn _ _ _ _).mpr ⟨owner, ?_⟩
    intro fixed
    have mappedFixed := (restriction_whole_form r p).trans fixed
    apply nativeNonFixed
    simpa only [p, Equiv.apply_symm_apply] using mappedFixed
  · intro first _ second _ same
    exact r.portEquiv.symm.injective (Subtype.ext same)
  · intro q member
    obtain ⟨owner, nonFixed⟩ :=
      (source.incidence.mem_nonFixedPiecePortsIn _ _ _ _).mp member
    let p := ComponentRestrictionConstruction.portAtRetainedAtom components a q owner
    refine ⟨r.portEquiv p, ?_, ?_⟩
    · refine (target.incidence.mem_nonFixedPiecePortsIn _ _ _ _).mpr
        ⟨(restriction_owner_iff r p a).mpr owner, ?_⟩
      intro fixed
      exact nonFixed ((restriction_whole_form r p).symm.trans fixed)
    · exact congrArg Subtype.val (r.portEquiv.symm_apply_apply p)

private theorem restriction_two_reflect {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (r : ComponentRestrictionRealization source target components)
    (allC : source.IsCMolecule) (removed survivor : ComponentRestrictionAtom source components)
    (shape : target.incidence.PieceIsTwoAt
      (Finset.univ.erase (r.atomEquiv removed)) {r.atomEquiv survivor} (r.atomEquiv survivor)) :
    source.incidence.PieceIsTwoAt (Finset.univ.erase removed.1) {survivor.1} survivor.1 := by
  refine ⟨(p1217_erase_singleton_pieceDegree r removed survivor).symm.trans shape.1, ?_, ?_⟩
  · intro kind
    have nativeKind : target.incidence.atomKind (r.atomEquiv survivor) = .C :=
      (r.atomKind_map survivor).trans kind
    rcases shape.2.1 nativeKind with top | bottom
    · left
      intro q member
      obtain ⟨owner, fixed⟩ := (source.incidence.mem_fixedPiecePortsAt _ _ _ _).mp member
      let p := ComponentRestrictionConstruction.portAtRetainedAtom components survivor q owner
      have mapped : r.portEquiv p ∈ target.incidence.fixedPiecePortsAt
          (Finset.univ.erase (r.atomEquiv removed)) {r.atomEquiv survivor} (r.atomEquiv survivor) := by
        apply (target.incidence.mem_fixedPiecePortsAt _ _ _ _).mpr
        exact ⟨(restriction_owner_iff r p survivor).mpr owner,
          (p1217_erase_singleton_piecePortForm r removed survivor p owner).trans fixed⟩
      exact (r.portSide_map p).symm.trans (top _ mapped)
    · right
      intro q member
      obtain ⟨owner, fixed⟩ := (source.incidence.mem_fixedPiecePortsAt _ _ _ _).mp member
      let p := ComponentRestrictionConstruction.portAtRetainedAtom components survivor q owner
      have mapped : r.portEquiv p ∈ target.incidence.fixedPiecePortsAt
          (Finset.univ.erase (r.atomEquiv removed)) {r.atomEquiv survivor} (r.atomEquiv survivor) := by
        apply (target.incidence.mem_fixedPiecePortsAt _ _ _ _).mpr
        exact ⟨(restriction_owner_iff r p survivor).mpr owner,
          (p1217_erase_singleton_piecePortForm r removed survivor p owner).trans fixed⟩
      exact (r.portSide_map p).symm.trans (bottom _ mapped)
  · intro kind
    rw [allC survivor.1] at kind
    exact AtomKind.noConfusion kind

/- The datum is the literal pullback on this complete component. History
fields also retain source identities; no new near, link or cut is chosen. -/
noncomputable def q1217ActualNonweakBComponentDatum
    (source : MoleculeData) (wf : source.WellFormed)
    (component : source.incidence.MoleculeComponent) {d : ℕ}
    (D : source.incidence.SplittingData d) :
    (componentRestrictionData source wf {component}).incidence.SplittingData d := by
  let r := ComponentRestrictionConstruction.canonicalComponentRestrictionRealization wf {component}
  let target := componentRestrictionData source wf {component}
  let atom : target.incidence.Atom → source.incidence.Atom := fun a => (r.atomEquiv.symm a).val
  let edge : target.incidence.Edge → source.incidence.Edge := fun e => (r.edgeEquiv.symm e).val
  let port : target.incidence.Port → source.incidence.Port := fun p => (r.portEquiv.symm p).val
  exact {
    eps := D.eps
    eps_pos := D.eps_pos
    x := fun e => D.x (edge e)
    v := fun e => D.v (edge e)
    t := fun a => D.t (atom a)
    initialLink := fun e f => D.initialLink (edge e) (edge f)
    initialLink_symm := fun _ _ linked => D.initialLink_symm _ _ linked
    precedesCut := fun S T => D.precedesCut (S.image atom) (T.image atom)
    freeEndOrBondIn := fun S p => D.freeEndOrBondIn (S.image atom) (port p)
    layer := fun a => D.layer (atom a) }

private theorem component_weak_atom_reflect
    (source : MoleculeData) (wf : source.WellFormed)
    (component : source.incidence.MoleculeComponent) {d : ℕ}
    (D : source.incidence.SplittingData d)
    (a : (componentRestrictionData source wf {component}).incidence.Atom) :
    (componentRestrictionData source wf {component}).incidence.definition1216WeaklyDegenerateAtom
      (q1217ActualNonweakBComponentDatum source wf component D) a →
    source.incidence.definition1216WeaklyDegenerateAtom D
      ((ComponentRestrictionConstruction.canonicalComponentRestrictionRealization wf
        {component}).atomEquiv.symm a).val := by
  let target := componentRestrictionData source wf {component}
  let r := ComponentRestrictionConstruction.canonicalComponentRestrictionRealization wf {component}
  let atom := r.atomEquiv.symm a
  rintro ⟨e, f, kind, incident, incident', different, near⟩
  let ee := r.edgeEquiv.symm e
  let ff := r.edgeEquiv.symm f
  have oldIncident (edge : target.incidence.Edge) (member : edge ∈ target.incidence.edgesAtAtom a) :
      (r.edgeEquiv.symm edge).val ∈ source.incidence.edgesAtAtom atom.val := by
    obtain ⟨p, owner, atEdge⟩ := (target.incidence.mem_edgesAtAtom a edge).mp member
    have nativeSide : target.incidence.EdgeAtAtomOnSide (r.atomEquiv atom)
        (target.incidence.portSide p) (r.edgeEquiv (r.edgeEquiv.symm edge)) := by
      simpa only [atom, Equiv.apply_symm_apply] using
        (target.incidence.edgeAtAtomOnSide_iff a (target.incidence.portSide p) edge).mpr
          ⟨p, owner, rfl, atEdge⟩
    have oldSide := (r.edgeAtAtomOnSide_iff atom (target.incidence.portSide p)
      (r.edgeEquiv.symm edge)).mp nativeSide
    obtain ⟨q, qOwner, _, qEdge⟩ := (source.incidence.edgeAtAtomOnSide_iff _ _ _).mp oldSide
    exact (source.incidence.mem_edgesAtAtom _ _).mpr ⟨q, qOwner, qEdge⟩
  have oldKind : source.incidence.atomKind atom.val = .C := by
    have mapped := r.atomKind_map atom
    rw [Equiv.apply_symm_apply] at mapped
    exact mapped.symm.trans kind
  refine ⟨ee.val, ff.val, oldKind, oldIncident e incident, oldIncident f incident', ?_, ?_⟩
  · intro equal
    exact different (r.edgeEquiv.symm.injective (Subtype.ext equal))
  · change dist (D.v ee.val) (D.v ff.val) ≤ D.epsUpsilon at near
    exact near

private theorem component_weak_pair_reflect
    (source : MoleculeData) (wf : source.WellFormed)
    (component : source.incidence.MoleculeComponent) (allC : source.IsCMolecule)
    {d : ℕ} (D : source.incidence.SplittingData d)
    (a b : (componentRestrictionData source wf {component}).incidence.Atom) :
    (componentRestrictionData source wf {component}).incidence.definition1216WeaklyDegeneratePair
      (q1217ActualNonweakBComponentDatum source wf component D) a b →
    source.incidence.definition1216WeaklyDegeneratePair D
      ((ComponentRestrictionConstruction.canonicalComponentRestrictionRealization wf
        {component}).atomEquiv.symm a).val
      ((ComponentRestrictionConstruction.canonicalComponentRestrictionRealization wf
        {component}).atomEquiv.symm b).val := by
  let target := componentRestrictionData source wf {component}
  let r := ComponentRestrictionConstruction.canonicalComponentRestrictionRealization wf {component}
  have targetC : target.IsCMolecule := by
    intro atom
    have kind := r.atomKind_map (r.atomEquiv.symm atom)
    rw [Equiv.apply_symm_apply] at kind
    exact kind.trans (allC _)
  have parent (x y : target.incidence.Atom) (h : target.incidence.OvParent x y) :
      source.incidence.OvParent (r.atomEquiv.symm x).val (r.atomEquiv.symm y).val := by
    obtain ⟨upper, lower, up, low, chain⟩ := h
    have same : target.incidence.SameMaximalOvSegment lower upper :=
      Relation.ReflTransGen.mono (fun _ _ step => Or.inl step) _ _ chain
    have equal := (targetC.sameMaximalOvSegment_iff_eq lower upper).mp same
    let edge := r.edgeEquiv.symm upper
    have oldUp := (r.edgeAtAtomOnSide_iff (r.atomEquiv.symm x) .bottom edge).mp
      (by simpa only [edge, Equiv.apply_symm_apply] using up)
    have oldLow := (r.edgeAtAtomOnSide_iff (r.atomEquiv.symm y) .top edge).mp
      (by simpa only [edge, Equiv.apply_symm_apply, equal] using low)
    exact ⟨edge.val, edge.val, oldUp, oldLow, Relation.ReflTransGen.refl⟩
  rintro ⟨different, adjacent, _kind, _kind', near⟩
  refine ⟨fun equal => different (r.atomEquiv.symm.injective (Subtype.ext equal)), ?_,
    allC _, allC _, ?_⟩
  · rcases adjacent with forward | backward
    · exact Or.inl (parent a b forward)
    · exact Or.inr (parent b a backward)
  · change |D.t (r.atomEquiv.symm a).val - D.t (r.atomEquiv.symm b).val| ≤ D.epsUpsilon at near
    exact near

private theorem canonical_B_geometry
    (source : MoleculeData) (wf : source.WellFormed)
    (regular : source.incidence.IsRegular) (noTwo : source.incidence.NoTwoOvSegments)
    (shape : source.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ)
    (allC : source.IsCMolecule) :
    ∃ bond : source.incidence.Edge, source.incidence.edgeForm bond = .bond ∧
      let component := source.incidence.moleculeComponentOfEdge bond
      let target := componentRestrictionData source wf {component}
      target.incidence.IsRegular ∧
        target.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
        target.IsCMolecule ∧ target.incidence.edgeCount = 7 := by
  obtain ⟨first, second, different, allAtoms, sourceBond, firstDegree, secondDegree⟩ := shape.1
  obtain ⟨p, _q, _owner, _owner', pForm, _qForm, _sees, _sees'⟩ := sourceBond
  let bond := source.incidence.portEdge p
  have bondForm : source.incidence.edgeForm bond = .bond := by
    rw [source.incidence.piecePortForm_of_inside
      (source.incidence.segmentIntact_univ _) (source.incidence.segmentIntact_univ _)] at pForm
    exact pForm
  let component := source.incidence.moleculeComponentOfEdge bond
  let target := componentRestrictionData source wf {component}
  let r := ComponentRestrictionConstruction.canonicalComponentRestrictionRealization wf {component}
  let retainedBond : ComponentRestrictionEdge source {component} := ⟨bond, by
    rw [source.mem_edgesInMoleculeComponents_iff]
    exact Finset.mem_singleton.mpr rfl⟩
  have direction := bond_direction source wf first second allAtoms bond bondForm
  have firstMember : first ∈ source.atomsInMoleculeComponents {component} := by
    rcases direction with forward | backward
    · exact (ComponentRestrictionAtom.ofEdgeAt retainedBond first .bottom forward.2.1).2
    · exact (ComponentRestrictionAtom.ofEdgeAt retainedBond first .top backward.2.2).2
  have secondMember : second ∈ source.atomsInMoleculeComponents {component} := by
    rcases direction with forward | backward
    · exact (ComponentRestrictionAtom.ofEdgeAt retainedBond second .top forward.2.2).2
    · exact (ComponentRestrictionAtom.ofEdgeAt retainedBond second .bottom backward.2.1).2
  have allRetained : ∀ atom : source.incidence.Atom,
      atom ∈ source.atomsInMoleculeComponents {component} := by
    intro atom
    have member : atom ∈ ({first, second} : Finset source.incidence.Atom) := by
      rw [← allAtoms]
      exact Finset.mem_univ atom
    rcases Finset.mem_insert.mp member with same | member
    · exact same.symm ▸ firstMember
    · exact (Finset.mem_singleton.mp member).symm ▸ secondMember
  let firstRetained : ComponentRestrictionAtom source {component} := ⟨first, firstMember⟩
  let secondRetained : ComponentRestrictionAtom source {component} := ⟨second, secondMember⟩
  have nativeDifferent : r.atomEquiv firstRetained ≠ r.atomEquiv secondRetained := by
    intro same
    exact different (congrArg Subtype.val (r.atomEquiv.injective same))
  have nativeAtoms : (Finset.univ : Finset target.incidence.Atom) =
      {r.atomEquiv firstRetained, r.atomEquiv secondRetained} := by
    ext atom
    constructor
    · intro _
      let original := r.atomEquiv.symm atom
      have member : original.val ∈ ({first, second} : Finset source.incidence.Atom) := by
        rw [← allAtoms]
        exact Finset.mem_univ _
      rcases Finset.mem_insert.mp member with firstMember' | secondMember'
      · apply Finset.mem_insert.mpr
        left
        exact (r.atomEquiv.apply_symm_apply atom).symm.trans
          (congrArg r.atomEquiv (Subtype.ext firstMember'))
      · apply Finset.mem_insert.mpr
        right
        apply Finset.mem_singleton.mpr
        exact (r.atomEquiv.apply_symm_apply atom).symm.trans
          (congrArg r.atomEquiv (Subtype.ext (Finset.mem_singleton.mp secondMember')))
    · intro _
      exact Finset.mem_univ _
  have nativeBond : target.incidence.PieceBondBetween Finset.univ Finset.univ
      (r.atomEquiv firstRetained) (r.atomEquiv secondRetained) := by
    rcases direction with forward | backward
    · exact whole_bond_of_parentVia target.incidence (r.edgeEquiv retainedBond)
        (r.atomEquiv firstRetained) (r.atomEquiv secondRetained)
        ((r.parentVia_iff retainedBond firstRetained secondRetained).mpr forward)
    · obtain ⟨s, t, sOwner, tOwner, sForm, tForm, sSees, tSees⟩ :=
        whole_bond_of_parentVia target.incidence (r.edgeEquiv retainedBond)
          (r.atomEquiv secondRetained) (r.atomEquiv firstRetained)
          ((r.parentVia_iff retainedBond secondRetained firstRetained).mpr backward)
      exact ⟨t, s, tOwner, sOwner, tForm, sForm, tSees, sSees⟩
  have nativeThirty : target.incidence.PieceIsThirtyThree Finset.univ Finset.univ :=
    ⟨r.atomEquiv firstRetained, r.atomEquiv secondRetained, nativeDifferent,
      nativeAtoms, nativeBond, (restriction_whole_degree r firstRetained).trans firstDegree,
      (restriction_whole_degree r secondRetained).trans secondDegree⟩
  have nativeC : target.IsCMolecule := by
    intro atom
    have mapped := r.atomKind_map (r.atomEquiv.symm atom)
    rw [Equiv.apply_symm_apply] at mapped
    exact mapped.trans (allC _)
  have nativeB : target.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ := by
    refine ⟨nativeThirty, ?_⟩
    rintro ⟨_thirty, a, b, distinct, pair, two⟩
    let aa := r.atomEquiv.symm a
    let bb := r.atomEquiv.symm b
    have originalPair : (Finset.univ : Finset source.incidence.Atom) = {aa.val, bb.val} := by
      ext atom
      constructor
      · intro _
        let original : ComponentRestrictionAtom source {component} := ⟨atom, allRetained atom⟩
        have member : r.atomEquiv original ∈ ({a, b} : Finset target.incidence.Atom) := by
          rw [← pair]
          exact Finset.mem_univ _
        rcases Finset.mem_insert.mp member with same | member
        · apply Finset.mem_insert.mpr
          left
          have equal := congrArg r.atomEquiv.symm same
          rw [Equiv.symm_apply_apply] at equal
          exact congrArg Subtype.val equal
        · apply Finset.mem_insert.mpr
          right
          apply Finset.mem_singleton.mpr
          have equal := congrArg r.atomEquiv.symm (Finset.mem_singleton.mp member)
          rw [Equiv.symm_apply_apply] at equal
          exact congrArg Subtype.val equal
      · intro _
        exact Finset.mem_univ _
    apply shape.2
    refine ⟨shape.1, aa.val, bb.val,
      fun equal => distinct (r.atomEquiv.symm.injective (Subtype.ext equal)), originalPair, ?_⟩
    apply restriction_two_reflect r allC aa bb
    simpa only [aa, bb, Equiv.apply_symm_apply] using two
  have unique := unique_two_C_bond source wf noTwo allC first second different allAtoms bond bondForm
  have nativeForm : target.incidence.edgeForm (r.edgeEquiv retainedBond) = .bond :=
    (r.edgeForm_map retainedBond).trans bondForm
  have nativeUnique : ∀ edge : target.incidence.Edge,
      target.incidence.edgeForm edge = .bond → edge = r.edgeEquiv retainedBond := by
    intro edge form
    let original := r.edgeEquiv.symm edge
    have oldForm : source.incidence.edgeForm original.val = .bond := by
      have mapped := r.edgeForm_map original
      rw [Equiv.apply_symm_apply] at mapped
      exact mapped.symm.trans form
    have same : original = retainedBond := Subtype.ext (unique original.val oldForm)
    exact (r.edgeEquiv.apply_symm_apply edge).symm.trans (congrArg r.edgeEquiv same)
  have hasAtom : (source.incidence.moleculeComponentAtoms component).Nonempty := by
    obtain ⟨anchor, side, selected, incidence⟩ :=
      (source.mem_atomsInMoleculeComponents_iff {component} first).mp firstMember
    refine ⟨first, (source.incidence.mem_moleculeComponentAtoms component first).mpr
      ⟨anchor, side, ?_, incidence⟩⟩
    change source.incidence.moleculeComponentOfEdge anchor ∈ {component} at selected
    exact Finset.mem_singleton.mp selected
  have noEmpty : ∀ edge : target.incidence.Edge, target.incidence.edgeForm edge ≠ .emptyEnd :=
    AtomBearingComponentNoEmpty.canonical_singleton_has_no_empty_edge source wf component hasAtom
  have emptySet : target.incidence.emptyEndEdges = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun edge member =>
      noEmpty edge ((target.incidence.mem_emptyEndEdges edge).mp member)
  have exhaustive : ∀ atom : target.incidence.Atom,
      atom = r.atomEquiv firstRetained ∨ atom = r.atomEquiv secondRetained := by
    intro atom
    have member : atom ∈ ({r.atomEquiv firstRetained, r.atomEquiv secondRetained} :
        Finset target.incidence.Atom) := by
      rw [← nativeAtoms]
      exact Finset.mem_univ _
    simpa only [Finset.mem_insert, Finset.mem_singleton] using member
  have two := OrientedTwoAtomSchedule.atomCount_eq_two _ _ nativeDifferent exhaustive
  have bondSet : target.incidence.bondEdges = {r.edgeEquiv retainedBond} := by
    ext edge
    simp only [target.incidence.mem_bondEdges, Finset.mem_singleton]
    exact ⟨nativeUnique edge, fun equal => equal.symm ▸ nativeForm⟩
  have edgeCount := target.incidence.card_edge_eq_two_mul_card_atom_add_card_line
    r.targetWellFormed.linePathWellFormed r.targetWellFormed.atomsHaveTwoTopPorts
    r.targetWellFormed.atomsHaveTwoBottomPorts
  have bondCount := target.incidence.card_bondEdges_add_card_line
    r.targetWellFormed.linePathWellFormed r.targetWellFormed.atomsHaveTwoTopPorts
    r.targetWellFormed.atomsHaveTwoBottomPorts
  have atomsCard : Fintype.card target.incidence.Atom = 2 := by
    simpa only [Identity.card] using two
  rw [atomsCard] at edgeCount bondCount
  rw [bondSet, Finset.card_singleton, emptySet, Finset.card_empty] at bondCount
  refine ⟨bond, bondForm, p1217_componentRestriction_isRegular r regular, nativeB, nativeC, ?_⟩
  have sevenCard : Fintype.card target.incidence.Edge = 7 := by omega
  simpa only [Identity.card] using sevenCard

/-- Transport the original pointwise ND certificate of one SAME raw B
step through its real current fixed carrier, its actual free cut, and the
atom-bearing canonical complete component. The two input ND fields are
exactly the source fields appended by the nonweak physical tally producer;
no target shape, target ND or geometric/source commuting law is supplied. -/
theorem q1217_actual_nonweak_thirtyThreeB_nondegenerate_transport
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (S A : Finset data.incidence.Atom) (inside : A ⊆ S)
    (shape : data.incidence.PieceIsThirtyThreeB S A)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (contact : ∀ atom, ((fun e => (D.x e, D.v e)), D.t) ∈
      (presentations atom).definition73RegularContactStateSet D.eps)
    (noAtom : ∀ a : data.incidence.Atom, a ∈ A →
      ¬ data.incidence.definition1216WeaklyDegenerateAtom D a)
    (noPair : ∀ a : data.incidence.Atom, a ∈ A → ∀ b : data.incidence.Atom, b ∈ A →
      ¬ data.incidence.definition1216WeaklyDegeneratePair D a b) :
    let current := generalCutOutputData data wf Sᶜ false
    let currentWf := generalCutOutputData_wellFormed data wf Sᶜ false
    let currentAtoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let currentPorts := generalCutOutputPortEquiv data wf Sᶜ false
    let B : Finset current.incidence.Atom :=
      Finset.univ.filter (fun a : current.incidence.Atom => (currentAtoms a).val ∈ A)
    let currentD := p1218_actual_output_splittingData data wf Sᶜ false D
    let free := generalCutOutputData current currentWf B true
    let freeWf := generalCutOutputData_wellFormed current currentWf B true
    let freeAtoms := generalCutOutputAtomEquiv current currentWf B true
    let freePorts := generalCutOutputPortEquiv current currentWf B true
    let freeD := p1218_actual_output_splittingData current currentWf B true currentD
    current.incidence.PieceIsThirtyThreeB Finset.univ B ∧
      free.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
      ∃ bond : free.incidence.Edge, free.incidence.edgeForm bond = .bond ∧
        let component := free.incidence.moleculeComponentOfEdge bond
        let target := componentRestrictionData free freeWf {component}
        let r := ComponentRestrictionConstruction.canonicalComponentRestrictionRealization
          freeWf {component}
        let targetD := q1217ActualNonweakBComponentDatum free freeWf component freeD
        target.incidence.IsRegular ∧
          target.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
          target.IsCMolecule ∧ target.incidence.edgeCount = 7 ∧
          targetD.eps = D.eps ∧
          (∀ a : target.incidence.Atom, targetD.t a =
            D.t (currentAtoms (freeAtoms (r.atomEquiv.symm a).val).val).val) ∧
          (∀ p : target.incidence.Port,
            let original := (currentPorts (freePorts (r.portEquiv.symm p).val).val).val
            (targetD.x (target.incidence.portEdge p), targetD.v (target.incidence.portEdge p)) =
              (D.x (data.incidence.portEdge original), D.v (data.incidence.portEdge original))) ∧
          (∀ a : target.incidence.Atom,
            ¬ target.incidence.definition1216WeaklyDegenerateAtom targetD a) ∧
          (∀ a b : target.incidence.Atom,
            ¬ target.incidence.definition1216WeaklyDegeneratePair targetD a b) := by
  intro current currentWf currentAtoms currentPorts B currentD free freeWf freeAtoms freePorts freeD
  have currentRegular := generalCutOutputData_isRegular data wf Sᶜ regular false
  have currentNoTwo := p1218_actual_output_noTwoOvSegments data wf noTwo Sᶜ false
  obtain ⟨_image, currentShape⟩ := fixed_pair_shape data wf regular S A inside shape
  have freeShape := free_whole_B current currentWf currentRegular B currentShape
  have freeRegular := generalCutOutputData_isRegular current currentWf B currentRegular true
  have freeNoTwo := p1218_actual_output_noTwoOvSegments current currentWf currentNoTwo B true
  have freeC : free.IsCMolecule := by
    intro atom
    exact p1218_thirtyThreeB_atoms_C freeWf.linePathWellFormed freeWf.parentAcyclic
      freeRegular freeNoTwo freeShape atom (Finset.mem_univ _)
  obtain ⟨bond, bondForm, targetRegular, targetShape, targetC, seven⟩ :=
    canonical_B_geometry free freeWf freeRegular freeNoTwo freeShape freeC
  refine ⟨currentShape, freeShape, bond, bondForm, targetRegular, targetShape, targetC, seven,
    rfl, (fun _ => rfl), ?_, ?_, ?_⟩
  · let component := free.incidence.moleculeComponentOfEdge bond
    let target := componentRestrictionData free freeWf {component}
    let r := ComponentRestrictionConstruction.canonicalComponentRestrictionRealization freeWf {component}
    let targetD := q1217ActualNonweakBComponentDatum free freeWf component freeD
    intro p
    let pp := r.portEquiv.symm p
    have componentPhase :
        (targetD.x (target.incidence.portEdge p), targetD.v (target.incidence.portEdge p)) =
        (freeD.x (free.incidence.portEdge pp.val), freeD.v (free.incidence.portEdge pp.val)) := by
      change (freeD.x (r.edgeEquiv.symm (target.incidence.portEdge p)).val,
        freeD.v (r.edgeEquiv.symm (target.incidence.portEdge p)).val) = _
      have mapped := r.portEdge_map pp
      rw [Equiv.apply_symm_apply] at mapped
      rw [mapped, Equiv.symm_apply_apply]
      rfl
    have currentContact := q1217_actual_output_regularContact data wf Sᶜ false D
      presentations contact currentWf.definition73AtomBranchPresentationFamily
    have freePhase := actual_port_phase current currentWf B true currentD
      currentWf.definition73AtomBranchPresentationFamily currentContact pp.val
    have currentPhase := actual_port_phase data wf Sᶜ false D presentations contact
      (freePorts pp.val).val
    exact componentPhase.trans (freePhase.trans currentPhase)
  · let component := free.incidence.moleculeComponentOfEdge bond
    let r := ComponentRestrictionConstruction.canonicalComponentRestrictionRealization freeWf {component}
    have currentContact := q1217_actual_output_regularContact data wf Sᶜ false D
      presentations contact currentWf.definition73AtomBranchPresentationFamily
    intro a weak
    have weakFree := component_weak_atom_reflect free freeWf component freeD a weak
    have weakCurrent := actual_weak_atom_reflect current currentWf B true currentD
      currentWf.definition73AtomBranchPresentationFamily currentContact
      (r.atomEquiv.symm a).val weakFree
    have weakOriginal := actual_weak_atom_reflect data wf Sᶜ false D presentations contact
      (freeAtoms (r.atomEquiv.symm a).val).val weakCurrent
    have freeMember : (freeAtoms (r.atomEquiv.symm a).val).val ∈ B :=
      of_decide_eq_true (freeAtoms (r.atomEquiv.symm a).val).property
    exact noAtom _ (Finset.mem_filter.mp freeMember).2 weakOriginal
  · let component := free.incidence.moleculeComponentOfEdge bond
    let r := ComponentRestrictionConstruction.canonicalComponentRestrictionRealization freeWf {component}
    intro a b weak
    have weakFree := component_weak_pair_reflect free freeWf component freeC freeD a b weak
    have weakCurrent := actual_free_weak_pair_reflect current currentWf B currentD
      (r.atomEquiv.symm a).val (r.atomEquiv.symm b).val weakFree
    have weakOriginal := actual_fixed_weak_pair_reflect data wf regular S D
      (freeAtoms (r.atomEquiv.symm a).val).val
      (freeAtoms (r.atomEquiv.symm b).val).val weakCurrent
    have first : (freeAtoms (r.atomEquiv.symm a).val).val ∈ B :=
      of_decide_eq_true (freeAtoms (r.atomEquiv.symm a).val).property
    have second : (freeAtoms (r.atomEquiv.symm b).val).val ∈ B :=
      of_decide_eq_true (freeAtoms (r.atomEquiv.symm b).val).property
    exact noPair _ (Finset.mem_filter.mp first).2 _ (Finset.mem_filter.mp second).2 weakOriginal

end

end Boltzmann.HardSphere

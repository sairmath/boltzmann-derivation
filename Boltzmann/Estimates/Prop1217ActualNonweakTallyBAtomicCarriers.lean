module

public import Boltzmann.Estimates.Prop1217ActualNonweakTallyBPortForms
public import Boltzmann.Estimates.Prop1217ActualNonweakThirtyThreeBNondegenerateTransport

/-!
# Actual atom-bearing B carriers of one recorded historical/direct step

Produce each whole B free output from the same original raw S/A, then
restrict to its genuine unique bond component. The complete singleton
restriction retains both actual atoms and all their owned ports. Only
this atomic target has no EMPTY, proved from its true atom membership;
all preceding whole-source EMPTY components remain exterior.

This module does not identify the whole historical free output with the
direct twice-cut output, and does not assert a source or signed-Q law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open Boltzmann.Molecule.ComponentRestrictionRealization

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- A produced canonical atom-bearing carrier. Its fields are conclusions
of the original B construction, including complete retained atoms and the
actual no-EMPTY proof. It is not a successful-carrier input to the producer. -/
structure q164ActualBAtomicCarrier (source : MoleculeData) (wf : source.WellFormed) where
  bond : source.incidence.Edge
  bondForm : source.incidence.edgeForm bond = .bond
  sourceRegular : source.incidence.IsRegular
  sourceShape : source.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ
  sourceC : source.IsCMolecule
  allRetained : ∀ a : source.incidence.Atom,
    a ∈ source.atomsInMoleculeComponents {source.incidence.moleculeComponentOfEdge bond}
  hasAtom : (source.incidence.moleculeComponentAtoms
    (source.incidence.moleculeComponentOfEdge bond)).Nonempty
  uniqueBond : ∀ e : source.incidence.Edge, source.incidence.edgeForm e = .bond → e = bond
  atomicRegular : (componentRestrictionData source wf
    {source.incidence.moleculeComponentOfEdge bond}).incidence.IsRegular
  atomicShape : (componentRestrictionData source wf
    {source.incidence.moleculeComponentOfEdge bond}).incidence.PieceIsThirtyThreeB Finset.univ Finset.univ
  atomicC : (componentRestrictionData source wf
    {source.incidence.moleculeComponentOfEdge bond}).IsCMolecule
  atomicSeven : (componentRestrictionData source wf
    {source.incidence.moleculeComponentOfEdge bond}).incidence.edgeCount = 7
  atomicNoEmpty : ∀ e : (componentRestrictionData source wf
    {source.incidence.moleculeComponentOfEdge bond}).incidence.Edge,
    (componentRestrictionData source wf
      {source.incidence.moleculeComponentOfEdge bond}).incidence.edgeForm e ≠ .emptyEnd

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

private theorem canonical_B_carrier
    (source : MoleculeData) (wf : source.WellFormed)
    (regular : source.incidence.IsRegular) (noTwo : source.incidence.NoTwoOvSegments)
    (shape : source.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ)
    (allC : source.IsCMolecule) :
    Nonempty (q164ActualBAtomicCarrier source wf) := by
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
  have sevenCard : Fintype.card target.incidence.Edge = 7 := by omega
  have seven : target.incidence.edgeCount = 7 := by
    simpa only [Identity.card] using sevenCard
  exact ⟨{
    bond := bond
    bondForm := bondForm
    sourceRegular := regular
    sourceShape := shape
    sourceC := allC
    allRetained := allRetained
    hasAtom := hasAtom
    uniqueBond := unique
    atomicRegular := p1217_componentRestriction_isRegular r regular
    atomicShape := nativeB
    atomicC := nativeC
    atomicSeven := seven
    atomicNoEmpty := noEmpty }⟩

namespace q164ActualBAtomicCarrier

variable {source : MoleculeData} {wf : source.WellFormed}

/-- The actual canonical complete singleton target, not the whole free output. -/
def data (carrier : q164ActualBAtomicCarrier source wf) : MoleculeData :=
  componentRestrictionData source wf {source.incidence.moleculeComponentOfEdge carrier.bond}

/-- Its exact canonical well-formedness is produced by component restriction. -/
theorem wellFormed (carrier : q164ActualBAtomicCarrier source wf) : carrier.data.WellFormed :=
  ComponentRestrictionConstruction.canonicalRestrictionWellFormed wf
    {source.incidence.moleculeComponentOfEdge carrier.bond}

/-- Every original atom is truly retained in this atomic target. -/
def atomEquiv (carrier : q164ActualBAtomicCarrier source wf) :
    carrier.data.incidence.Atom ≃ source.incidence.Atom := by
  let r := ComponentRestrictionConstruction.canonicalComponentRestrictionRealization wf
    {source.incidence.moleculeComponentOfEdge carrier.bond}
  exact {
    toFun := fun a => (r.atomEquiv.symm a).val
    invFun := fun a => r.atomEquiv ⟨a, carrier.allRetained a⟩
    left_inv := fun a => by
      apply r.atomEquiv.symm.injective
      rw [Equiv.symm_apply_apply]
    right_inv := fun a => by
      change (r.atomEquiv.symm (r.atomEquiv ⟨a, carrier.allRetained a⟩)).val = a
      rw [Equiv.symm_apply_apply] }

/-- All ports owned by these retained atoms are genuinely present. EMPTY
are not ports, and are not silently added to or erased from this equivalence. -/
def portEquiv (carrier : q164ActualBAtomicCarrier source wf) :
    carrier.data.incidence.Port ≃ source.incidence.Port := by
  let components : Finset source.incidence.MoleculeComponent :=
    {source.incidence.moleculeComponentOfEdge carrier.bond}
  let r := ComponentRestrictionConstruction.canonicalComponentRestrictionRealization wf components
  exact {
    toFun := fun p => (r.portEquiv.symm p).val
    invFun := fun p => r.portEquiv (ComponentRestrictionConstruction.portAtRetainedAtom components
      ⟨source.incidence.portAtom p, carrier.allRetained _⟩ p rfl)
    left_inv := fun p => by
      apply r.portEquiv.symm.injective
      rw [Equiv.symm_apply_apply]
      exact Subtype.ext rfl
    right_inv := fun p => by
      change (r.portEquiv.symm (r.portEquiv
        (ComponentRestrictionConstruction.portAtRetainedAtom components
          ⟨source.incidence.portAtom p, carrier.allRetained _⟩ p rfl))).val = p
      rw [Equiv.symm_apply_apply]
      rfl }

/-- The complete atom/port owner square is literal on the real restriction. -/
theorem portAtom_read (carrier : q164ActualBAtomicCarrier source wf)
    (p : carrier.data.incidence.Port) :
    source.incidence.portAtom (carrier.portEquiv p) =
      carrier.atomEquiv (carrier.data.incidence.portAtom p) := by
  let r := ComponentRestrictionConstruction.canonicalComponentRestrictionRealization wf
    {source.incidence.moleculeComponentOfEdge carrier.bond}
  let old := r.portEquiv.symm p
  have owner := r.portAtom_map old
  rw [Equiv.apply_symm_apply] at owner
  have decoded := congrArg (fun a => (r.atomEquiv.symm a).val) owner
  rw [Equiv.symm_apply_apply] at decoded
  dsimp only [data, atomEquiv, portEquiv]
  exact decoded.symm

/-- Exact edge status and side are read from the retained whole-source port. -/
theorem port_form_side (carrier : q164ActualBAtomicCarrier source wf)
    (p : carrier.data.incidence.Port) :
    carrier.data.incidence.edgeForm (carrier.data.incidence.portEdge p) =
        source.incidence.edgeForm (source.incidence.portEdge (carrier.portEquiv p)) ∧
      carrier.data.incidence.portSide p = source.incidence.portSide (carrier.portEquiv p) := by
  let r := ComponentRestrictionConstruction.canonicalComponentRestrictionRealization wf
    {source.incidence.moleculeComponentOfEdge carrier.bond}
  let old := r.portEquiv.symm p
  dsimp only [data, portEquiv]
  constructor
  · have edge := r.portEdge_map old
    rw [Equiv.apply_symm_apply] at edge
    rw [edge, r.edgeForm_map]
    rfl
  · have side := r.portSide_map old
    rwa [Equiv.apply_symm_apply] at side

end q164ActualBAtomicCarrier

/-- Choose one actual atomic B carrier from the true historical free B
cut of this SAME recorded T step. Selection is purely geometric and has no
point/state argument, so it is fixed over the physical profile cell. -/
def q164ActualHistoricalBAtomicCarrier {d : ℕ}
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (noTwo : data.incidence.NoTwoOvSegments)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (j : Fin T.steps.length)
    (shape : data.incidence.PieceIsThirtyThreeB (T.steps.get j).1 (T.steps.get j).2) :
    let stage := q164ActualFixedStageOfTally (d := d) data wf T j.val
    let B := Finset.univ.filter (fun a : stage.data.incidence.Atom => stage.atomMap a ∈ (T.steps.get j).2)
    let H := generalCutOutputData stage.data stage.wf B true
    let hWf := generalCutOutputData_wellFormed stage.data stage.wf B true
    q164ActualBAtomicCarrier H hWf := by
  intro stage B H hWf
  have currentGeometry := q164_actual_fixed_stage_regular_noTwo (d := d) data wf regular noTwo T j.val
  have currentShape := q164_actual_fixed_stage_recorded_B (d := d) data wf regular noTwo T start j shape
  have freeShape := free_whole_B stage.data stage.wf currentGeometry.1 B currentShape
  have freeRegular := generalCutOutputData_isRegular stage.data stage.wf B currentGeometry.1 true
  have freeNoTwo := p1218_actual_output_noTwoOvSegments stage.data stage.wf currentGeometry.2 B true
  have freeC : H.IsCMolecule := by
    intro atom
    exact p1218_thirtyThreeB_atoms_C hWf.linePathWellFormed hWf.parentAcyclic
      freeRegular freeNoTwo freeShape atom (Finset.mem_univ _)
  exact Classical.choice (canonical_B_carrier H hWf freeRegular freeNoTwo freeShape freeC)

/-- The direct twice-cut side also has its true atom-bearing restriction,
without requiring a successful native B/unique-bond/no-EMPTY input. -/
def q164ActualDirectBAtomicCarrier
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (noTwo : data.incidence.NoTwoOvSegments)
    (S A : Finset data.incidence.Atom) (inside : A ⊆ S)
    (shape : data.incidence.PieceIsThirtyThreeB S A) :
    let current := generalCutOutputData data wf Sᶜ false
    let currentWf := generalCutOutputData_wellFormed data wf Sᶜ false
    let currentAtoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let B := Finset.univ.filter (fun a : current.incidence.Atom => (currentAtoms a).val ∈ A)
    let F := generalCutOutputData current currentWf B true
    let fWf := generalCutOutputData_wellFormed current currentWf B true
    q164ActualBAtomicCarrier F fWf := by
  intro current currentWf currentAtoms B F fWf
  have currentRegular := generalCutOutputData_isRegular data wf Sᶜ regular false
  have currentNoTwo := p1218_actual_output_noTwoOvSegments data wf noTwo Sᶜ false
  have currentShape := (fixed_pair_shape data wf regular S A inside shape).2
  have freeShape := free_whole_B current currentWf currentRegular B currentShape
  have freeRegular := generalCutOutputData_isRegular current currentWf B currentRegular true
  have freeNoTwo := p1218_actual_output_noTwoOvSegments current currentWf currentNoTwo B true
  have freeC : F.IsCMolecule := by
    intro atom
    exact p1218_thirtyThreeB_atoms_C fWf.linePathWellFormed fWf.parentAcyclic
      freeRegular freeNoTwo freeShape atom (Finset.mem_univ _)
  exact Classical.choice (canonical_B_carrier F fWf freeRegular freeNoTwo freeShape freeC)

/-- Only the two actual atomic targets are matched on their full port
carriers. No whole-source EMPTY edge equivalence is asserted. -/
def q164ActualHistoricalDirectBAtomicPortEquiv {d : ℕ}
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (noTwo : data.incidence.NoTwoOvSegments)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (j : Fin T.steps.length)
    (shape : data.incidence.PieceIsThirtyThreeB (T.steps.get j).1 (T.steps.get j).2) :
    let h := q164ActualHistoricalBAtomicCarrier (d := d) data wf regular noTwo T start j shape
    let f := q164ActualDirectBAtomicCarrier data wf regular noTwo
      (T.steps.get j).1 (T.steps.get j).2 (T.piece_subset _ (List.get_mem T.steps j)) shape
    h.data.incidence.Port ≃ f.data.incidence.Port :=
  (q164ActualHistoricalBAtomicCarrier (d := d) data wf regular noTwo T start j shape).portEquiv.trans
    ((q164ActualHistoricalDirectRecordedPortEquiv (d := d) data wf T start j).trans
      (q164ActualDirectBAtomicCarrier data wf regular noTwo
        (T.steps.get j).1 (T.steps.get j).2 (T.piece_subset _ (List.get_mem T.steps j)) shape).portEquiv.symm)

/-- Complete port forms agree on the real canonical atomic targets. -/
theorem q164_actual_historical_direct_B_atomic_port_forms {d : ℕ}
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (noTwo : data.incidence.NoTwoOvSegments)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (j : Fin T.steps.length)
    (shape : data.incidence.PieceIsThirtyThreeB (T.steps.get j).1 (T.steps.get j).2) :
    let h := q164ActualHistoricalBAtomicCarrier (d := d) data wf regular noTwo T start j shape
    let f := q164ActualDirectBAtomicCarrier data wf regular noTwo
      (T.steps.get j).1 (T.steps.get j).2 (T.piece_subset _ (List.get_mem T.steps j)) shape
    ∀ p : h.data.incidence.Port,
      f.data.incidence.edgeForm (f.data.incidence.portEdge
          (q164ActualHistoricalDirectBAtomicPortEquiv (d := d) data wf regular noTwo T start j shape p)) =
        h.data.incidence.edgeForm (h.data.incidence.portEdge p) := by
  intro h f p
  let whole := q164ActualHistoricalDirectRecordedPortEquiv (d := d) data wf T start j
  have direct := (f.port_form_side (f.portEquiv.symm (whole (h.portEquiv p)))).1
  rw [Equiv.apply_symm_apply] at direct
  exact direct.trans
    ((q164_actual_historical_direct_recorded_B_port_forms (d := d)
      data wf regular noTwo T start j shape (h.portEquiv p)).trans (h.port_form_side p).1.symm)

end
end Boltzmann.HardSphere

module

public import Boltzmann.Molecule.Cutting.Prop1218StageFiveRemoteContact
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoRemoteCapacity

/-!
# Upper top-port capacity for actual remote contacts

The original region is closed under live children. A remote attachment
segment through a region atom must therefore meet it through a top port;
serial O atoms also carry such a top port on the same segment. Distinct
remote classes have distinct chosen segments, so at most two can pass
through a region atom. Actual first contact meets A and gives the capacity
twice the number of selected cut atoms, not two per arbitrary pair.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Original live-child closure includes every original intact ov-child. -/
theorem p1218_stageFive_region_ovChildClosed
    (path : M.LinePathWellFormed) {S A : Finset M.Atom}
    (closed : ∀ x ∈ A, ∀ y ∈ S, M.proposition1218LiveParent S x y → y ∈ A)
    {a b : M.Atom} (member : a ∈ A) (child : M.OvParentIn S a b) : b ∈ A := by
  have chain := (p1218_liveDown_of_ovParentIn path child).to_reflTransGen
  clear child
  induction chain with
  | refl => exact member
  | tail _ edge ih => exact closed _ ih _ (M.p1218_mem_of_liveParent edge).2 edge

/-- Every region atom on the chosen remote segment has a top port on
that very segment, including serial O atoms. -/
theorem p1218_stageFive_remoteChoice_topPort
    (path : M.LinePathWellFormed) {S A : Finset M.Atom}
    (closed : ∀ x ∈ A, ∀ y ∈ S, M.proposition1218LiveParent S x y → y ∈ A)
    (c : ↥(M.proposition1218StageTwoRemoteComponents S S A))
    {a : M.Atom} (member : a ∈ A)
    (onSegment : a ∈ M.segmentAtoms (M.proposition1218StageTwoRemoteChoice S S A c).edge) :
    ∃ p ∈ M.topPortsAt a, M.SameMaximalOvSegment
      (M.proposition1218StageTwoRemoteChoice S S A c).edge (M.portEdge p) := by
  let data := M.proposition1218StageTwoRemoteChoice S S A c
  obtain ⟨p, atom, same⟩ := (M.mem_segmentAtoms data.edge a).mp onSegment
  cases side : M.portSide p with
  | top => exact ⟨p, (M.mem_topPortsAt a p).mpr ⟨atom, side⟩, same⟩
  | bottom =>
      cases kind : M.atomKind a with
      | O =>
          obtain ⟨q, serial⟩ := M.exists_serialPartner path p
          have qAtom : M.portAtom q = a := serial.1.symm.trans atom
          have qSide : M.portSide q = .top := by
            cases qSide : M.portSide q with
            | top => rfl
            | bottom => exact absurd (side.trans qSide.symm) serial.2.1
          have portKind : M.atomKind (M.portAtom p) = .O := by rw [atom]; exact kind
          exact ⟨q, (M.mem_topPortsAt a q).mpr ⟨qAtom, qSide⟩,
            same.trans (M.sameMaximalOvSegment_of_serialPortsAt portKind serial)⟩
      | C =>
          have markOnPort : data.mark.1 ∈ M.segmentAtoms (M.portEdge p) := by
            rw [← M.segmentAtoms_congr same]
            exact data.mark_mem_segment
          have different : data.mark.1 ≠ M.portAtom p := by
            intro equal
            apply data.mark_outside
            rw [equal, atom]
            exact member
          have portKind : M.atomKind (M.portAtom p) = .C := by rw [atom]; exact kind
          have sees := M.seesAtom_of_cAtom_bottom path side portKind markOnPort different
          have child : M.OvParentIn S a data.mark.1 := by
            refine ⟨p, atom, side, (M.segmentIntact_congr S same).mp data.intact, ?_, sees⟩
            intro equal
            exact data.mark_outside (equal ▸ member)
          exact False.elim (data.mark_outside
            (p1218_stageFive_region_ovChildClosed path closed member child))

/-- Chosen remote segments inject into the two actual top ports at a. -/
theorem p1218_stageFive_remoteThrough_card_le_two
    (path : M.LinePathWellFormed) (top : M.AtomsHaveTwoTopPorts) {S A : Finset M.Atom}
    (closed : ∀ x ∈ A, ∀ y ∈ S, M.proposition1218LiveParent S x y → y ∈ A)
    {a : M.Atom} (member : a ∈ A) :
    (M.proposition1218StageTwoRemoteThrough S S A a).card ≤ 2 := by
  classical
  let C := M.proposition1218StageTwoRemoteThrough S S A a
  have witness : ∀ c : C, ∃ p ∈ M.topPortsAt a,
      M.SameMaximalOvSegment (M.proposition1218StageTwoRemoteChoice S S A c.val).edge
        (M.portEdge p) := by
    intro c
    exact p1218_stageFive_remoteChoice_topPort path closed c.val member
      (Finset.mem_filter.mp c.property).2
  let f : C → M.topPortsAt a := fun c =>
    ⟨Classical.choose (witness c), (Classical.choose_spec (witness c)).1⟩
  have injective : Function.Injective f := by
    intro c d equal
    apply Subtype.ext
    apply p1218_remoteSegment_injective path S S A
    change M.maximalOvSegmentOf (M.proposition1218StageTwoRemoteChoice S S A c.val).edge =
      M.maximalOvSegmentOf (M.proposition1218StageTwoRemoteChoice S S A d.val).edge
    apply (p1218_boundary_segmentOf_eq _ _).mpr
    have portEqual : (f c).val = (f d).val := congrArg Subtype.val equal
    have leftSame : M.SameMaximalOvSegment
        (M.proposition1218StageTwoRemoteChoice S S A c.val).edge
        (M.portEdge (f c).val) := (Classical.choose_spec (witness c)).2
    have rightSame : M.SameMaximalOvSegment
        (M.proposition1218StageTwoRemoteChoice S S A d.val).edge
        (M.portEdge (f d).val) := (Classical.choose_spec (witness d)).2
    rw [portEqual] at leftSame
    exact leftSame.trans (M.sameMaximalOvSegment_symm rightSame)
  have bound : C.card ≤ (M.topPortsAt a).card := Finset.card_le_card_of_injective injective
  simpa only [C, M.card_topPortsAt top a] using bound

/-- The same real contact assignment has capacity twice its cut atoms in A. -/
theorem p1218_stageFive_region_contactWeight_le
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {S A : Finset M.Atom}
    (forest : M.IsForestIn hbond S) (inside : A ⊆ S)
    (connected : ∀ x y : M.AtomIn A, M.PostCutSameComponentWithin S A x y)
    (closed : ∀ x ∈ A, ∀ y ∈ S, M.proposition1218LiveParent S x y → y ∈ A)
    (noTop : M.NoCTopFixedEndIn S S) (terminal : ∀ a ∈ S, M.degreeIn S a ≠ 2)
    (R : M.proposition1217Run) (start : R.start = S)
    (trace : M.proposition1218StageFiveRegionTrace S A S R.steps R.remaining)
    (contacts : ∀ c : ↥(M.proposition1218StageTwoRemoteComponents S S A),
      M.proposition1218StageTwoRemoteContact S S A R c)
    (sa : Finset M.Atom × Finset M.Atom) :
    M.proposition1218StageTwoContactWeight (fun c => (contacts c).cut) sa ≤
      2 * (sa.2 ∩ A).card := by
  classical
  let U : M.proposition1217UD := ⟨S, ∅, S, Finset.empty_union S, Finset.disjoint_empty_left S⟩
  have noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b := by
    intro _ _ b empty
    exact False.elim (Finset.notMem_empty b empty)
  have ovConnected : ∀ x y : M.AtomIn A,
      M.proposition1218SameOvComponentWithin S A x y :=
    fun x y => p1218_postCutSameComponent_ovConnected path (connected x y)
  have actions := (p1218_stageFive_regionTrace_actions path acyclic regular top bottom
    noTwo trace noTop).1
  have contactInRegion (c : ↥(M.proposition1218StageTwoRemoteComponents S S A)) :
      ((contacts c).cut.2 ∩ A ∩ M.segmentAtoms
        (M.proposition1218StageTwoRemoteChoice S S A c).edge).Nonempty := by
    let attachment := M.proposition1218StageTwoRemoteChoice S S A c
    let contact := contacts c
    exact p1218_region_firstTouch_meets_region path regular noTwo hbond (U := U)
      forest noReverse inside ovConnected terminal attachment.intact
      ⟨attachment.regionAtom, attachment.region_mem, attachment.region_mem_segment⟩
      R start actions contact.pieces contact.earlier contact.state contact.intact contact.touch
  let C : Finset ↥(M.proposition1218StageTwoRemoteComponents S S A) :=
    Finset.univ.filter fun c => (contacts c).cut = sa
  let incident := M.proposition1218StageTwoRemoteThrough S S A
  have contained : C ⊆ (sa.2 ∩ A).biUnion incident := by
    intro c member
    have equal := (Finset.mem_filter.mp member).2
    obtain ⟨a, hit⟩ := contactInRegion c
    obtain ⟨cutRegion, onSegment⟩ := Finset.mem_inter.mp hit
    rw [equal] at cutRegion
    exact Finset.mem_biUnion.mpr ⟨a, cutRegion,
      Finset.mem_filter.mpr ⟨Finset.mem_univ c, onSegment⟩⟩
  have bound (a : M.Atom) (member : a ∈ sa.2 ∩ A) : (incident a).card ≤ 2 :=
    p1218_stageFive_remoteThrough_card_le_two path top closed (Finset.mem_inter.mp member).2
  change C.card ≤ 2 * (sa.2 ∩ A).card
  calc
    C.card ≤ ((sa.2 ∩ A).biUnion incident).card := Finset.card_le_card contained
    _ ≤ ∑ a ∈ sa.2 ∩ A, (incident a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ sa.2 ∩ A, 2 := Finset.sum_le_sum bound
    _ = 2 * (sa.2 ∩ A).card := by simp [Nat.mul_comm]

end Boltzmann.Molecule.RawIncidence

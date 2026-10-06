module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoRegionFirstTouch

/-!
# Capacity of the original remote contact assignment

Each original region atom lies on at most two of the chosen remote whole
segments. Every such segment carries a bottom port at that atom. Serial O
atoms retain a bottom port on the same segment; a top port at a C atom
would put the remote mark above it and contradict the region's parent
closure. Distinct remote classes have distinct chosen maximal segments,
so choosing these ports gives an injection into the two bottom ports.

The actual first contacts already proved for the original J touch an A
atom on their chosen whole segment. Consequently their original fiber at
one recorded cut has size at most twice the number of its atoms in A.
An internal pair has capacity four and can have a fiber of size three.
No contact, segment choice, chronological index, or Run is replaced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Original remote classes whose fixed chosen whole segment contains a. -/
noncomputable def proposition1218StageTwoRemoteThrough (M : RawIncidence)
    (S L A : Finset M.Atom) (a : M.Atom) :
    Finset ↥(M.proposition1218StageTwoRemoteComponents S L A) := by
  classical
  exact Finset.univ.filter fun c => a ∈ M.segmentAtoms
    (M.proposition1218StageTwoRemoteChoice S L A c).edge

/-- Every region atom on a chosen remote segment has a bottom port on
that very segment, including when the atom is a serial O atom. -/
theorem p1218_remoteChoice_bottomPort
    (hpath : M.LinePathWellFormed)
    {U : M.proposition1217UD} {A : Finset M.Atom}
    (hno : ∀ x ∈ U.lower, ∀ y ∈ U.upper, ¬ M.Parent x y)
    (region : M.proposition1218StageTwoTwoMarkRegion U A)
    (c : ↥(M.proposition1218StageTwoRemoteComponents U.state U.lower A))
    {a : M.Atom} (ha : a ∈ A)
    (onSegment : a ∈ M.segmentAtoms
      (M.proposition1218StageTwoRemoteChoice U.state U.lower A c).edge) :
    ∃ p ∈ M.bottomPortsAt a,
      M.SameMaximalOvSegment
        (M.proposition1218StageTwoRemoteChoice U.state U.lower A c).edge
        (M.portEdge p) := by
  let data := M.proposition1218StageTwoRemoteChoice U.state U.lower A c
  cases kind : M.atomKind a with
  | O =>
      obtain ⟨p, atom, side, same⟩ :=
        M.r106_exists_bottom_port_on_segment hpath kind onSegment
      exact ⟨p, (M.mem_bottomPortsAt a p).mpr ⟨atom, side⟩, same⟩
  | C =>
      obtain ⟨p, atom, same⟩ := (M.mem_segmentAtoms data.edge a).mp onSegment
      cases side : M.portSide p with
      | bottom => exact ⟨p, (M.mem_bottomPortsAt a p).mpr ⟨atom, side⟩, same⟩
      | top =>
          have markOnPort : data.mark.1 ∈ M.segmentAtoms (M.portEdge p) := by
            rw [← M.segmentAtoms_congr same]
            exact data.mark_mem_segment
          have different : data.mark.1 ≠ M.portAtom p := by
            intro equal
            apply data.mark_outside
            rw [equal, atom]
            exact ha
          have portKind : M.atomKind (M.portAtom p) = .C := by
            simpa only [atom] using kind
          have sees := M.seesAtom_of_cAtom_top hpath side portKind markOnPort different
          obtain ⟨q, qAtom, qSide, portSame, qSees⟩ :=
            M.exists_bottom_port_of_seesAtom_top side sees
          have parent : M.OvParentIn U.state data.mark.1 a := by
            refine ⟨q, qAtom, qSide,
              (M.segmentIntact_congr U.state (same.trans portSame)).mp data.intact, ?_, ?_⟩
            · intro equal
              exact data.mark_outside (equal ▸ ha)
            · simpa only [atom] using qSees
          have lower := p1218_stageTwoDegreeThree_subset U.state U.lower data.mark.2
          exact False.elim (data.mark_outside
            (p1218_region_closed_under_ovParent hpath hno region ha lower parent))

/-- At most two original remote classes have their chosen segment through
one region atom, by injection into that atom's actual bottom ports. -/
theorem p1218_remoteThrough_card_le_two
    (hpath : M.LinePathWellFormed) (hbottom : M.AtomsHaveTwoBottomPorts)
    {U : M.proposition1217UD} {A : Finset M.Atom}
    (hno : ∀ x ∈ U.lower, ∀ y ∈ U.upper, ¬ M.Parent x y)
    (region : M.proposition1218StageTwoTwoMarkRegion U A)
    {a : M.Atom} (ha : a ∈ A) :
    (M.proposition1218StageTwoRemoteThrough U.state U.lower A a).card ≤ 2 := by
  classical
  let C := M.proposition1218StageTwoRemoteThrough U.state U.lower A a
  have witness : ∀ c : C, ∃ p ∈ M.bottomPortsAt a,
      M.SameMaximalOvSegment
        (M.proposition1218StageTwoRemoteChoice U.state U.lower A c.val).edge
        (M.portEdge p) := by
    intro c
    exact p1218_remoteChoice_bottomPort hpath hno region c.val ha
      (Finset.mem_filter.mp c.property).2
  let f : C → M.bottomPortsAt a := fun c =>
    ⟨Classical.choose (witness c), (Classical.choose_spec (witness c)).1⟩
  have injective : Function.Injective f := by
    intro c d equal
    apply Subtype.ext
    apply p1218_remoteSegment_injective hpath U.state U.lower A
    change M.maximalOvSegmentOf
        (M.proposition1218StageTwoRemoteChoice U.state U.lower A c.val).edge =
      M.maximalOvSegmentOf
        (M.proposition1218StageTwoRemoteChoice U.state U.lower A d.val).edge
    apply (p1218_boundary_segmentOf_eq _ _).mpr
    have portEqual : (f c).val = (f d).val := congrArg Subtype.val equal
    have leftSame : M.SameMaximalOvSegment
        (M.proposition1218StageTwoRemoteChoice U.state U.lower A c.val).edge
        (M.portEdge (f c).val) := (Classical.choose_spec (witness c)).2
    have rightSame : M.SameMaximalOvSegment
        (M.proposition1218StageTwoRemoteChoice U.state U.lower A d.val).edge
        (M.portEdge (f d).val) := (Classical.choose_spec (witness d)).2
    rw [portEqual] at leftSame
    exact leftSame.trans (M.sameMaximalOvSegment_symm rightSame)
  have bound : C.card ≤ (M.bottomPortsAt a).card :=
    Finset.card_le_card_of_injective injective
  simpa only [C, M.card_bottomPortsAt hbottom a] using bound

/-- The same chronological contacts have capacity twice the number of
cut atoms in the original region. Their first-touch-in-A property is
proved internally from source actions, with no matching or census input. -/
theorem p1218_cycleRemoteCharge_contactWeight_le
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (data : M.proposition1218StageTwoCycleRemoteCharge U S steps T)
    (ready : ∀ a ∈ U.lower ∩ S, M.degreeIn S a ≠ 2)
    (sa : Finset M.Atom × Finset M.Atom) :
    M.proposition1218StageTwoContactWeight (fun c => (data.contacts c).cut) sa ≤
      2 * (sa.2 ∩ data.region).card := by
  classical
  let W := U.restrictTo S data.subset
  have currentForest : M.IsForestIn hbond W.lower :=
    M.opt1_isForestIn_of_subset hbond Finset.inter_subset_left forest
  have currentNoReverse := p1218_noReverse_restrictTo data.subset hno
  have regionLower : data.region ⊆ W.lower := data.selection.region.subsetLarge.trans
    (p1218_componentHull_subset W.state W.lower _)
  have connected : ∀ x y : M.AtomIn data.region,
      M.proposition1218SameOvComponentWithin W.state data.region x y :=
    fun x y => p1218_postCutSameComponent_ovConnected hpath
      (data.selection.region.connected x y)
  have currentReady : ∀ a ∈ W.lower, M.degreeIn W.state a ≠ 2 := ready
  have contactInRegion (c : ↥(M.proposition1218StageTwoRemoteComponents
      S (U.lower ∩ S) data.region)) :
      ((data.contacts c).cut.2 ∩ data.region ∩ M.segmentAtoms
        (M.proposition1218StageTwoRemoteChoice S (U.lower ∩ S) data.region c).edge).Nonempty := by
    let attachment := M.proposition1218StageTwoRemoteChoice S (U.lower ∩ S) data.region c
    let contact := data.contacts c
    exact p1218_region_firstTouch_meets_region hpath hreg hnoTwo hbond
      currentForest currentNoReverse regionLower connected currentReady
      attachment.intact ⟨attachment.regionAtom, attachment.region_mem,
        attachment.region_mem_segment⟩ data.preSingle data.prefixStart data.actions
      contact.pieces contact.earlier contact.state contact.intact contact.touch
  let C : Finset ↥(M.proposition1218StageTwoRemoteComponents S (U.lower ∩ S) data.region) :=
    Finset.univ.filter fun c => (data.contacts c).cut = sa
  let incident := M.proposition1218StageTwoRemoteThrough S (U.lower ∩ S) data.region
  have contained : C ⊆ (sa.2 ∩ data.region).biUnion incident := by
    intro c member
    have equal := (Finset.mem_filter.mp member).2
    obtain ⟨a, hit⟩ := contactInRegion c
    obtain ⟨cutRegion, onSegment⟩ := Finset.mem_inter.mp hit
    rw [equal] at cutRegion
    exact Finset.mem_biUnion.mpr ⟨a, cutRegion,
      Finset.mem_filter.mpr ⟨Finset.mem_univ c, onSegment⟩⟩
  have bound (a : M.Atom) (member : a ∈ sa.2 ∩ data.region) :
      (incident a).card ≤ 2 :=
    p1218_remoteThrough_card_le_two hpath hbottom currentNoReverse data.selection.region
      (Finset.mem_inter.mp member).2
  change C.card ≤ 2 * (sa.2 ∩ data.region).card
  calc
    C.card ≤ ((sa.2 ∩ data.region).biUnion incident).card := Finset.card_le_card contained
    _ ≤ ∑ a ∈ sa.2 ∩ data.region, (incident a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ sa.2 ∩ data.region, 2 := Finset.sum_le_sum bound
    _ = 2 * (sa.2 ∩ data.region).card := by simp [Nat.mul_comm]

end Boltzmann.Molecule.RawIncidence

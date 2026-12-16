module

public import Boltzmann.Molecule.Cutting.Prop1218StageFiveOvComponents
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoSeedSets

/-!
# Two degree-three atoms in each Stage 5 component meeting X1

The component is formed using actual surviving bonds. If its only
degree-three atom is a C-atom, every original boundary bond must meet that
atom: an endpoint of degree four would keep the bond intact. Distinct
boundary bonds create distinct new fixed ports there, so at most one can
exist. Stage 4 excludes an empty boundary. The resulting new fixed port
also makes the entire component full in the original state, contradicting
Stage 4's exclusion of full subsets with a singleton boundary.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- A terminal upper state has only degrees three and four, including at
O-atoms. No C-bottom condition is imposed on the upper state. -/
theorem p1218_stageFive_terminal_degrees
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) {T : Finset M.Atom}
    (noTop : M.NoCTopFixedEndIn T T)
    (noTwo : ∀ a ∈ T, M.degreeIn T a ≠ 2) {a : M.Atom} (alive : a ∈ T) :
    M.degreeIn T a = 3 ∨ M.degreeIn T a = 4 := by
  classical
  have total := M.degreeIn_add_card_fixedPortsIn top bottom T a
  have lower : 2 ≤ M.degreeIn T a := by
    cases kind : M.atomKind a with
    | C =>
        have fixedBottom : M.fixedPortsIn T a ⊆ M.bottomPortsAt a := by
          intro p member
          obtain ⟨owner, fixed⟩ := (M.mem_fixedPortsIn T a p).mp member
          refine (M.mem_bottomPortsAt a p).mpr ⟨owner, ?_⟩
          cases side : M.portSide p with
          | bottom => rfl
          | top => exact False.elim (noTop p (owner ▸ alive) (owner ▸ kind) side fixed)
        have bound := Finset.card_le_card fixedBottom
        rw [M.card_bottomPortsAt bottom a] at bound
        omega
    | O =>
        apply M.opt1_two_le_degreeIn path acyclic regular top bottom alive
          (Finset.mem_singleton_self a)
        intro p member isC _
        have owner := Finset.mem_singleton.mp member
        rw [owner, kind] at isC
        contradiction
  have terminal := noTwo a alive
  omega

/-- Stage 4's two actual boundary exclusions force at least two current
degree-three atoms in any terminal component containing a degree-three
C-atom. The component and degree are both read in the same remaining state. -/
theorem p1218_stageFive_component_two_marks
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (hbond : M.BondOrientationWellFormed)
    {upper T : Finset M.Atom} (inside : T ⊆ upper)
    (noTop : M.NoCTopFixedEndIn T T)
    (noTwo : ∀ a ∈ T, M.degreeIn T a ≠ 2)
    (noSingleton : ∀ B ⊆ upper, M.r106IsFullIn Finset.univ B → ∀ e : M.BondEdge,
      M.udIntactBondsBetween hbond Finset.univ B (Finset.univ \ B) ≠ {e})
    (noIsolated : ∀ B ⊆ upper, B.Nonempty →
      M.udIntactBondsBetween hbond Finset.univ B (Finset.univ \ B) ≠ ∅)
    {a : M.Atom} (alive : a ∈ T) (kind : M.atomKind a = .C)
    (degree : M.degreeIn T a = 3) :
    2 ≤ (M.proposition1218StageTwoLowerComponent T T a ∩
      M.proposition1218StageTwoDegreeThree T T).card := by
  classical
  let C := M.proposition1218StageTwoLowerComponent T T a
  let marks := C ∩ M.proposition1218StageTwoDegreeThree T T
  let boundary := M.udIntactBondsBetween hbond Finset.univ C (Finset.univ \ C)
  have subset : C ⊆ T := p1218_lowerComponent_subset T T a
  have self : a ∈ C := p1218_lowerComponent_self alive
  have marked : a ∈ marks := Finset.mem_inter.mpr
    ⟨self, (p1218_mem_stageTwoDegreeThree T T a).mpr ⟨alive, degree⟩⟩
  by_contra tooFew
  have bound : marks.card ≤ 1 := by change ¬ 2 ≤ marks.card at tooFew; omega
  have unique {b : M.Atom} (member : b ∈ C) (three : M.degreeIn T b = 3) : b = a :=
    Finset.card_le_one.mp bound b
      (Finset.mem_inter.mpr ⟨member,
        (p1218_mem_stageTwoDegreeThree T T b).mpr ⟨subset member, three⟩⟩) a marked
  have closed {x y : M.Atom} (member : x ∈ C)
      (adjacent : M.PostCutBondAdjacent T x y) : y ∈ C := by
    obtain ⟨_, inT, same⟩ := (p1218_mem_lowerComponent T T a x).mp member
    have yAlive := (M.mem_of_postCutBondAdjacent adjacent).2
    exact (p1218_mem_lowerComponent T T a y).mpr ⟨alive, yAlive,
      M.postCutSameComponentWithin_trans
        (M.postCutSameComponentWithin_rel ⟨y, yAlive⟩ ⟨x, inT⟩
          (M.postCutBondAdjacent_symm adjacent)) same⟩
  have witness (e : M.BondEdge) (member : e ∈ boundary) :
      ∃ p ∈ M.newlyFixedPortsAt Finset.univ T a, M.portEdge p = e.val := by
    obtain ⟨cross, _⟩ := (M.ud_mem_udIntactBondsBetween hbond Finset.univ C
      (Finset.univ \ C) e).mp member
    have broken : ¬ M.SegmentIntact T e.val := by
      intro intact
      have adjacent : M.PostCutBondAdjacent T (hbond.parentAtom e) (hbond.childAtom e) :=
        ⟨e.val, intact, Or.inl (hbond.parentVia_endpoints e)⟩
      rcases cross with forward | backward
      · exact (Finset.mem_sdiff.mp forward.2).2 (closed forward.1 adjacent)
      · exact (Finset.mem_sdiff.mp backward.1).2
          (closed backward.2 (M.postCutBondAdjacent_symm adjacent))
    have atBoundary (p : M.Port) (owner : M.portAtom p ∈ C)
        (edge : M.portEdge p = e.val) :
        p ∈ M.newlyFixedPortsAt Finset.univ T a := by
      have isThree : M.degreeIn T (M.portAtom p) = 3 := by
        rcases p1218_stageFive_terminal_degrees path acyclic regular top bottom
          noTop noTwo (subset owner) with three | four
        · exact three
        · exact False.elim (broken (edge ▸
            M.segmentIntact_of_degreeIn_eq_four path top bottom four rfl))
      have ownerEq := unique owner isThree
      refine (M.mem_newlyFixedPortsAt Finset.univ T a p).mpr ⟨ownerEq, ?_, ?_⟩
      · rw [M.portForm_univ, edge, e.property]
        exact fun equal => EdgeForm.noConfusion equal
      · exact M.portForm_of_broken_cAtom (fun intact => broken (edge ▸ intact)) (ownerEq ▸ kind)
    rcases cross with forward | backward
    · exact ⟨hbond.portOnSide e .bottom,
        atBoundary _ forward.1 (hbond.portEdge_portOnSide e .bottom),
        hbond.portEdge_portOnSide e .bottom⟩
    · exact ⟨hbond.portOnSide e .top,
        atBoundary _ backward.2 (hbond.portEdge_portOnSide e .top),
        hbond.portEdge_portOnSide e .top⟩
  have newLaw := M.degreeIn_add_card_newlyFixedPortsAt path regular
    (Finset.subset_univ T) alive
  have sourceTotal := M.degreeIn_add_card_fixedPortsIn top bottom Finset.univ a
  have portBound : (M.newlyFixedPortsAt Finset.univ T a).card ≤ 1 := by omega
  have boundaryBound : boundary.card ≤ 1 := by
    have imageSubset : boundary.image Subtype.val ⊆
        (M.newlyFixedPortsAt Finset.univ T a).image M.portEdge := by
      intro e member
      obtain ⟨b, inBoundary, rfl⟩ := Finset.mem_image.mp member
      obtain ⟨p, newly, edge⟩ := witness b inBoundary
      exact Finset.mem_image.mpr ⟨p, newly, edge⟩
    calc
      boundary.card = (boundary.image Subtype.val).card :=
        (Finset.card_image_of_injective boundary Subtype.val_injective).symm
      _ ≤ ((M.newlyFixedPortsAt Finset.univ T a).image M.portEdge).card :=
        Finset.card_le_card imageSubset
      _ ≤ (M.newlyFixedPortsAt Finset.univ T a).card := Finset.card_image_le
      _ ≤ 1 := portBound
  have nonempty : boundary.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (noIsolated C (subset.trans inside) ⟨a, self⟩)
  obtain ⟨e, inBoundary⟩ := nonempty
  obtain ⟨p, newly, _⟩ := witness e inBoundary
  have positive := Finset.card_pos.mpr ⟨p, newly⟩
  have full : M.r106IsFullIn Finset.univ C := by
    intro b member
    rcases p1218_stageFive_terminal_degrees path acyclic regular top bottom
      noTop noTwo (subset member) with three | four
    · have equal := unique member three
      subst b
      omega
    · have law := M.degreeIn_add_card_newlyFixedPortsAt path regular
        (Finset.subset_univ T) (subset member)
      have total := M.degreeIn_add_card_fixedPortsIn top bottom Finset.univ b
      omega
  have boundaryOne : boundary.card = 1 := by
    have pos := Finset.card_pos.mpr ⟨e, inBoundary⟩
    omega
  obtain ⟨b, singleton⟩ := Finset.card_eq_one.mp boundaryOne
  exact noSingleton C (subset.trans inside) full b singleton

/-- Run the same source-generated upper cleanup once. Every original X1
atom survives in a current component with at least two degree-three atoms,
as expressed by the established Z0 carrier. All earlier trace, classification
and ov-component results remain attached to that very same Run. -/
theorem p1218_stageFive_upper_cleanup_two_marks
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (hbond : M.BondOrientationWellFormed)
    (U : M.proposition1217UD)
    (originalNoTwo : ∀ a ∈ U.upper, M.degreeIn U.state a ≠ 2)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noTop : M.NoCTopFixedEndIn U.state U.upper)
    (noSingleton : ∀ B ⊆ U.upper, M.r106IsFullIn Finset.univ B → ∀ e : M.BondEdge,
      M.udIntactBondsBetween hbond Finset.univ B (Finset.univ \ B) ≠ {e})
    (noIsolated : ∀ B ⊆ U.upper, B.Nonempty →
      M.udIntactBondsBetween hbond Finset.univ B (Finset.univ \ B) ≠ ∅) :
    ∃ (cuts : List M.Atom) (R : M.proposition1217Run),
      M.Section15MaintrDegreeTwoRun U.upper U.upper cuts R.remaining ∧
      cuts.Nodup ∧ R.start = U.state \ U.lower ∧ R.remaining = U.upper \ cuts.toFinset ∧
      R.steps = M.proposition1218DegreeTwoSteps U.upper cuts ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2) ∧ R.fourCount = 0 ∧
      M.NoCTopFixedEndIn R.remaining R.remaining ∧
      (∀ a ∈ R.remaining, M.degreeIn R.remaining a ≠ 2) ∧
      M.proposition1218MainudX0 U = cuts.toFinset.filter (fun a => M.atomKind a = .C) ∧
      M.proposition1218MainudX1 U = R.remaining.filter
        (fun a => M.atomKind a = .C ∧ M.degreeIn R.remaining a = 3) ∧
      M.proposition1218OvComponentNumber U.state (M.proposition1218MainudX1 U) ≤
        M.proposition1218OvComponentNumber R.remaining
          (R.remaining.filter (fun a => M.degreeIn R.remaining a = 3)) ∧
      M.proposition1218MainudX1 U ⊆ M.proposition1218StageTwoZ0 R.remaining R.remaining := by
  classical
  obtain ⟨cuts, R, trace, nodup, start, remaining, steps, shapes, four, noTopFinal,
    terminal, x0, x1, components⟩ := p1218_stageFive_upper_cleanup_components
      path acyclic regular top bottom U originalNoTwo noReverse noTop
  refine ⟨cuts, R, trace, nodup, start, remaining, steps, shapes, four, noTopFinal,
    terminal, x0, x1, components, ?_⟩
  intro a member
  rw [x1] at member
  obtain ⟨alive, kind, degree⟩ := Finset.mem_filter.mp member
  exact (p1218_mem_stageTwoZ0 R.remaining R.remaining a).mpr
    ⟨(p1218_mem_stageTwoDegreeThree R.remaining R.remaining a).mpr ⟨alive, degree⟩,
      p1218_stageFive_component_two_marks path acyclic regular top bottom hbond
        trace.remaining_subset noTopFinal terminal noSingleton noIsolated alive kind degree⟩

end Boltzmann.Molecule.RawIncidence

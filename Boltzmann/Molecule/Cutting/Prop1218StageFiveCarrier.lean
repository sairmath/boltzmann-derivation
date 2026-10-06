module

public import Boltzmann.Molecule.Cutting.Prop1218StageFiveTwoMarks
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoComponentIsolation

/-!
# The actual Stage 5 union of components meeting X1

Keeping a union of whole components of the current state preserves every
intact segment through that union, hence its port forms, degrees and actual
ordinary components. This applies to the source-selected union meeting X1.
Its two-mark condition and original X1 ov-component lower bound therefore
hold when the selected union itself is used as the remaining state.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- The paper's selected upper carrier: whole current ordinary components
meeting the original X1, including every unmarked atom in those components. -/
noncomputable def proposition1218StageFiveCarrier (M : RawIncidence)
    (U : M.proposition1217UD) (T : Finset M.Atom) : Finset M.Atom :=
  M.proposition1218StageTwoComponentHull T T (M.proposition1218MainudX1 U)

/-- Keeping a union of whole current components preserves each maximal
segment through a selected atom. The state and component carrier coincide
here; no claim is made for a layer inside a larger state. -/
theorem p1218_whole_componentHull_segmentIntact
    (path : M.LinePathWellFormed) (S A : Finset M.Atom)
    {a : M.Atom} {e : M.Edge}
    (member : a ∈ M.proposition1218StageTwoComponentHull S S A)
    (onSegment : a ∈ M.segmentAtoms e) :
    M.SegmentIntact (M.proposition1218StageTwoComponentHull S S A) e ↔
      M.SegmentIntact S e := by
  classical
  let U : M.proposition1217UD :=
    ⟨S, ∅, S, Finset.empty_union _, Finset.disjoint_empty_left _⟩
  have noReverse : ∀ x ∈ U.lower, ∀ y ∈ U.upper, ¬ M.Parent x y := by
    intro _ _ y empty
    exact False.elim (Finset.notMem_empty y empty)
  constructor
  · exact fun intact => intact.mono (p1218_componentHull_subset S S A)
  · intro intact b inSegment
    obtain ⟨c, seed, inComponent⟩ := Finset.mem_biUnion.mp member
    have same := p1218_component_same_intact_segment path (U := U) noReverse
      intact inComponent onSegment (intact inSegment) inSegment
    exact Finset.mem_biUnion.mpr ⟨c, seed, same⟩

/-- All literal port forms agree on a union of whole current components. -/
theorem p1218_whole_componentHull_portForm
    (path : M.LinePathWellFormed) (S A : Finset M.Atom) {p : M.Port}
    (member : M.portAtom p ∈ M.proposition1218StageTwoComponentHull S S A) :
    M.portForm (M.proposition1218StageTwoComponentHull S S A) p = M.portForm S p := by
  classical
  unfold portForm
  rw [p1218_whole_componentHull_segmentIntact path S A member (M.portAtom_mem_segmentAtoms p)]

/-- Degrees agree in the selected whole-component state and its source. -/
theorem p1218_whole_componentHull_degree
    (path : M.LinePathWellFormed) (S A : Finset M.Atom) {a : M.Atom}
    (member : a ∈ M.proposition1218StageTwoComponentHull S S A) :
    M.degreeIn (M.proposition1218StageTwoComponentHull S S A) a = M.degreeIn S a := by
  classical
  have ports : M.nonFixedPortsIn (M.proposition1218StageTwoComponentHull S S A) a =
      M.nonFixedPortsIn S a := by
    ext p
    rw [M.mem_nonFixedPortsIn, M.mem_nonFixedPortsIn]
    by_cases owner : M.portAtom p = a
    · rw [p1218_whole_componentHull_portForm path S A (owner.symm ▸ member)]
    · simp only [owner, false_and]
  exact congrArg Finset.card ports

/-- An actual selected component remains exactly the same set after the
other components are discarded. Both its state and its path carrier shrink. -/
theorem p1218_whole_componentHull_component
    (path : M.LinePathWellFormed) (S A : Finset M.Atom) {a : M.Atom}
    (member : a ∈ M.proposition1218StageTwoComponentHull S S A) :
    let H := M.proposition1218StageTwoComponentHull S S A
    M.proposition1218StageTwoLowerComponent H H a =
      M.proposition1218StageTwoLowerComponent S S a := by
  classical
  let H := M.proposition1218StageTwoComponentHull S S A
  let C := M.proposition1218StageTwoLowerComponent S S a
  have inside : H ⊆ S := p1218_componentHull_subset S S A
  have keep : C ⊆ H := p1218_lowerComponent_subset_componentHull member
  apply Finset.Subset.antisymm
  · exact p1218_lowerComponent_mono inside inside a
  · intro b inComponent
    have connected := p1218_lowerComponent_preconnected (inside member)
      ⟨b, inComponent⟩ ⟨a, p1218_lowerComponent_self (inside member)⟩
    refine (p1218_mem_lowerComponent H H a b).mpr ⟨member, keep inComponent, ?_⟩
    apply p1218_postCutSameComponentWithin_map keep _ connected
    intro x inC y _ adjacent
    obtain ⟨e, intact, direction⟩ := adjacent
    have onSegment : x ∈ M.segmentAtoms e := by
      rcases direction with forward | backward
      · exact (M.r106_mem_segmentAtoms_of_parentVia forward).1
      · exact (M.r106_mem_segmentAtoms_of_parentVia backward).2
    exact ⟨e, (p1218_whole_componentHull_segmentIntact path S A
      (keep inC) onSegment).mpr intact, direction⟩

/-- The same actual upper cleanup supplies the paper's selected carrier.
In that carrier's own state every component has two degree-three atoms,
its degree-three C-atoms are exactly the original X1, and its marked
ov-component count is at least the original X1 count. -/
theorem p1218_stageFive_upper_cleanup_carrier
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
      M.proposition1218MainudX1 U ⊆ M.proposition1218StageTwoZ0 R.remaining R.remaining ∧
      let H := M.proposition1218StageFiveCarrier U R.remaining
      M.proposition1218MainudX1 U ⊆ H ∧ H ⊆ R.remaining ∧
      (∀ p : M.Port, M.portAtom p ∈ H → M.portForm H p = M.portForm R.remaining p) ∧
      (∀ a ∈ H, M.degreeIn H a = M.degreeIn R.remaining a) ∧
      M.NoCTopFixedEndIn H H ∧ (∀ a ∈ H, M.degreeIn H a ≠ 2) ∧
      (∀ a ∈ H, M.proposition1218StageTwoLowerComponent H H a =
        M.proposition1218StageTwoLowerComponent R.remaining R.remaining a) ∧
      (∀ a ∈ H, 2 ≤ (M.proposition1218StageTwoLowerComponent H H a ∩
        M.proposition1218StageTwoDegreeThree H H).card) ∧
      M.proposition1218StageTwoDegreeThree H H = M.proposition1218MainudX1 U ∪
        H.filter (fun a => M.atomKind a = .O ∧ M.degreeIn H a = 3) ∧
      M.proposition1218OvComponentNumber U.state (M.proposition1218MainudX1 U) ≤
        M.proposition1218OvComponentNumber H (M.proposition1218StageTwoDegreeThree H H) := by
  classical
  obtain ⟨cuts, R, trace, nodup, start, remaining, steps, shapes, four, noTopFinal,
    terminal, x0, x1, components, seeds⟩ := p1218_stageFive_upper_cleanup_two_marks
      path acyclic regular top bottom hbond U originalNoTwo noReverse noTop noSingleton noIsolated
  let H := M.proposition1218StageFiveCarrier U R.remaining
  have seedInside : M.proposition1218MainudX1 U ⊆ R.remaining := by
    rw [x1]
    exact Finset.filter_subset _ _
  have selected : M.proposition1218MainudX1 U ⊆ H := p1218_subset_componentHull seedInside
  have inside : H ⊆ R.remaining := p1218_componentHull_subset _ _ _
  have ports (p : M.Port) (member : M.portAtom p ∈ H) :
      M.portForm H p = M.portForm R.remaining p :=
    p1218_whole_componentHull_portForm path _ _ member
  have degrees (a : M.Atom) (member : a ∈ H) : M.degreeIn H a = M.degreeIn R.remaining a :=
    p1218_whole_componentHull_degree path _ _ member
  have componentEq (a : M.Atom) (member : a ∈ H) :
      M.proposition1218StageTwoLowerComponent H H a =
        M.proposition1218StageTwoLowerComponent R.remaining R.remaining a :=
    p1218_whole_componentHull_component path _ _ member
  have twoMarks (a : M.Atom) (member : a ∈ H) :
      2 ≤ (M.proposition1218StageTwoLowerComponent H H a ∩
        M.proposition1218StageTwoDegreeThree H H).card := by
    have markedEq : M.proposition1218StageTwoLowerComponent H H a ∩
        M.proposition1218StageTwoDegreeThree H H =
        M.proposition1218StageTwoLowerComponent R.remaining R.remaining a ∩
          M.proposition1218StageTwoDegreeThree R.remaining R.remaining := by
      rw [componentEq a member]
      ext b
      by_cases inComponent : b ∈ M.proposition1218StageTwoLowerComponent R.remaining R.remaining a
      · have inH : b ∈ H := p1218_lowerComponent_subset_componentHull member inComponent
        simp only [Finset.mem_inter, p1218_mem_stageTwoDegreeThree, inComponent, inH,
          inside inH, degrees b inH, true_and]
      · simp only [Finset.mem_inter, inComponent, false_and]
    rw [markedEq]
    obtain ⟨b, seed, inComponent⟩ := Finset.mem_biUnion.mp member
    rw [p1218_lowerComponent_eq_of_mem inComponent]
    exact (Finset.mem_filter.mp (seeds seed)).2
  let O := H.filter fun a => M.atomKind a = .O ∧ M.degreeIn H a = 3
  have marked : M.proposition1218StageTwoDegreeThree H H = M.proposition1218MainudX1 U ∪ O := by
    ext a
    constructor
    · intro member
      obtain ⟨inH, degree⟩ := (p1218_mem_stageTwoDegreeThree H H a).mp member
      cases kind : M.atomKind a with
      | C =>
          apply Finset.mem_union_left
          rw [x1]
          exact Finset.mem_filter.mpr ⟨inside inH, kind, (degrees a inH).symm.trans degree⟩
      | O => exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨inH, kind, degree⟩)
    · intro member
      rcases Finset.mem_union.mp member with seed | member
      · have inH := selected seed
        have classified : a ∈ R.remaining.filter
            (fun a => M.atomKind a = .C ∧ M.degreeIn R.remaining a = 3) := x1 ▸ seed
        exact (p1218_mem_stageTwoDegreeThree H H a).mpr
          ⟨inH, (degrees a inH).trans (Finset.mem_filter.mp classified).2.2⟩
      · obtain ⟨inH, _, degree⟩ := Finset.mem_filter.mp member
        exact (p1218_mem_stageTwoDegreeThree H H a).mpr ⟨inH, degree⟩
  have stateBound := p1218_ovComponentNumber_state_antitone
    (inside.trans (trace.remaining_subset.trans (proposition1217_upper_subset_state U)))
    (M.proposition1218MainudX1 U)
  have added := p1218_stageFive_ovComponentNumber_union_O path regular top bottom H
    (M.proposition1218MainudX1 U) O (fun _ member => Finset.mem_filter.mp member)
  rw [← marked] at added
  refine ⟨cuts, R, trace, nodup, start, remaining, steps, shapes, four, noTopFinal,
    terminal, x0, x1, components, seeds, selected, inside, ports, degrees, ?_, ?_,
    componentEq, twoMarks, marked, stateBound.trans added⟩
  · intro p member kind side fixed
    exact noTopFinal p (inside member) kind side ((ports p member).symm ▸ fixed)
  · intro a member degree
    exact terminal a (inside member) ((degrees a member).symm.trans degree)

end Boltzmann.Molecule.RawIncidence

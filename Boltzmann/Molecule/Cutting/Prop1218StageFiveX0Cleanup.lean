module

public import Boltzmann.Molecule.Cutting.Prop1218MainudSets
public import Boltzmann.Molecule.Cutting.Prop1218StageThreeUpperCleanupTerminal
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoUpper

/-!
# Stage 5 removes the original X0 through actual upper cleanup

After lower is cut as free, run the existing finite degree-two cleanup on
the exact original upper state. Its original Run contains only `{2}` pieces
and has zero Four cost. Every original X0 atom is among these actual cuts:
one removed child lowers an original degree-three atom to at most two,
while two distinct downward lines create two fixed ends. Absence of C-top
fixed ends prevents degree below two, so neither can survive termination.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

private theorem c_degree_lower_of_noTop
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {T : Finset M.Atom} (noTop : M.NoCTopFixedEndIn T T)
    {a : M.Atom} (alive : a ∈ T) (kind : M.atomKind a = .C) :
    2 ≤ M.degreeIn T a := by
  classical
  have fixedBottom : M.fixedPortsIn T a ⊆ M.bottomPortsAt a := by
    intro p member
    obtain ⟨owner, fixed⟩ := (M.mem_fixedPortsIn T a p).mp member
    refine (M.mem_bottomPortsAt a p).mpr ⟨owner, ?_⟩
    cases side : M.portSide p with
    | bottom => rfl
    | top => exact False.elim (noTop p (owner ▸ alive) (owner ▸ kind) side fixed)
  have bound := Finset.card_le_card fixedBottom
  rw [M.card_bottomPortsAt bottom a] at bound
  have total := M.degreeIn_add_card_fixedPortsIn top bottom T a
  omega

/-- Any upper remainder with no C-top fixed ends and no degree-two atoms
excludes the original X0 once lower has been removed. All generation rules
are discharged by actual fixed-port degree laws. -/
theorem p1218_stageFive_x0_removed
    (path : M.LinePathWellFormed) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (U : M.proposition1217UD) {T : Finset M.Atom} (inside : T ⊆ U.upper)
    (noTop : M.NoCTopFixedEndIn T T)
    (noTwo : ∀ a ∈ T, M.degreeIn T a ≠ 2) :
    M.proposition1218MainudX0 U ⊆ U.upper \ T := by
  classical
  let X := U.upper \ T
  have source : T ⊆ U.state := inside.trans (proposition1217_upper_subset_state U)
  have targetGone : ∀ b ∈ X ∪ U.lower, b ∉ T := by
    intro b member
    rcases Finset.mem_union.mp member with cut | lower
    · exact (Finset.mem_sdiff.mp cut).2
    · exact fun alive => Finset.disjoint_left.mp U.disjoint_parts (inside alive) lower
  have oneRule {a : M.Atom} (alive : a ∈ T) (kind : M.atomKind a = .C)
      (degree : M.degreeIn U.state a = 3)
      (child : ∃ b ∈ X ∪ U.lower, M.OvParentIn U.state a b) : False := by
    obtain ⟨b, member, p, owner, _, intact, distinct, sees⟩ := child
    obtain ⟨q, _, newly, _, _⟩ := M.exists_mem_newlyFixedPortsAt_of_live path regular owner
      intact (M.mem_segmentAtoms_of_seesAtom sees) distinct (targetGone b member)
    have positive := Finset.card_pos.mpr ⟨q, newly⟩
    have law := M.degreeIn_add_card_newlyFixedPortsAt path regular source alive
    have lower := c_degree_lower_of_noTop top bottom noTop alive kind
    exact noTwo a alive (by omega)
  have twoRule {a : M.Atom} (alive : a ∈ T) (kind : M.atomKind a = .C)
      (children : M.proposition1218MainudTwoChildren U.state (X ∪ U.lower) a) : False := by
    obtain ⟨p, hp, q, hq, lines, ⟨_, b, hb, pb⟩, _, c, hc, qc⟩ := children
    have fixed {r : M.Port} (owner : M.portAtom r = a) {z : M.Atom}
        (gone : z ∉ T) (sees : M.SeesAtom r z) : r ∈ M.fixedPortsIn T a := by
      refine (M.mem_fixedPortsIn T a r).mpr ⟨owner, ?_⟩
      exact M.portForm_of_broken_cAtom
        (fun intact => gone (intact (M.mem_segmentAtoms_of_seesAtom sees))) (owner ▸ kind)
    have pFixed := fixed ((M.mem_bottomPortsAt a p).mp hp).1 (targetGone b hb) pb
    have qFixed := fixed ((M.mem_bottomPortsAt a q).mp hq).1 (targetGone c hc) qc
    have distinct : p ≠ q := fun equal => lines (congrArg (fun r => M.lineOfEdge (M.portEdge r)) equal)
    have pair : ({p, q} : Finset M.Port) ⊆ M.fixedPortsIn T a := by
      intro r member
      rcases Finset.mem_insert.mp member with rfl | member
      · exact pFixed
      · exact Finset.mem_singleton.mp member ▸ qFixed
    have bound := Finset.card_le_card pair
    rw [Finset.card_pair distinct] at bound
    have total := M.degreeIn_add_card_fixedPortsIn top bottom T a
    have lower := c_degree_lower_of_noTop top bottom noTop alive kind
    exact noTwo a alive (by omega)
  apply p1218_mainud_x0_least U X
  · intro a member
    obtain ⟨upper, kind, degree, b, lower, child⟩ := Finset.mem_filter.mp member
    refine Finset.mem_sdiff.mpr ⟨upper, fun alive => ?_⟩
    exact oneRule alive kind degree ⟨b, Finset.mem_union_right X lower, child⟩
  · intro a member
    rcases Finset.mem_union.mp member with old | added
    · exact old
    · obtain ⟨upper, kind, rule⟩ := Finset.mem_filter.mp added
      refine Finset.mem_sdiff.mpr ⟨upper, fun alive => ?_⟩
      rcases rule with ⟨degree, child⟩ | children
      · exact oneRule alive kind degree child
      · exact twoRule alive kind children

/-- Each surviving original X1 atom has degree three after upper cleanup.
This uses the proved elimination of X0, so a child in X0 or lower creates a
new fixed end. It does not assume that every X1 atom survives. -/
theorem p1218_stageFive_retained_x1_three
    (path : M.LinePathWellFormed) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (U : M.proposition1217UD) {T : Finset M.Atom} (inside : T ⊆ U.upper)
    (noTop : M.NoCTopFixedEndIn T T)
    (noTwo : ∀ a ∈ T, M.degreeIn T a ≠ 2)
    {a : M.Atom} (selected : a ∈ M.proposition1218MainudX1 U) (alive : a ∈ T) :
    M.degreeIn T a = 3 := by
  classical
  obtain ⟨_, kind, _, rule⟩ := Finset.mem_filter.mp selected
  have lower := c_degree_lower_of_noTop top bottom noTop alive kind
  have notTwo := noTwo a alive
  have source : T ⊆ U.state := inside.trans (proposition1217_upper_subset_state U)
  have law := M.degreeIn_add_card_newlyFixedPortsAt path regular source alive
  rcases rule with degree | ⟨b, target, p, owner, _, intact, distinct, sees⟩
  · omega
  · have gone : b ∉ T := by
      rcases Finset.mem_union.mp target with x0 | lower
      · exact (Finset.mem_sdiff.mp
          (p1218_stageFive_x0_removed path regular top bottom U inside noTop noTwo x0)).2
      · exact fun member => Finset.disjoint_left.mp U.disjoint_parts (inside member) lower
    obtain ⟨q, _, newly, _, _⟩ := M.exists_mem_newlyFixedPortsAt_of_live path regular owner
      intact (M.mem_segmentAtoms_of_seesAtom sees) distinct gone
    have positive := Finset.card_pos.mpr ⟨q, newly⟩
    have total := M.degreeIn_add_card_fixedPortsIn top bottom U.state a
    omega

/-- Stage 5's actual upper cleanup, starting from the exact state after
lower is cut as free, removes every original X0 atom. Its trace and Run
come from a single cleanup execution, not an assumed terminal certificate. -/
theorem p1218_stageFive_upper_cleanup_x0
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (U : M.proposition1217UD)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noTop : M.NoCTopFixedEndIn U.state U.upper) :
    ∃ (cuts : List M.Atom) (R : M.proposition1217Run),
      M.Section15MaintrDegreeTwoRun U.upper U.upper cuts (U.upper \ cuts.toFinset) ∧
      cuts.Nodup ∧ R.start = U.state \ U.lower ∧ R.remaining = U.upper \ cuts.toFinset ∧
      R.steps = M.proposition1218DegreeTwoSteps U.upper cuts ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2) ∧ R.fourCount = 0 ∧
      M.NoCTopFixedEndIn R.remaining R.remaining ∧
      (∀ a ∈ R.remaining, M.degreeIn R.remaining a ≠ 2) ∧
      M.proposition1218MainudX0 U ⊆ cuts.toFinset ∧
      (∀ a ∈ M.proposition1218MainudX1 U, a ∈ R.remaining → M.degreeIn R.remaining a = 3) := by
  classical
  let V : M.proposition1217UD := ⟨U.upper, U.upper, ∅, Finset.union_empty _, Finset.disjoint_empty_right _⟩
  have noTopV : M.NoCTopFixedEndIn V.state V.upper := p1218_noTop_upper path noReverse noTop
  have reverseV : ∀ a ∈ V.lower, ∀ b ∈ V.upper, ¬ M.Parent a b := by
    intro a member
    exact False.elim (Finset.notMem_empty a member)
  obtain ⟨cuts, R, trace, nodup, _, upper, finalNoTop, _, terminal, start,
    remaining, steps, shapes, four, _⟩ :=
    proposition1218_upperDegreeTwo_cleanup_exists path acyclic regular top bottom V reverseV noTopV
  have state : (V.afterFreeCut cuts.toFinset).upper = U.upper \ cuts.toFinset := upper
  have finalNoTop' : M.NoCTopFixedEndIn (U.upper \ cuts.toFinset) (U.upper \ cuts.toFinset) := by
    rw [state] at finalNoTop
    exact finalNoTop
  have terminal' : ∀ a ∈ U.upper \ cuts.toFinset, M.degreeIn (U.upper \ cuts.toFinset) a ≠ 2 := by
    rw [state] at terminal
    exact terminal
  have removed := p1218_stageFive_x0_removed path regular top bottom U
    (T := U.upper \ cuts.toFinset) Finset.sdiff_subset finalNoTop' terminal'
  refine ⟨cuts, R, trace, nodup, ?_, remaining, steps, shapes, four, ?_, ?_, ?_, ?_⟩
  · rw [p1218_state_sdiff_lower]
    exact start
  · rw [remaining]
    exact finalNoTop'
  · rw [remaining]
    exact terminal'
  · intro a member
    obtain ⟨upperMember, absent⟩ := Finset.mem_sdiff.mp (removed member)
    by_contra notCut
    exact absent (Finset.mem_sdiff.mpr ⟨upperMember, notCut⟩)
  · rw [remaining]
    exact fun _ selected alive => p1218_stageFive_retained_x1_three path regular top bottom U
      Finset.sdiff_subset finalNoTop' terminal' selected alive

end Boltzmann.Molecule.RawIncidence

module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoSingleComponents
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoRegionLoop
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoLowerReplay
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoUpper

/-!
# Consuming the actual A-loop endpoint in the single-component DOWN stage

The frozen original A-loop supplies its actual endpoint, lower no-bottom
and absence of lower degree-two atoms. Thus the first cleanup in the dual
Definition 13.6(5) has an empty list. The current one-three components of
the original Stage 2 large carrier are then selected and processed by the
actual component-local DOWN producer, before any next region is selected.

All executions append literal chronological original Run lists. Their
upper atoms survive and retain no C-top fixed ends; no upper degree bound
or canonicality is claimed. Detached replay uses the existing exact
CutComponent identities, without claiming a native RawIncidence or an
endpoint identification for generalCutOutputData.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The phase rule cuts only its given lower carrier. -/
theorem p1218_phaseTrace_lowerCuts {S T L F : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218StageTwoPhaseTrace L F S steps T) (focus : F ⊆ L) :
    ∀ sa ∈ steps, sa.2 ⊆ L := by
  induction trace with
  | nil => simp
  | cons step tail ih =>
      intro sa entry
      rcases List.mem_cons.mp entry with rfl | entry
      · exact (p1218_phaseStep_subset_nonempty (by
          intro a ha
          exact Finset.mem_inter.mpr ⟨focus (Finset.mem_inter.mp ha).1,
            (Finset.mem_inter.mp ha).2⟩) step).1.trans Finset.inter_subset_left
      · exact ih sa entry

/-- The cleanup's exact replay list cuts only its given carrier. -/
theorem p1218_degreeTwoTrace_lowerCuts {S T L : Finset M.Atom}
    {cuts : List M.Atom} (trace : M.Section15MaintrDegreeTwoRun L S cuts T) :
    ∀ sa ∈ M.proposition1218DegreeTwoSteps S cuts, sa.2 ⊆ L := by
  classical
  induction trace with
  | nil => simp [proposition1218DegreeTwoSteps]
  | cons member degree tail ih =>
      intro sa entry
      change sa ∈ (_, _) :: _ at entry
      rcases List.mem_cons.mp entry with rfl | entry
      · exact Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp member).1
      · exact ih sa entry

/-- The frozen region trace itself proves confinement to original lower. -/
theorem p1218_regionTrace_lowerCuts {U : M.proposition1217UD}
    {A S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218StageTwoRegionTrace U A S steps T) :
    ∀ sa ∈ steps, sa.2 ⊆ U.lower := by
  induction trace with
  | nil => simp
  | cons subset anchor first head sweep exhausted cleanup terminal tail ih =>
      intro sa entry
      rcases List.mem_append.mp entry with entry | entry
      · rcases List.mem_append.mp entry with entry | entry
        · exact (p1218_phaseTrace_lowerCuts sweep (by
            intro a ha
            exact (Finset.mem_filter.mp ha).1) sa entry).trans Finset.inter_subset_left
        · exact (p1218_degreeTwoTrace_lowerCuts cleanup sa entry).trans
            (Finset.inter_subset_left.trans Finset.inter_subset_left)
      · exact ih sa entry

/-- Cutting only within D preserves every atom outside D exactly. -/
theorem p1218_remaining_outside (D start : Finset M.Atom)
    (steps : List (Finset M.Atom × Finset M.Atom))
    (cuts : ∀ sa ∈ steps, sa.2 ⊆ D) :
    M.proposition1217Remaining start steps \ D = start \ D := by
  classical
  induction steps generalizing start with
  | nil => rfl
  | cons sa rest ih =>
      change M.proposition1217Remaining (start \ sa.2) rest \ D = _
      rw [ih (start \ sa.2) (fun sb hb => cuts sb (List.mem_cons_of_mem _ hb))]
      have cut := cuts sa (List.mem_cons_self)
      ext a
      simp only [Finset.mem_sdiff]
      exact ⟨fun h => ⟨h.1.1, h.2⟩,
        fun h => ⟨⟨h.1, fun ha => h.2 (cut ha)⟩, h.2⟩⟩

/-- Every finite list of removals leaves a subset of its starting state. -/
theorem p1218_remaining_subset (start : Finset M.Atom)
    (steps : List (Finset M.Atom × Finset M.Atom)) :
    M.proposition1217Remaining start steps ⊆ start := by
  induction steps generalizing start with
  | nil => exact Finset.Subset.refl start
  | cons sa rest ih =>
      exact (ih (start \ sa.2)).trans Finset.sdiff_subset

/-- Source lower cuts preserve actual upper atoms and the genuine upper
no-top property. Their upper degrees need not remain at least three. -/
theorem p1218_lowerRun_upper_preserved
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noTop : M.NoCTopFixedEndIn U.state U.upper)
    (R : M.proposition1217Run) (start : R.start = U.state)
    (cuts : ∀ sa ∈ R.steps, sa.2 ⊆ U.lower) :
    U.upper ⊆ R.remaining ∧ M.NoCTopFixedEndIn R.remaining U.upper := by
  classical
  have outside := p1218_remaining_outside U.lower R.start R.steps cuts
  change R.remaining \ U.lower = R.start \ U.lower at outside
  rw [start, p1218_state_sdiff_lower] at outside
  have subset : R.remaining ⊆ U.state := start ▸ p1218_remaining_subset R.start R.steps
  have keep : U.upper ⊆ R.remaining := by
    intro a ha
    rw [← outside] at ha
    exact (Finset.mem_sdiff.mp ha).1
  have cutLower : U.state \ R.remaining ⊆ U.lower := by
    intro a ha
    obtain ⟨inState, removed⟩ := Finset.mem_sdiff.mp ha
    have parts : a ∈ U.upper ∪ U.lower := U.union_eq.symm ▸ inState
    exact (Finset.mem_union.mp parts).resolve_left (fun h => removed (keep h))
  have noTopAfter := p1218_noTop_after_lower_cut hpath hno noTop cutLower
  have same : U.state \ (U.state \ R.remaining) = R.remaining := by
    ext a
    simp only [Finset.mem_sdiff]
    exact ⟨fun h => by tauto, fun h => ⟨subset h, by tauto⟩⟩
  exact ⟨keep, same ▸ noTopAfter⟩

/-- The actual original A-loop, including its recorded first phase, cuts
only lower atoms. This is derived from its frozen traces, not assumed. -/
theorem proposition1218_stageTwo_region_loop_with_lowerCuts
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    {A : Finset M.Atom} {n : M.Atom}
    (selection : M.proposition1218StageTwoInitialSelection U A n) :
    ∃ Q : M.proposition1217Run,
      Q.start = U.state ∧ Q.remaining ⊆ U.state ∧ A ∩ Q.remaining = ∅ ∧
      M.NoCBottomFixedEndIn Q.remaining (U.lower ∩ Q.remaining) ∧
      (∀ a ∈ U.lower ∩ Q.remaining, M.degreeIn Q.remaining a ≠ 2) ∧
      (∀ sa ∈ Q.steps, sa.2 ⊆ U.lower) ∧
      (∀ sa ∈ Q.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsThirtyThreeA sa.1 sa.2) ∧ Q.fourCount = 0 ∧
      Q.thirtyThreeACount = Q.steps.countP (fun sa => decide (sa.2.card = 2)) := by
  obtain ⟨B, P, I, D, Q, cuts, _, _, _, sweep, _, cleanup, _, isteps,
    _, trace, start, steps, _, subset, done, noBottom, terminal, shapes, four, pairs⟩ :=
    proposition1218_stageTwo_region_loop_exists hpath hacyclic hreg htop hbottom hnoTwo
      canonical selection
  refine ⟨Q, start, subset, done, noBottom, terminal, ?_, shapes, four, pairs⟩
  intro sa entry
  rw [steps, isteps] at entry
  rcases List.mem_append.mp entry with entry | entry
  · rcases List.mem_append.mp entry with entry | entry
    · exact p1218_phaseTrace_lowerCuts sweep (by
        intro a ha
        exact (Finset.mem_filter.mp ha).1) sa entry
    · exact (p1218_degreeTwoTrace_lowerCuts cleanup sa entry).trans Finset.inter_subset_left
  · exact p1218_regionTrace_lowerCuts trace sa entry

/-- Consume the actual A-loop endpoint in (5). Its initial degree-two
cleanup is already terminal; then all eligible current single-three
components of the original large carrier are actually processed by DOWN. -/
theorem proposition1218_stageTwo_region_finish_exists
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    {A : Finset M.Atom} {n : M.Atom}
    (selection : M.proposition1218StageTwoInitialSelection U A n) :
    ∃ Q D E : M.proposition1217Run,
      Q.start = U.state ∧ A ∩ Q.remaining = ∅ ∧
      M.Section15MaintrDegreeTwoRun U.lower Q.remaining [] Q.remaining ∧
      (∀ a ∈ U.lower ∩ Q.remaining, M.degreeIn Q.remaining a ≠ 2) ∧
      D.start = Q.remaining ∧
      M.proposition1218StageTwoSingleComponentsTrace U
        (M.proposition1218StageTwoLargeCarrier U.state U.lower)
        Q.remaining D.steps D.remaining ∧
      E.start = U.state ∧ E.steps = Q.steps ++ D.steps ∧ E.remaining = D.remaining ∧
      E.remaining ⊆ U.state ∧ A ∩ E.remaining = ∅ ∧
      U.upper ⊆ E.remaining ∧ M.NoCTopFixedEndIn E.remaining U.upper ∧
      M.NoCBottomFixedEndIn E.remaining (U.lower ∩ E.remaining) ∧
      (∀ a ∈ U.lower ∩ E.remaining, M.degreeIn E.remaining a ≠ 2) ∧
      M.proposition1218StageTwoNoSingleComponents E.remaining (U.lower ∩ E.remaining)
        (M.proposition1218StageTwoLargeCarrier U.state U.lower) ∧
      (∀ sa ∈ E.steps, sa.2 ⊆ U.lower) ∧
      (∀ sa ∈ E.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsThirtyThreeA sa.1 sa.2) ∧ E.fourCount = 0 ∧
      E.thirtyThreeACount = E.steps.countP (fun sa => decide (sa.2.card = 2)) ∧
      E.thirtyThreeACount = Q.thirtyThreeACount + D.thirtyThreeACount ∧
      List.Forall₂ (fun C sa => C = (CutComponent.remainderOf M sa.1).piece sa.2)
        (((CutComponent.remainderOf M E.start).piece U.lower).replayPieces E.steps) E.steps ∧
      ((CutComponent.remainderOf M E.start).piece U.lower).replayLegal E.steps := by
  classical
  obtain ⟨Q, qstart, qsubset, qdone, qnoBottom, qterminal, qcuts, qshapes, _, _⟩ :=
    proposition1218_stageTwo_region_loop_with_lowerCuts hpath hacyclic hreg htop hbottom
      hnoTwo canonical selection
  obtain ⟨D, dstart, dsubset, trace, dcuts, _, noBottom, terminal, done,
    dshapes, _, _⟩ := proposition1218_stageTwo_single_components_exists
      hpath hacyclic hreg htop hbottom hnoTwo U canonical.1.2.2.2.2
      Q.remaining qsubset qnoBottom qterminal
  let E := Q.appendRun D dstart
  have rest : E.remaining = D.remaining := Q.appendRun_remaining D dstart
  have allCuts : ∀ sa ∈ E.steps, sa.2 ⊆ U.lower := by
    intro sa entry
    change sa ∈ Q.steps ++ D.steps at entry
    rcases List.mem_append.mp entry with entry | entry
    · exact qcuts sa entry
    · exact (dcuts sa entry).trans (p1218_componentHull_subset U.state U.lower _)
  have allShapes : ∀ sa ∈ E.steps, M.PieceIsTwo sa.1 sa.2 ∨
      M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2 := by
    intro sa entry
    change sa ∈ Q.steps ++ D.steps at entry
    rcases List.mem_append.mp entry with entry | entry
    · exact qshapes sa entry
    · exact dshapes sa entry
  have upper := p1218_lowerRun_upper_preserved hpath canonical.1.2.2.2.2
    canonical.2.1 E qstart allCuts
  refine ⟨Q, D, E, qstart, qdone, .nil _, qterminal, dstart, trace,
    qstart, rfl, rest, ?_, ?_, upper.1, upper.2, ?_, ?_, ?_, allCuts,
    allShapes, (p1218_phase_run_counts E allShapes).1,
    (p1218_phase_run_counts E allShapes).2,
    Q.appendRun_thirtyThreeACount D dstart, E.lowerReplay_samePieces U.lower,
    E.lowerReplay_legal U.lower allCuts⟩
  · rw [rest]
    exact dsubset.trans qsubset
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    have bad := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ha).1,
      dsubset (rest ▸ (Finset.mem_inter.mp ha).2)⟩
    rw [qdone] at bad
    exact Finset.notMem_empty a bad
  · simpa only [rest] using noBottom
  · simpa only [rest] using terminal
  · simpa only [rest] using done

/-- The same actual Stage 1 R,V supplies the A-loop and the subsequent
single-component DOWN stage. The original large carrier is fixed from V;
no large-threshold branch selection or quantitative gain is asserted. -/
theorem proposition1218_stageOne_exists_source_region_finish
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    {rho3 cTwo cFive : ℝ} (red : M.proposition1217ReductionTwo hbond U rho3 cFive)
    (small : ((M.proposition1218SourceUpperTwoConnections U).card : ℝ) ≤ cTwo⁻¹ * rho3)
    (constants : 2 * cTwo⁻¹ * rho3 ≤ rho3 / 20) :
    ∃ (R : M.proposition1217Run) (V : M.proposition1217UD),
      R.start = U.state ∧ R.remaining = V.state ∧ V.state ⊆ U.state ∧
      V.upper = U.upper ∩ V.state ∧ V.lower = U.lower ∩ V.state ∧
      M.proposition1217IsCanonicalUD hbond V ∧
      M.proposition1218SourceUpperTwoConnections V = ∅ ∧
      (R.fourCount : ℝ) ≤ cTwo⁻¹ * rho3 ∧
      (M.proposition1217FullComponentNumber V : ℝ) ≤ 10 * cFive⁻¹ * rho3 ∧
      rho3 / 5 ≤ ((M.proposition1218GoodUDConnections V).card : ℝ) ∧
      (∀ Y : Finset M.Atom, Y ⊆ V.lower → M.proposition1218StageTwoSeedStatistics V Y) ∧
      ((M.proposition1218StageTwoZ0 V.state V.lower).Nonempty →
        ∃ (A : Finset M.Atom) (n : M.Atom) (Q E : M.proposition1217Run),
          M.proposition1218StageTwoInitialSelection V A n ∧
          Q.start = V.state ∧ Q.remaining ⊆ V.state ∧ A ∩ Q.remaining = ∅ ∧
          V.upper ⊆ Q.remaining ∧ M.NoCTopFixedEndIn Q.remaining V.upper ∧
          M.NoCBottomFixedEndIn Q.remaining (V.lower ∩ Q.remaining) ∧
          (∀ a ∈ V.lower ∩ Q.remaining, M.degreeIn Q.remaining a ≠ 2) ∧
          M.proposition1218StageTwoNoSingleComponents Q.remaining (V.lower ∩ Q.remaining)
            (M.proposition1218StageTwoLargeCarrier V.state V.lower) ∧
          (∀ sa ∈ Q.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
            M.PieceIsThirtyThreeA sa.1 sa.2) ∧ Q.fourCount = 0 ∧
          Q.thirtyThreeACount = Q.steps.countP (fun sa => decide (sa.2.card = 2)) ∧
          E.start = U.state ∧ E.steps = R.steps ++ Q.steps ∧ E.remaining = Q.remaining ∧
          E.fourCount = R.fourCount ∧
          E.thirtyThreeACount = R.thirtyThreeACount + Q.thirtyThreeACount) := by
  obtain ⟨R, V, start, remaining, subset, upper, lower, canonical, noSeeds,
    four, full, good, statistics, select⟩ :=
    proposition1218_stageOne_exists_source_two_mark_selection hpath hacyclic hreg htop hbottom
      hnoTwo U red small constants
  refine ⟨R, V, start, remaining, subset, upper, lower, canonical, noSeeds,
    four, full, good, statistics, ?_⟩
  intro nonempty
  obtain ⟨A, n, selection⟩ := select nonempty
  obtain ⟨_, _, Q, _, _, _, _, _, _, qstart, _, _, qsubset, done, keepUpper,
    noTop, noBottom, terminal, noSingle, _, shapes, qfour, qpair, _, _, _⟩ :=
    proposition1218_stageTwo_region_finish_exists hpath hacyclic hreg htop hbottom hnoTwo
      canonical selection
  have compatible : Q.start = R.remaining := qstart.trans remaining.symm
  let E := R.appendRun Q compatible
  refine ⟨A, n, Q, E, selection, qstart, qsubset, done, keepUpper, noTop, noBottom,
    terminal, noSingle, shapes, qfour, qpair, start, rfl,
    R.appendRun_remaining Q compatible, ?_, R.appendRun_thirtyThreeACount Q compatible⟩
  change (R.appendRun Q compatible).fourCount = R.fourCount
  rw [proposition1217Run.appendRun_fourCount, qfour, Nat.add_zero]

end Boltzmann.Molecule.RawIncidence

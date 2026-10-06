module

public import Boltzmann.Molecule.Cutting.Prop1218StageOneSeeds
public import Boltzmann.Molecule.Cutting.Prop1218StageOneRetention
public import Boltzmann.Molecule.Cutting.Prop1218StageOneRun
public import Boltzmann.Molecule.Cutting.Prop1218StageOneCharge
public import Boltzmann.Molecule.Cutting.Prop1218StageOneSource
public import Boltzmann.Molecule.Cutting.Prop1218PostCutComponents

/-!
# Section 13.5: construction of Stage 1

Source: arXiv:2408.07818v3, printed pages 166--167. The upper two-connection
set is computed from the original state. Its free cut produces the invariant
for the actual degree-two loop. Finite termination, canonical structure and
absence of remaining two-connections are conclusions of this construction.
The good-connection conclusion uses surviving-bond reachability.

The seed loss and cleanup retention are proved from the actual operations.
The final small-branch corollary consumes the source selection's smallness
and the displayed constant inequality. Later stages remain separate;
none of the theorems here discharges the original universal `hobl`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Two-connection witnesses in restricted layers also witness a connection
in the original layers. This applies to the exact output of an actual run. -/
theorem p1218_upperTwoConnections_subset_of_cut
    {before after : M.proposition1217UD}
    (hstate : after.state ⊆ before.state)
    (hupper : after.upper = before.upper ∩ after.state)
    (hlower : after.lower = before.lower ∩ after.state) :
    M.proposition1218UpperTwoConnections after ⊆
      M.proposition1218UpperTwoConnections before := by
  intro n hn
  obtain ⟨hnUpper, p, hp, q, hq, hline, ⟨hpIntact, b, hb, hpSees⟩,
    ⟨hqIntact, c, hc, hqSees⟩⟩ := (p1218_mem_upperTwoConnections after n).mp hn
  rw [hupper] at hnUpper
  rw [hlower] at hb hc
  exact (p1218_mem_upperTwoConnections before n).mpr
    ⟨(Finset.mem_inter.mp hnUpper).1, p, hp, q, hq, hline,
      ⟨hpIntact.mono hstate, b, (Finset.mem_inter.mp hb).1, hpSees⟩,
      ⟨hqIntact.mono hstate, c, (Finset.mem_inter.mp hc).1, hqSees⟩⟩

/-- The literal seed cut followed by a finite cleanup constructs a canonical
UD molecule with no upper two-connections. Full-component nonincrease and
retention of each unbroken good connection are proved for that same output.
There is no post-cut canonical or degree certificate among the inputs. -/
theorem proposition1218_stageOne_exists_canonical
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    (hcanonical : M.proposition1217IsCanonicalUD hbond U) :
    ∃ (cuts : List M.Atom) (V : M.proposition1217UD),
      M.Section15MaintrDegreeTwoRun
        (U.state \ M.proposition1218UpperTwoConnections U)
        (U.state \ M.proposition1218UpperTwoConnections U) cuts V.state ∧
      V.state = (U.state \ M.proposition1218UpperTwoConnections U) \ cuts.toFinset ∧
      V.upper = U.upper ∩ V.state ∧ V.lower = U.lower ∩ V.state ∧
      M.proposition1217IsCanonicalUD hbond V ∧
      M.proposition1218UpperTwoConnections V = ∅ ∧
      M.proposition1217FullComponentNumber V ≤ M.proposition1217FullComponentNumber U ∧
      (∀ e : M.Edge, M.proposition1217IsUDConnection U e →
        (M.SegmentIntact V.state e ↔
          M.SegmentIntact (U.state \ M.proposition1218UpperTwoConnections U) e)) ∧
      (∀ e : M.Edge, M.proposition1217IsGoodUDConnection U e →
        M.SegmentIntact (U.state \ M.proposition1218UpperTwoConnections U) e →
          M.proposition1218PostCutGoodUDConnection V e) ∧
      cuts.Nodup ∧ cuts.length ≤ (U.state \ M.proposition1218UpperTwoConnections U).card := by
  classical
  let W := U.afterFreeCut (M.proposition1218UpperTwoConnections U)
  have seedInv : M.proposition1218StageOneInvariant hbond W :=
    (proposition1218StageOneInvariant_of_canonical hcanonical).afterCutAllSeeds
      hpath hbottom
  obtain ⟨cuts, V, run, state, upper, lower, canonical, nodup, length⟩ :=
    proposition1218_stageOneCleanup_exists_canonical hpath hacyclic hreg htop hbottom W seedInv
  have subset : V.state ⊆ W.state := run.remaining_subset
  have originalSubset : V.state ⊆ U.state := subset.trans Finset.sdiff_subset
  have restrict (X : Finset M.Atom) : (X ∩ W.state) ∩ V.state = X ∩ V.state := by
    ext a
    simp only [Finset.mem_inter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, subset h.2⟩, h.2⟩⟩
  have originalUpper : V.upper = U.upper ∩ V.state := upper.trans (restrict U.upper)
  have originalLower : V.lower = U.lower ∩ V.state := lower.trans (restrict U.lower)
  have noSeeds : M.proposition1218UpperTwoConnections V = ∅ := by
    apply Finset.subset_empty.mp
    have keep := p1218_upperTwoConnections_subset_of_cut subset upper lower
    exact (p1218_upperTwoConnections_afterCutAllSeeds_empty U) ▸ keep
  have stays (e : M.Edge) (connection : M.proposition1217IsUDConnection U e)
      (intact : M.SegmentIntact W.state e) : M.SegmentIntact V.state e :=
    proposition1218_ud_segmentIntact_of_degreeTwoRun hpath hacyclic hreg htop hbottom
      run W rfl seedInv e (p1218_udConnection_of_intact_cut rfl rfl connection intact)
  refine ⟨cuts, V, run, state, originalUpper, originalLower, canonical, noSeeds,
    proposition1217FullComponentNumber_mono_cut hpath hreg htop hbottom U V
      originalSubset originalUpper, ?_, ?_, nodup, length⟩
  · intro e connection
    exact ⟨fun intact => intact.mono subset, stays e connection⟩
  · intro e good intact
    exact proposition1218_postCutGoodUDConnection_of_canonical_cut hpath hacyclic hreg htop hbottom
      originalSubset originalUpper originalLower canonical good (stays e good.1 intact)

/-- Stage 1 is an actual partial elementary cutting in the original run
interface. The seed prefix and the degree-two cleanup are concatenated at
their proved common state. Cleanup contributes zero fours, so the complete
stage costs at most one four per original selected seed. -/
theorem proposition1218_stageOne_exists_run
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    (hcanonical : M.proposition1217IsCanonicalUD hbond U) :
    ∃ (R : M.proposition1217Run) (V : M.proposition1217UD),
      R.start = U.state ∧ R.remaining = V.state ∧
      V.state ⊆ U.state ∧ V.upper = U.upper ∩ V.state ∧ V.lower = U.lower ∩ V.state ∧
      M.proposition1217IsCanonicalUD hbond V ∧
      M.proposition1218UpperTwoConnections V = ∅ ∧
      R.fourCount ≤ (M.proposition1218UpperTwoConnections U).card ∧
      M.proposition1217FullComponentNumber V ≤ M.proposition1217FullComponentNumber U ∧
      (∀ sa ∈ R.steps, ∃ n : M.Atom, sa.2 = {n}) ∧
      (∀ e : M.Edge, M.proposition1217IsUDConnection U e →
        (M.SegmentIntact V.state e ↔
          M.SegmentIntact (U.state \ M.proposition1218UpperTwoConnections U) e)) ∧
      (∀ e : M.Edge, M.proposition1217IsGoodUDConnection U e →
        M.SegmentIntact (U.state \ M.proposition1218UpperTwoConnections U) e →
          M.proposition1218PostCutGoodUDConnection V e) := by
  classical
  obtain ⟨cuts, V, trace, _, upper, lower, canonical, noSeeds, full, intact, good, _, _⟩ :=
    proposition1218_stageOne_exists_canonical hpath hacyclic hreg htop hbottom U hcanonical
  have inv := proposition1218StageOneInvariant_of_canonical hcanonical
  obtain ⟨seedRun, prefixStart, prefixRemaining, _, prefixFour, prefixSingleton⟩ :=
    proposition1218_stageOneSeedRun_exists hpath hacyclic hreg htop hbottom U inv
  let W := U.afterFreeCut (M.proposition1218UpperTwoConnections U)
  have seedInv : M.proposition1218StageOneInvariant hbond W :=
    inv.afterCutAllSeeds hpath hbottom
  obtain ⟨cleanup, cleanupStart, cleanupRemaining, _, cleanupFour, cleanupTwo⟩ :=
    proposition1218_degreeTwoRun_to_run hpath hacyclic hreg htop hbottom W seedInv trace
  have middle : cleanup.start = seedRun.remaining := cleanupStart.trans prefixRemaining.symm
  let R := seedRun.appendRun cleanup middle
  have four : R.fourCount ≤ (M.proposition1218UpperTwoConnections U).card := by
    change (seedRun.appendRun cleanup middle).fourCount ≤ _
    rw [proposition1217Run.appendRun_fourCount, cleanupFour, Nat.add_zero]
    exact prefixFour
  refine ⟨R, V, prefixStart,
    (seedRun.appendRun_remaining cleanup middle).trans cleanupRemaining,
    trace.remaining_subset.trans Finset.sdiff_subset, upper, lower,
    canonical, noSeeds, four, full, ?_, intact, good⟩
  intro sa member
  change sa ∈ seedRun.steps ++ cleanup.steps at member
  rcases List.mem_append.mp member with hp | hc
  · exact prefixSingleton sa hp
  · obtain ⟨n, singleton, _⟩ := cleanupTwo sa hc
    exact ⟨n, singleton⟩

/-- The original Reduction 2 data is consumed by the actual Stage 1 run.
The factor-two seed charge, zero cleanup loss and canonical output are all
produced internally for the same run and surviving UD molecule. -/
theorem proposition1218_stageOne_exists_counted_run
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    {rho3 cFive : ℝ} (red : M.proposition1217ReductionTwo hbond U rho3 cFive) :
    ∃ (R : M.proposition1217Run) (V : M.proposition1217UD),
      R.start = U.state ∧ R.remaining = V.state ∧
      V.state ⊆ U.state ∧ V.upper = U.upper ∩ V.state ∧ V.lower = U.lower ∩ V.state ∧
      M.proposition1217IsCanonicalUD hbond V ∧
      M.proposition1218UpperTwoConnections V = ∅ ∧
      R.fourCount ≤ (M.proposition1218UpperTwoConnections U).card ∧
      (M.proposition1217FullComponentNumber V : ℝ) ≤ 10 * cFive⁻¹ * rho3 ∧
      rho3 / 4 - 2 * ((M.proposition1218UpperTwoConnections U).card : ℝ) ≤
        ((M.proposition1218GoodUDConnections V).card : ℝ) ∧
      (∀ sa ∈ R.steps, ∃ n : M.Atom, sa.2 = {n}) := by
  classical
  obtain ⟨R, V, start, remaining, subset, upper, lower, canonical, noSeeds,
    four, full, singletons, _, retain⟩ :=
    proposition1218_stageOne_exists_run hpath hacyclic hreg htop hbottom U red.canonical
  obtain ⟨E, initial, good⟩ := red.connections
  let W := U.afterFreeCut (M.proposition1218UpperTwoConnections U)
  have survive : E \ M.proposition1218BrokenUDConnections W E ⊆
      M.proposition1218GoodUDConnections V := by
    intro e member
    obtain ⟨he, unbroken⟩ := Finset.mem_sdiff.mp member
    have intact : M.SegmentIntact W.state e := by
      by_contra broken
      exact unbroken (Finset.mem_filter.mpr ⟨he, broken⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ e,
      proposition1218_goodUDConnection_of_postCutGood (retain e (good e he) intact)⟩
  have charge := proposition1218_brokenUDConnections_after_seed_cut_card_le
    hpath hbottom (proposition1218StageOneInvariant_of_canonical red.canonical).noReverse
    (fun e he => (good e he).1)
  have goodLower := proposition1218_stageOne_exact survive initial charge
  exact ⟨R, V, start, remaining, subset, upper, lower, canonical, noSeeds, four,
    (Nat.cast_le.mpr full).trans red.fullComponents, goodLower, singletons⟩

/-- Equation (13.15) and the Stage 1 Four bound for the literal source
selection. The branch's smallness and constant condition are explicit source
inputs; all execution, retention and charging conclusions are internally
proved. This is a partial elementary cutting, not Proposition 12.18's final
complete cutting. -/
theorem proposition1218_stageOne_exists_source_bound
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    {rho3 cTwo cFive : ℝ} (red : M.proposition1217ReductionTwo hbond U rho3 cFive)
    (small : ((M.proposition1218SourceUpperTwoConnections U).card : ℝ) ≤ cTwo⁻¹ * rho3)
    (constants : 2 * cTwo⁻¹ * rho3 ≤ rho3 / 20) :
    ∃ (R : M.proposition1217Run) (V : M.proposition1217UD),
      R.start = U.state ∧ R.remaining = V.state ∧
      V.state ⊆ U.state ∧ V.upper = U.upper ∩ V.state ∧ V.lower = U.lower ∩ V.state ∧
      M.proposition1217IsCanonicalUD hbond V ∧
      M.proposition1218SourceUpperTwoConnections V = ∅ ∧
      (R.fourCount : ℝ) ≤ cTwo⁻¹ * rho3 ∧
      (M.proposition1217FullComponentNumber V : ℝ) ≤ 10 * cFive⁻¹ * rho3 ∧
      rho3 / 5 ≤ ((M.proposition1218GoodUDConnections V).card : ℝ) ∧
      (∀ sa ∈ R.steps, ∃ n : M.Atom, sa.2 = {n}) ∧
      (∀ e : M.Edge, M.proposition1217IsGoodUDConnection V e ↔
        M.proposition1218PostCutGoodUDConnection V e) := by
  obtain ⟨R, V, start, remaining, subset, upper, lower, canonical, noSeeds,
    four, full, goodLower, singletons⟩ :=
    proposition1218_stageOne_exists_counted_run hpath hacyclic hreg htop hbottom U red
  have smallSeeds := proposition1218_upperTwoConnections_bound_of_source hpath hnoTwo U
    (proposition1218StageOneInvariant_of_canonical red.canonical).noReverse small
  have noSource : M.proposition1218SourceUpperTwoConnections V = ∅ := by
    rw [proposition1218_sourceUpperTwoConnections_eq hpath hnoTwo V
      (proposition1218StageOneInvariant_of_canonical canonical).noReverse, noSeeds]
  have fourBound : (R.fourCount : ℝ) ≤ cTwo⁻¹ * rho3 :=
    (Nat.cast_le.mpr four).trans smallSeeds
  have goodBound : rho3 / 5 ≤ ((M.proposition1218GoodUDConnections V).card : ℝ) := by
    linarith
  refine ⟨R, V, start, remaining, subset, upper, lower, canonical, noSource,
    fourBound, full, goodBound, singletons, ?_⟩
  intro e
  exact (proposition1218_postCutGoodUDConnection_iff hpath htop hbottom
    (fun _ ha => proposition1218_lower_degree_three_le_of_canonical
      hpath hacyclic hreg htop hbottom canonical ha) e).symm

end Boltzmann.Molecule.RawIncidence

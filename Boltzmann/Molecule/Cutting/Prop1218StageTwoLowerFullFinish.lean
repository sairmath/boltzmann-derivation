module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoLowerFullCost
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoLowerComponentFinish
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoFaithfulSource
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoLargeRhoGain
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoLowerRun
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoFinishing

/-!
# Completing the lower layer with its actual full-component budget

Remove one whole actual lower component at a time. A nonfull component
costs no Four, and a full component costs one. The proved component erase
identity pays each step with a distinct entry in the original actual
full-component set. The recursion uses cardinal descent only to terminate;
its numerical output budget counts components, not atoms.

The final consumers append this remaining lower execution and the existing
upper UP tally to the original large-carrier run, preserving its piece list
and gain. All degrees and fullness are measured in the whole cut state.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- An actual complete lower run pays at most one Four for each of its
original full components. No run, trace or output budget is an input. -/
theorem p1218_lower_full_finish_exists
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (U : M.proposition1217UD)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noBottom : M.NoCBottomFixedEndIn U.state U.lower)
    (terminal : ∀ a ∈ U.lower, M.degreeIn U.state a ≠ 2) :
    ∃ R : M.proposition1217Run, R.start = U.state ∧ R.remaining = U.upper ∧
      (∀ sa ∈ R.steps, sa.2 ⊆ U.lower) ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      R.fourCount ≤ (M.p1218_fullLowerComponents U.state U.lower).card := by
  classical
  induction bound : U.lower.card using Nat.strong_induction_on generalizing U with
  | h bound ih =>
      by_cases empty : U.lower = ∅
      · have state : U.state = U.upper := by
          simpa only [empty, Finset.union_empty] using U.union_eq.symm
        refine ⟨M.p1218_emptyRun U.state, rfl, state, ?_, ?_, ?_⟩
        · simp [p1218_emptyRun]
        · simp [p1218_emptyRun]
        · exact Nat.zero_le _
      · obtain ⟨n, highest⟩ := M.exists_isHighestIn hacyclic
          (Finset.nonempty_iff_ne_empty.mpr empty)
        let C := M.proposition1218StageTwoLowerComponent U.state U.lower n
        have inLower : C ⊆ U.lower := p1218_lowerComponent_subset _ _ _
        have self : n ∈ C := p1218_lowerComponent_self highest.1
        obtain ⟨P, pstart, pend, pcuts, pbottom, pterminal, pshapes, pfour⟩ :=
          p1218_lowerComponent_finish_exists hpath hacyclic hreg htop hbottom hnoTwo
            hno noBottom terminal highest
        let V := U.restrictTo (U.state \ C) Finset.sdiff_subset
        have vupper : V.upper = U.upper := by
          apply Finset.inter_eq_left.mpr
          intro a ha
          exact Finset.mem_sdiff.mpr ⟨proposition1217_upper_subset_state U ha,
            fun inside => Finset.disjoint_left.mp U.disjoint_parts ha (inLower inside)⟩
        have smaller : V.lower.card < U.lower.card := by
          apply Finset.card_lt_card
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨Finset.inter_subset_left, ?_⟩
          intro equal
          have member : n ∈ V.lower := equal.symm ▸ highest.1
          exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp member).2).2 self
        have vbottom : M.NoCBottomFixedEndIn V.state V.lower := by
          change M.NoCBottomFixedEndIn (U.state \ C) (U.lower ∩ (U.state \ C))
          exact pend ▸ pbottom
        have vterminal : ∀ a ∈ V.lower, M.degreeIn V.state a ≠ 2 := by
          change ∀ a ∈ U.lower ∩ (U.state \ C), M.degreeIn (U.state \ C) a ≠ 2
          exact pend ▸ pterminal
        obtain ⟨D, dstart, dend, dcuts, dshapes, dfour⟩ :=
          ih V.lower.card (by omega) V (p1218_noReverse_restrictTo
            Finset.sdiff_subset hno) vbottom vterminal rfl
        have compatible : D.start = P.remaining := dstart.trans pend.symm
        let R := P.appendRun D compatible
        have budget := p1218_fullLowerComponents_cut_card hpath hno highest.1
        refine ⟨R, pstart, (P.appendRun_remaining D compatible).trans
          (dend.trans vupper), ?_, ?_, ?_⟩
        · intro sa member
          rcases List.mem_append.mp member with member | member
          · exact (pcuts sa member).trans inLower
          · exact (dcuts sa member).trans Finset.inter_subset_left
        · intro sa member
          exact (List.mem_append.mp member).elim (pshapes sa) (dshapes sa)
        · change (P.appendRun D compatible).fourCount ≤ _
          rw [proposition1217Run.appendRun_fourCount, pfour]
          change (if M.r106IsFullIn U.state C then 1 else 0) + D.fourCount ≤ _
          change (M.p1218_fullLowerComponents V.state V.lower).card +
            (if M.r106IsFullIn U.state C then 1 else 0) = _ at budget
          omega

/-- The four permitted lower output shapes exclude both exceptional pairs. -/
theorem p1218_lower_finish_noExceptional {S A : Finset M.Atom}
    (shape : M.PieceIsTwo S A ∨ M.PieceIsThree S A ∨
      M.PieceIsFour S A ∨ M.PieceIsThirtyThreeA S A) :
    ¬ M.PieceIsThirtyThreeB S A ∧ ¬ M.PieceIsFortyFour S A := by
  have single {k : ℕ} (h : M.PieceIsSingleOfDegree S A k) :
      ¬ M.PieceIsThirtyThreeB S A ∧ ¬ M.PieceIsFortyFour S A :=
    ⟨fun bad => M.false_of_pieceIsSinglePair h
        (M.pieceIsPairOfDegree_of_pieceIsThirtyThree bad.1),
      fun bad => M.false_of_pieceIsSinglePair h
        (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad)⟩
  rcases shape with two | three | four | pair
  · exact single (M.pieceIsSingleOfDegree_of_pieceIsTwo two)
  · exact single (M.pieceIsSingleOfDegree_of_pieceIsThree three)
  · exact single (M.pieceIsSingleOfDegree_of_pieceIsFour four)
  · exact ⟨fun bad => bad.2 pair, fun bad => M.false_of_pieceIsPairOfDegree
      (M.pieceIsPairOfDegree_of_pieceIsThirtyThree pair.1)
      (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad) (by decide)⟩

/-- Finish the actual remainder of a lower prefix, then append the original
upper UP. The remaining lower cost is charged to full lower components of
the original U; the existing upper counter pays only the upper execution. -/
theorem p1218_finish_lower_prefix_full_budget
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    (inv : M.proposition1218StageOneInvariant hbond U)
    (Q : M.proposition1217Run) (qstart : Q.start = U.state)
    (cuts : ∀ sa ∈ Q.steps, sa.2 ⊆ U.lower)
    (noBottom : M.NoCBottomFixedEndIn Q.remaining (U.lower ∩ Q.remaining))
    (terminal : ∀ a ∈ U.lower ∩ Q.remaining, M.degreeIn Q.remaining a ≠ 2)
    (shapes : ∀ sa ∈ Q.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
      M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) :
    ∃ T : M.proposition1217Tally, T.start = U.state ∧
      T.steps.take Q.steps.length = Q.steps ∧
      T.fourCount ≤ Q.fourCount +
        Nat.card {c : M.BondComponent U.lower //
          M.r106IsFullIn U.state (M.componentOfClass U.lower c)} +
        M.proposition1217FullComponentNumber U ∧
      Q.thirtyThreeACount ≤ T.toproposition1217Run.thirtyThreeACount ∧
      T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 := by
  classical
  have subset : Q.remaining ⊆ U.state := qstart ▸ p1218_remaining_subset Q.start Q.steps
  let W := U.restrictTo Q.remaining subset
  have keepUpper := p1218_lowerRun_upper_preserved hpath inv.noReverse inv.noTop Q qstart cuts
  have wupper : W.upper = U.upper := Finset.inter_eq_left.mpr keepUpper.1
  obtain ⟨D, dstart, dend, _, dshapes, dfour⟩ := p1218_lower_full_finish_exists
    hpath hacyclic hreg htop hbottom hnoTwo W
    (p1218_noReverse_restrictTo subset inv.noReverse) noBottom terminal
  have bound : D.fourCount ≤ Nat.card {c : M.BondComponent U.lower //
      M.r106IsFullIn U.state (M.componentOfClass U.lower c)} :=
    (dfour.trans (p1218_fullLowerComponents_card_le_ambient hpath htop hbottom
      W.state W.lower)).trans (p1218_full_layer_component_count_le hpath hreg
        htop hbottom subset rfl)
  have middle : D.start = Q.remaining := dstart
  let L := Q.appendRun D middle
  have lend : L.remaining = U.upper :=
    (Q.appendRun_remaining D middle).trans (dend.trans wupper)
  obtain ⟨upper, ustart, ufour, uB, u44⟩ :=
    proposition1218_stageTwo_upper_exists_tally hpath hacyclic hreg htop hbottom hnoTwo U inv
  have compatible : upper.start = L.remaining := ustart.trans lend.symm
  let T := L.appendTally upper compatible
  have noExceptional : ∀ sa ∈ L.steps,
      ¬ M.PieceIsThirtyThreeB sa.1 sa.2 ∧ ¬ M.PieceIsFortyFour sa.1 sa.2 := by
    intro sa member
    apply p1218_lower_finish_noExceptional
    exact (List.mem_append.mp member).elim (shapes sa) (dshapes sa)
  have lB : L.steps.countP (fun sa => decide (M.PieceIsThirtyThreeB sa.1 sa.2)) = 0 := by
    show List.countP _ L.steps = 0
    rw [List.countP_eq_zero]
    intro sa member
    simpa only [decide_eq_true_eq] using (noExceptional sa member).1
  have l44 : L.steps.countP (fun sa => decide (M.PieceIsFortyFour sa.1 sa.2)) = 0 := by
    show List.countP _ L.steps = 0
    rw [List.countP_eq_zero]
    intro sa member
    simpa only [decide_eq_true_eq] using (noExceptional sa member).2
  refine ⟨T, qstart, ?_, ?_, ?_, ?_, ?_⟩
  · change ((Q.steps ++ D.steps) ++ upper.steps).take Q.steps.length = Q.steps
    simp only [List.append_assoc, List.take_left]
  · change (L.appendTally upper compatible).fourCount ≤ _
    rw [proposition1217_appendTally_fourCount]
    change (Q.appendRun D middle).fourCount + upper.fourCount ≤ _
    rw [proposition1217Run.appendRun_fourCount]
    omega
  · change Q.steps.countP _ ≤ ((Q.steps ++ D.steps) ++ upper.steps).countP _
    simp only [List.countP_append]
    omega
  · change ((Q.steps ++ D.steps) ++ upper.steps).countP _ = 0
    change List.countP _ L.steps = 0 at lB
    rw [List.countP_append]
    exact Nat.add_eq_zero_iff.mpr ⟨lB, uB⟩
  · change ((Q.steps ++ D.steps) ++ upper.steps).countP _ = 0
    change List.countP _ L.steps = 0 at l44
    rw [List.countP_append]
    exact Nat.add_eq_zero_iff.mpr ⟨l44, u44⟩

/-- One Stage 1 and one original large-carrier phase are extended to an
actual complete tally. The cost uses the original lower component count
and the original Reduction 2 upper full bound. The same Q supplies the
retained pair gain; goodness is not inferred from that shape. -/
theorem proposition1218_stageOne_exists_source_full_finish
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    {rho3 cTwo cFive : ℝ} (red : M.proposition1217ReductionTwo hbond U rho3 cFive)
    (small : ((M.proposition1218SourceUpperTwoConnections U).card : ℝ) ≤ cTwo⁻¹ * rho3)
    (constants : 2 * cTwo⁻¹ * rho3 ≤ rho3 / 20) :
    ∃ (R : M.proposition1217Run) (V : M.proposition1217UD)
      (Q : M.proposition1217Run) (T : M.proposition1217Tally),
      R.start = U.state ∧ R.remaining = V.state ∧ V.state ⊆ U.state ∧
      V.upper = U.upper ∩ V.state ∧ V.lower = U.lower ∩ V.state ∧
      M.proposition1217IsCanonicalUD hbond V ∧
      (∀ sa ∈ R.steps, ∃ n : M.Atom, sa.2 = {n}) ∧
      Q.start = V.state ∧
      Q.remaining = V.state \ M.proposition1218StageTwoLargeCarrier V.state V.lower ∧
      M.proposition1218StageTwoLargeTrace V V.state Q.steps Q.remaining ∧
      T.start = U.state ∧
      T.steps.take (R.steps.length + Q.steps.length) = R.steps ++ Q.steps ∧
      (T.fourCount : ℝ) ≤ cTwo⁻¹ * rho3 + (M.bondComponentNumber U.lower : ℝ) +
        10 * cFive⁻¹ * rho3 ∧
      Q.thirtyThreeACount ≤ T.toproposition1217Run.thirtyThreeACount ∧
      T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      (M.proposition1218OvComponentNumber V.state
        (M.proposition1218StageTwoZ0 V.state V.lower) : ℝ) / 10 ≤
          (T.toproposition1217Run.thirtyThreeACount : ℝ) := by
  classical
  obtain ⟨R, V, Q, E, start, remaining, subset, upper, lower, canonical, _,
    four, full, _, _, qstart, qend, trace, cuts, _, _,
    noBottom, terminal, shapes, qfour, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, gain, singletons⟩ :=
    proposition1218_stageOne_exists_source_faithful_gain hpath hacyclic hreg htop hbottom
      hnoTwo U red small constants
  have qshapes : ∀ sa ∈ Q.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
      M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2 := by
    intro sa member
    rcases shapes sa member with two | three | pair
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inr pair))
  obtain ⟨tail, tstart, tprefix, tfour, tpair, tB, t44⟩ :=
    p1218_finish_lower_prefix_full_budget hpath hacyclic hreg htop hbottom hnoTwo V
      (proposition1218StageOneInvariant_of_canonical canonical) Q qstart
      (fun sa member => (cuts sa member).trans (p1218_componentHull_subset _ _ _))
      noBottom terminal qshapes
  have compatible : tail.start = R.remaining := tstart.trans remaining.symm
  let T := R.appendTally tail compatible
  have lowerBudget : Nat.card {c : M.BondComponent V.lower //
      M.r106IsFullIn V.state (M.componentOfClass V.lower c)} ≤
      M.bondComponentNumber U.lower := by
    have cut := p1218_full_layer_component_count_le hpath hreg htop hbottom subset lower
    apply cut.trans
    rw [bondComponentNumber, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective (fun c => c.1) Subtype.val_injective
  have cost : (T.fourCount : ℝ) ≤ cTwo⁻¹ * rho3 +
      (M.bondComponentNumber U.lower : ℝ) + 10 * cFive⁻¹ * rho3 := by
    have bound : tail.fourCount ≤ M.bondComponentNumber U.lower +
        M.proposition1217FullComponentNumber V := by
      rw [qfour, Nat.zero_add] at tfour
      exact tfour.trans (Nat.add_le_add_right lowerBudget _)
    have realBound : (tail.fourCount : ℝ) ≤ (M.bondComponentNumber U.lower : ℝ) +
        (M.proposition1217FullComponentNumber V : ℝ) := by exact_mod_cast bound
    change ((R.appendTally tail compatible).fourCount : ℝ) ≤ _
    rw [proposition1217_appendTally_fourCount, Nat.cast_add]
    linarith
  have pair : Q.thirtyThreeACount ≤ T.toproposition1217Run.thirtyThreeACount := by
    change Q.thirtyThreeACount ≤ (R.steps ++ tail.steps).countP _
    rw [List.countP_append]
    exact tpair.trans (Nat.le_add_left _ _)
  have rshapes := p1218_singleton_run_noExceptional R singletons
  have rB : R.steps.countP (fun sa => decide (M.PieceIsThirtyThreeB sa.1 sa.2)) = 0 := by
    rw [List.countP_eq_zero]
    intro sa member
    simpa only [decide_eq_true_eq] using (rshapes sa member).1
  have r44 : R.steps.countP (fun sa => decide (M.PieceIsFortyFour sa.1 sa.2)) = 0 := by
    rw [List.countP_eq_zero]
    intro sa member
    simpa only [decide_eq_true_eq] using (rshapes sa member).2
  refine ⟨R, V, Q, T, start, remaining, subset, upper, lower, canonical, singletons,
    qstart, qend, trace, start, ?_, cost, pair, ?_, ?_, gain.trans (Nat.cast_le.mpr pair)⟩
  · change (R.steps ++ tail.steps).take (R.steps.length + Q.steps.length) = _
    rw [List.take_add, List.take_left, List.drop_left, tprefix]
  · change (R.steps ++ tail.steps).countP _ = 0
    rw [List.countP_append]
    exact Nat.add_eq_zero_iff.mpr ⟨rB, tB⟩
  · change (R.steps ++ tail.steps).countP _ = 0
    rw [List.countP_append]
    exact Nat.add_eq_zero_iff.mpr ⟨r44, t44⟩

/-- Consume the natural large branch only after producing its actual V.
Both the restricted and ambient-seed readings yield (13.16). The genuine
small-lower branch and the displayed constant inequality yield (13.17).
Under the printed Reduction 1 convention that all ThirtyThreeA pieces are
good, the same complete tally satisfies (12.26). This convention is explicit;
it is not asserted for arbitrary splitting data, and its upstream finite
exceptions and absorption in Proposition 9.7 are not proved here. -/
theorem proposition1218_stageOne_exists_source_large_branch_finish
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    {rho3 cTwo cFive : ℝ} (red : M.proposition1217ReductionTwo hbond U rho3 cFive)
    (small : ((M.proposition1218SourceUpperTwoConnections U).card : ℝ) ≤ cTwo⁻¹ * rho3)
    (constants : 2 * cTwo⁻¹ * rho3 ≤ rho3 / 20) :
    ∃ (R : M.proposition1217Run) (V : M.proposition1217UD)
      (Q : M.proposition1217Run) (T : M.proposition1217Tally),
      R.start = U.state ∧ R.remaining = V.state ∧ V.state ⊆ U.state ∧
      V.upper = U.upper ∩ V.state ∧ V.lower = U.lower ∩ V.state ∧
      M.proposition1217IsCanonicalUD hbond V ∧
      (∀ sa ∈ R.steps, ∃ n : M.Atom, sa.2 = {n}) ∧
      Q.start = V.state ∧
      Q.remaining = V.state \ M.proposition1218StageTwoLargeCarrier V.state V.lower ∧
      M.proposition1218StageTwoLargeTrace V V.state Q.steps Q.remaining ∧
      T.start = U.state ∧
      T.steps.take (R.steps.length + Q.steps.length) = R.steps ++ Q.steps ∧
      (T.fourCount : ℝ) ≤ cTwo⁻¹ * rho3 + (M.bondComponentNumber U.lower : ℝ) +
        10 * cFive⁻¹ * rho3 ∧
      Q.thirtyThreeACount ≤ T.toproposition1217Run.thirtyThreeACount ∧
      T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      (M.proposition1218OvComponentNumber V.state
        (M.proposition1218StageTwoZ0 V.state V.lower) : ℝ) / 10 ≤
          (T.toproposition1217Run.thirtyThreeACount : ℝ) ∧
      (∀ d : ℕ, (10 / upsilon d) ^ 4 * cTwo⁻¹ * rho3 ≤
        (M.proposition1218OvComponentNumber V.state
          (M.proposition1218StageTwoZ0 V.state V.lower) : ℝ) →
        100 * ((upsilon d)⁻¹) ^ 4 * cTwo⁻¹ * rho3 ≤
          (T.toproposition1217Run.thirtyThreeACount : ℝ)) ∧
      (∀ d : ℕ, (10 / upsilon d) ^ 4 * cTwo⁻¹ * rho3 ≤
        (M.proposition1218StageTwoAmbientSeedCount V.state V.lower
          (M.proposition1218StageTwoZ0 V.state V.lower) : ℝ) →
        100 * ((upsilon d)⁻¹) ^ 4 * cTwo⁻¹ * rho3 ≤
          (T.toproposition1217Run.thirtyThreeACount : ℝ)) ∧
      (∀ cThree : ℝ,
        ¬ cThree⁻¹ * rho3 ≤ (M.bondComponentNumber U.lower : ℝ) →
        cThree⁻¹ * rho3 + 10 * cFive⁻¹ * rho3 ≤ cTwo⁻¹ * rho3 →
        (T.fourCount : ℝ) ≤ 2 * cTwo⁻¹ * rho3) ∧
      (∀ (d : ℕ) (D : M.SplittingData d) (cThree cFour : ℝ),
        (∀ S : Finset M.Atom, S ⊆ U.state → ∀ A : Finset M.Atom, A ⊆ S →
          M.PieceIsThirtyThreeA S A → M.IsGoodPiece S A D) →
        ¬ cThree⁻¹ * rho3 ≤ (M.bondComponentNumber U.lower : ℝ) →
        cThree⁻¹ * rho3 + 10 * cFive⁻¹ * rho3 ≤ cTwo⁻¹ * rho3 →
        cFour⁻¹ ≤ upsilon d / 20 * ((10 / upsilon d) ^ 4 * cTwo⁻¹) -
          (d : ℝ) * (2 * cTwo⁻¹ + 0) →
        (10 / upsilon d) ^ 4 * cTwo⁻¹ * rho3 ≤
          (M.proposition1218OvComponentNumber V.state
            (M.proposition1218StageTwoZ0 V.state V.lower) : ℝ) →
        proposition1217Equation1226 d (T.goodCount D) T.fourCount cFour rho3 ∧
          M.proposition1217Prop1218Conclusion D U cFour rho3) := by
  classical
  obtain ⟨R, V, Q, T, start, remaining, subset, upper, lower, canonical, singletons,
    qstart, qend, trace, tstart, prefixSteps, four, pair, noB, no44, gain⟩ :=
    proposition1218_stageOne_exists_source_full_finish hpath hacyclic hreg htop hbottom
      hnoTwo U red small constants
  have product_nonneg : 0 ≤ cTwo⁻¹ * rho3 :=
    (Nat.cast_nonneg (M.proposition1218SourceUpperTwoConnections U).card).trans small
  have rho_nonneg : 0 ≤ rho3 := by linarith
  have lowerCost (cThree : ℝ)
      (smallLower : ¬ cThree⁻¹ * rho3 ≤ (M.bondComponentNumber U.lower : ℝ))
      (costConstants : cThree⁻¹ * rho3 + 10 * cFive⁻¹ * rho3 ≤ cTwo⁻¹ * rho3) :
      (T.fourCount : ℝ) ≤ 2 * cTwo⁻¹ * rho3 := by
    have strict := lt_of_not_ge smallLower
    linarith
  refine ⟨R, V, Q, T, start, remaining, subset, upper, lower, canonical, singletons,
    qstart, qend, trace, tstart, prefixSteps, four, pair, noB, no44, gain, ?_, ?_, lowerCost, ?_⟩
  · intro d large
    exact p1218_largeRho_pair_lower product_nonneg large gain
  · intro d large
    exact p1218_largeRho_pair_lower_of_ambientZ0 V.state V.lower product_nonneg large gain
  · intro d D cThree cFour reductionOne smallLower costConstants gainConstants large
    have pairGood : T.toproposition1217Run.thirtyThreeACount ≤ T.goodCount D := by
      apply List.countP_mono_left
      intro sa member shape
      have current : sa.1 ⊆ U.state := tstart ▸
        proposition1217_state_subset_of_mem T.chain T.piece_subset T.head member
      exact decide_eq_true (reductionOne sa.1 current sa.2
        (T.piece_subset sa member) (of_decide_eq_true shape))
    have good : (M.proposition1218OvComponentNumber V.state
        (M.proposition1218StageTwoZ0 V.state V.lower) : ℝ) ≤ 10 * (T.goodCount D : ℝ) := by
      have pairGoodReal : (T.toproposition1217Run.thirtyThreeACount : ℝ) ≤
          (T.goodCount D : ℝ) := by exact_mod_cast pairGood
      linarith
    have equation : proposition1217Equation1226 d (T.goodCount D) T.fourCount cFour rho3 :=
      proposition1218_threeCompBranch_equation1226 rho_nonneg large good
      (full := T.fourCount) (earlierFours := 0) (a := 2 * cTwo⁻¹) (c := 0)
      (by omega) (lowerCost cThree smallLower costConstants) (by simp) gainConstants
    refine ⟨equation, T, tstart, no44, ?_, equation⟩
    intro sa member bad
    have excluded := (List.countP_eq_zero.mp noB) sa member
    exact False.elim (excluded (decide_eq_true bad))

end Boltzmann.Molecule.RawIncidence

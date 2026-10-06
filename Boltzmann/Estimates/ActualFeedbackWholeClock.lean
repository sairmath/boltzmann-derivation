module

public import Boltzmann.Molecule.ActualDeletionClockRecombination
public import Boltzmann.Estimates.ActualFeedbackCommonClockPrefactor

/-!
# The same feedback prefactor for velocities and whole original clocks

Locked paper, printed93, Proposition9.8 Part3, equation(9.99). The actual
split-deletion output retains exactly the original atoms outside the
removed set. Its omitted native coordinates count only the intersection
with that retained set. The original omitted set splits into retained and
removed omitted atoms, without choosing any values for omitted clocks.

The proved original partition inequality contributes the box factor
tau^(number of removed, non-omitted atoms). For each removed omitted atom,
1 <= c*tau*L^(K+1) follows from c>=1, tau^(-1)<=L, L>=1 and K>=0.
Thus this box factor restores the full original atom exponent and charges
only the original omitted cardinality. All real powers are retained.

The final theorem chooses the SAME removed set and B from the constructive
native feedback theorem, before dimension, velocities, cutoff, L, K and
omitted coordinates. Its original velocity estimate is unchanged. Only
the clock conclusion is upgraded from the selected block to the entire
original projected domain. No independence, target measure factorization,
momentum, target forest or boundary-energy law is assumed. The original
auxiliary cluster-forest hypothesis remains explicit; the native clock
estimate in the recombination lemma is produced by the constructive consumer.

This is the single-layer feedback conclusion, not a multilayer assembly
or a physical operator/error identification. Empty edges and all original
atom labels are preserved by the existing split-line construction.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFeedbackWholeClock

open Classical MeasureTheory
open ActualSplitDeletionClock
open scoped ENNReal BigOperators

noncomputable section

private theorem removed_box_absorbed
    (c t L K : ℝ) (cOne : 1 ≤ c) (tPositive : 0 < t)
    (oneLeL : 1 ≤ L) (kNonnegative : 0 ≤ K) (inverseWidth : t⁻¹ ≤ L)
    (s q : ℕ) :
    t ^ s ≤ (c * t) ^ (s + q) * L ^ ((K + 1) * (q : ℝ)) := by
  have cNonnegative : 0 ≤ c := zero_le_one.trans cOne
  have lNonnegative : 0 ≤ L := zero_le_one.trans oneLeL
  have scaleNonnegative : 0 ≤ c * t := mul_nonneg cNonnegative tPositive.le
  have timeScale : t ≤ c * t := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right cOne tPositive.le
  have logScale : L ≤ L ^ (K + 1) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le oneLeL (by linarith : (1 : ℝ) ≤ K + 1))
  have timeLog : 1 ≤ t * L := by
    have estimate := mul_le_mul_of_nonneg_left inverseWidth tPositive.le
    simpa only [mul_inv_cancel₀ (ne_of_gt tPositive)] using estimate
  have gainOne : 1 ≤ c * t * L ^ (K + 1) :=
    timeLog.trans (mul_le_mul timeScale logScale lNonnegative scaleNonnegative)
  calc
    t ^ s = t ^ s * 1 := (mul_one _).symm
    _ ≤ (c * t) ^ s * (c * t * L ^ (K + 1)) ^ q :=
      mul_le_mul (pow_le_pow_left₀ tPositive.le timeScale s)
        (one_le_pow₀ gainOne) zero_le_one (pow_nonneg scaleNonnegative s)
    _ = (c * t) ^ (s + q) * L ^ ((K + 1) * (q : ℝ)) := by
      rw [pow_add, Real.rpow_mul_natCast lNonnegative (K + 1) q,
        mul_pow (c * t) (L ^ (K + 1)) q]
      ring

/-- All three cardinalities are those of the actual split output and the
original atom sets, including empty retained and omitted carriers. -/
theorem splitDeletion_clock_counts
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (removed omitted : Finset data.incidence.Atom) :
    let selected := (Finset.univ : Finset data.incidence.Atom) \ removed
    let output := data.toyCutOutput wellFormed selected true
    output.incidence.atomCount = selected.card ∧
      output.incidence.atomCount + removed.card = data.incidence.atomCount ∧
      (nativeOmitted data wellFormed selected omitted).card =
        (selected ∩ omitted).card ∧
      (nativeOmitted data wellFormed selected omitted).card +
          (removed ∩ omitted).card = omitted.card ∧
      (removed \ omitted).card + (removed ∩ omitted).card = removed.card := by
  let selected := (Finset.univ : Finset data.incidence.Atom) \ removed
  let output := data.toyCutOutput wellFormed selected true
  have atomCard : Fintype.card output.incidence.Atom = output.incidence.atomCount := by
    simpa only [RawIncidence.atomFinset, Finset.card_univ] using output.incidence.card_atomFinset
  have outputCount : output.incidence.atomCount = selected.card := by
    let names : output.incidence.Atom ≃ ↥selected :=
      (data.toyCutOutputAtoms wellFormed selected true).trans
        (Equiv.subtypeEquivRight fun atom => by simp)
    calc
      _ = Fintype.card output.incidence.Atom := atomCard.symm
      _ = Fintype.card ↥selected := Fintype.card_congr names
      _ = _ := Fintype.card_coe selected
  have totalCount : selected.card + removed.card = data.incidence.atomCount := by
    calc
      _ = (Finset.univ : Finset data.incidence.Atom).card :=
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ removed)
      _ = _ := by
        simpa only [RawIncidence.atomFinset] using data.incidence.card_atomFinset
  have keptOmitted : selected ∩ omitted = omitted \ removed := by
    ext atom
    simp only [selected, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact and_comm
  have omittedCount : (selected ∩ omitted).card + (removed ∩ omitted).card =
      omitted.card := by
    rw [keptOmitted, Finset.inter_comm removed omitted]
    exact Finset.card_sdiff_add_card_inter omitted removed
  refine ⟨outputCount, ?_, nativeOmitted_card data wellFormed selected omitted, ?_,
    Finset.card_sdiff_add_card_inter removed omitted⟩
  · rw [outputCount]
    exact totalCount
  · rw [nativeOmitted_card]
    exact omittedCount

/-- Upgrade a previously proved native SAME-B clock estimate to the whole
original projected domain. The measure inequality is supplied internally
by the actual split-deletion correspondence and original box theorem. -/
theorem whole_projected_clock_bound_of_native
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (removed : Finset data.incidence.Atom) (tau : PositiveLayerWidth)
    (B c : ℝ) (cOne : 1 ≤ c) :
    let selected := (Finset.univ : Finset data.incidence.Atom) \ removed
    let output := data.toyCutOutput wellFormed selected true
    (∀ (L K : ℝ), 1 ≤ L → 0 ≤ K →
      (data.incidence.atomCount : ℝ) ≤ L ^ K → (tau.1 : ℝ)⁻¹ ≤ L →
      ∀ native : Finset output.incidence.Atom,
        ENNReal.ofReal B *
            volume (ActualProjectedClockDomain.projectedDomain output.layers tau native) ≤
          ENNReal.ofReal ((c * (tau.1 : ℝ)) ^ selected.card *
            L ^ ((K + 1) * (native.card : ℝ)))) →
    ∀ (L K : ℝ), 1 ≤ L → 0 ≤ K →
      (data.incidence.atomCount : ℝ) ≤ L ^ K → (tau.1 : ℝ)⁻¹ ≤ L →
      ∀ omitted : Finset data.incidence.Atom,
        ENNReal.ofReal B *
            volume (ActualProjectedClockDomain.projectedDomain data.layers tau omitted) ≤
          ENNReal.ofReal ((c * (tau.1 : ℝ)) ^ data.incidence.atomCount *
            L ^ ((K + 1) * (omitted.card : ℝ))) := by
  let selected := (Finset.univ : Finset data.incidence.Atom) \ removed
  let output := data.toyCutOutput wellFormed selected true
  dsimp only
  intro nativeBound L K oneLeL kNonnegative countBound inverseWidth omitted
  let native := nativeOmitted data wellFormed selected omitted
  have tPositive : 0 < (tau.1 : ℝ) := by exact_mod_cast tau.2
  have cNonnegative : 0 ≤ c := zero_le_one.trans cOne
  have lPositive : 0 < L := zero_lt_one.trans_le oneLeL
  have scaleNonnegative : 0 ≤ c * (tau.1 : ℝ) := mul_nonneg cNonnegative tPositive.le
  have counts := splitDeletion_clock_counts data wellFormed removed omitted
  have totalCount : selected.card + removed.card = data.incidence.atomCount := by
    rw [← counts.1]
    exact counts.2.1
  have omittedCount : native.card + (removed ∩ omitted).card = omitted.card :=
    counts.2.2.2.1
  have removedCount : (removed \ omitted).card + (removed ∩ omitted).card = removed.card :=
    counts.2.2.2.2
  have split := ActualDeletionClockRecombination.volume_projectedDomain_le_splitDeletion_mul_removed_box
    data wellFormed removed omitted tau
  have estimate := nativeBound L K oneLeL kNonnegative countBound inverseWidth native
  have leadingNonnegative :
      0 ≤ (c * (tau.1 : ℝ)) ^ selected.card * L ^ ((K + 1) * (native.card : ℝ)) :=
    mul_nonneg (pow_nonneg scaleNonnegative _) (Real.rpow_nonneg lPositive.le _)
  have scalar :
      ((c * (tau.1 : ℝ)) ^ selected.card * L ^ ((K + 1) * (native.card : ℝ))) *
          (tau.1 : ℝ) ^ (removed \ omitted).card ≤
        (c * (tau.1 : ℝ)) ^ data.incidence.atomCount *
          L ^ ((K + 1) * (omitted.card : ℝ)) := by
    have loss := removed_box_absorbed c (tau.1 : ℝ) L K cOne tPositive
      oneLeL kNonnegative inverseWidth (removed \ omitted).card (removed ∩ omitted).card
    rw [removedCount] at loss
    calc
      _ ≤ ((c * (tau.1 : ℝ)) ^ selected.card * L ^ ((K + 1) * (native.card : ℝ))) *
          ((c * (tau.1 : ℝ)) ^ removed.card *
            L ^ ((K + 1) * ((removed ∩ omitted).card : ℝ))) :=
        mul_le_mul_of_nonneg_left loss leadingNonnegative
      _ = (c * (tau.1 : ℝ)) ^ (selected.card + removed.card) *
          L ^ ((K + 1) * ((native.card + (removed ∩ omitted).card : ℕ) : ℝ)) := by
        rw [pow_add, Nat.cast_add, mul_add, Real.rpow_add lPositive]
        ring
      _ = _ := by rw [totalCount, omittedCount]
  calc
    _ ≤ ENNReal.ofReal B *
        (volume (ActualProjectedClockDomain.projectedDomain output.layers tau native) *
          ENNReal.ofReal ((tau.1 : ℝ) ^ (removed \ omitted).card)) :=
      mul_le_mul_right split (ENNReal.ofReal B)
    _ = (ENNReal.ofReal B *
        volume (ActualProjectedClockDomain.projectedDomain output.layers tau native)) *
          ENNReal.ofReal ((tau.1 : ℝ) ^ (removed \ omitted).card) := (mul_assoc _ _ _).symm
    _ ≤ ENNReal.ofReal ((c * (tau.1 : ℝ)) ^ selected.card *
          L ^ ((K + 1) * (native.card : ℝ))) *
        ENNReal.ofReal ((tau.1 : ℝ) ^ (removed \ omitted).card) :=
      mul_le_mul_left estimate _
    _ = ENNReal.ofReal
        (((c * (tau.1 : ℝ)) ^ selected.card * L ^ ((K + 1) * (native.card : ℝ))) *
          (tau.1 : ℝ) ^ (removed \ omitted).card) :=
      (ENNReal.ofReal_mul leadingNonnegative).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal scalar

/-- Construct one original feedback set and one prefactor before all
analytic parameters. This is the single-layer common velocity and WHOLE
original projected-clock conclusion of the feedback step. -/
theorem exists_feedback_whole_clock_prefactor
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (singleLayer : ∀ atom : data.incidence.Atom, data.layers.atomLayer atom = layer)
    (auxiliaryForest : data.ExactLayerClusterGraphIsForest wellFormed layer)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (rho : ℕ)
    (rankBound : ∀ cluster : data.ExactLayerCluster layer,
      data.exactLayerClusterRecollisionNumber wellFormed layer cluster ≤ (rho : ℤ))
    (tau : PositiveLayerWidth) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    ∃ removed : Finset data.incidence.Atom, ∃ B : ℝ,
      ((removed.card : ℤ) ≤ ∑ cluster : data.ExactLayerCluster layer,
        data.exactLayerClusterRecollisionNumber wellFormed layer cluster) ∧
      1 ≤ B ∧
      (∀ (d : ℕ) (velocity : data.incidence.Edge → Velocity d) (V : ℝ),
        0 ≤ V → (∀ edge : data.incidence.Edge, ‖velocity edge‖ ≤ V) →
        (∀ atom : data.incidence.Atom,
          ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
              ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
            ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
              ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2) →
        (∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .O → ∀ slot : Fin 2,
          velocity ((presentations atom).bottomEdgeAtSlot slot) =
            velocity ((presentations atom).topEdgeAtSlot slot)) →
        (∏ atom : data.incidence.Atom,
          (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
            velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
          (1 + 2 * V) ^ removed.card * B *
            Real.exp (c * (1 + 8 * (rho : ℝ)) *
              ((∑ edge ∈ data.incidence.bottomEndEdges.filter (fun edge =>
                  ∃ atom, data.incidence.EdgeAtAtomOnSide atom .bottom edge),
                ‖velocity edge‖ ^ (4 / 3 : ℝ)) +
                ∑ edge ∈ data.incidence.topEndEdges.filter (fun edge =>
                  ∃ atom, data.incidence.EdgeAtAtomOnSide atom .top edge),
                  ‖velocity edge‖ ^ (4 / 3 : ℝ)))) ∧
      ∀ (L K : ℝ), 1 ≤ L → 0 ≤ K →
        (data.incidence.atomCount : ℝ) ≤ L ^ K → (tau.1 : ℝ)⁻¹ ≤ L →
        ∀ omitted : Finset data.incidence.Atom,
          ENNReal.ofReal B *
              volume (ActualProjectedClockDomain.projectedDomain data.layers tau omitted) ≤
            ENNReal.ofReal ((c * (tau.1 : ℝ)) ^ data.incidence.atomCount *
              L ^ ((K + 1) * (omitted.card : ℝ))) := by
  let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
  have cOne : 1 ≤ c := by
    dsimp only [c]
    linarith [ActualAncestorWeightSummability.ancestorWeightConstant_nonneg]
  obtain ⟨removed, _cOnly, count, _oRetained, _budget, _outputWellFormed, _forest,
      _pieces, _cover, _disjoint, _geometry, B, _formula, bOne, velocityBound, clockBound⟩ :=
    ActualFeedbackCommonClockPrefactor.exists_feedback_common_prefactor
      data wellFormed layer singleLayer auxiliaryForest presentations rho rankBound tau
  refine ⟨removed, B, count, bOne, velocityBound, ?_⟩
  exact whole_projected_clock_bound_of_native data wellFormed removed tau B c cOne
    (fun L K oneLeL kNonnegative countBound inverseWidth =>
      (clockBound L K oneLeL kNonnegative countBound inverseWidth).1)

end

end Boltzmann.Molecule.ActualFeedbackWholeClock

module

public import Boltzmann.Estimates.ActualFeedbackWholeClock

/-!
# Pointwise native-to-whole feedback clock recombination

Locked paper, printed93, Proposition9.8 Part3, equation(9.99). This is the
actual split-deletion recombination at fixed real parameters L and K.
The native estimate may therefore come from the sizes of its individual
connected blocks; no bound on the total original atom count is imposed.

The original measure inequality and the retained/removed omission counts
are the proved literal split-deletion correspondences. The scalar proof
is unchanged: the removed, non-omitted coordinates contribute their
original layer boxes, while every removed omitted coordinate is paid for
by c*tau*L^(K+1) >= 1. The prefactor B, actual output and native bound are
the same throughout. No whole-clock conclusion or independence law is
assumed, and empty retained or omitted atom carriers are allowed.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualPointwiseWholeClock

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

/-- A proved native bound at the chosen L and K controls the whole
original projected domain, with no total-atom-count smallness premise. -/
theorem whole_projected_clock_bound_of_pointwise_native
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (removed : Finset data.incidence.Atom) (tau : PositiveLayerWidth)
    (B c : ℝ) (cOne : 1 ≤ c)
    (L K : ℝ) (oneLeL : 1 ≤ L) (kNonnegative : 0 ≤ K)
    (inverseWidth : (tau.1 : ℝ)⁻¹ ≤ L) :
    let selected := (Finset.univ : Finset data.incidence.Atom) \ removed
    let output := data.toyCutOutput wellFormed selected true
    (∀ native : Finset output.incidence.Atom,
      ENNReal.ofReal B *
          volume (ActualProjectedClockDomain.projectedDomain output.layers tau native) ≤
        ENNReal.ofReal ((c * (tau.1 : ℝ)) ^ selected.card *
          L ^ ((K + 1) * (native.card : ℝ)))) →
    ∀ omitted : Finset data.incidence.Atom,
      ENNReal.ofReal B *
          volume (ActualProjectedClockDomain.projectedDomain data.layers tau omitted) ≤
        ENNReal.ofReal ((c * (tau.1 : ℝ)) ^ data.incidence.atomCount *
          L ^ ((K + 1) * (omitted.card : ℝ))) := by
  let selected := (Finset.univ : Finset data.incidence.Atom) \ removed
  let output := data.toyCutOutput wellFormed selected true
  dsimp only
  intro nativeBound omitted
  let native := nativeOmitted data wellFormed selected omitted
  have tPositive : 0 < (tau.1 : ℝ) := by exact_mod_cast tau.2
  have cNonnegative : 0 ≤ c := zero_le_one.trans cOne
  have lPositive : 0 < L := zero_lt_one.trans_le oneLeL
  have scaleNonnegative : 0 ≤ c * (tau.1 : ℝ) := mul_nonneg cNonnegative tPositive.le
  have counts := ActualFeedbackWholeClock.splitDeletion_clock_counts
    data wellFormed removed omitted
  have totalCount : selected.card + removed.card = data.incidence.atomCount := by
    rw [← counts.1]
    exact counts.2.1
  have omittedCount : native.card + (removed ∩ omitted).card = omitted.card :=
    counts.2.2.2.1
  have removedCount : (removed \ omitted).card + (removed ∩ omitted).card = removed.card :=
    counts.2.2.2.2
  have split := ActualDeletionClockRecombination.volume_projectedDomain_le_splitDeletion_mul_removed_box
    data wellFormed removed omitted tau
  have estimate := nativeBound native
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

end

end Boltzmann.Molecule.ActualPointwiseWholeClock

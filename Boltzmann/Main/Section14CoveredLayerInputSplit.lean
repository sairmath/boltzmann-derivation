module

public import Boltzmann.Estimates.BlueprintActualCoveredNativeLayerRecursion

/-!
# The previous-layer input of the Section 14.3 class rates: solution plus remainder

Locked arXiv:2408.07818v3, Section 14.3 (printed pp. 175--177) and the induction
of Section 6 (Proposition 6.1 at the strictly earlier layers).

The class masses of layer `ell` integrate the covered factor `g_{ell-1}` of the
previous layer. Under the contextual hypotheses of the per-class rate heads it
splits as `g_{ell-1} = f + r`:
* `f` is the solution slice `(q t).toReal` at the previous grid time
  `t = (ell - 1) tau`, which lies in `[0, T]` by the horizon `L tau ≤ T`; the
  standing bound of Theorem 1 gives `Bol_beta(f) ≤ R`;
* `r = g_{ell-1} - f` is the previous layer's error, bounded by the strict
  induction hypothesis `ActualCoveredProposition61Before` at `ell`:
  `Bol_{beta_{ell-1}}(r) ≤ eps^{theta_{ell-1}}`.
Both are measurable (the solution is measurable on the time interval, the
covered factors are measurable before `ell`).

## What is proved

* `coveredLayerInput_split`: the split, with both bounds and measurability.

## Nonclaims

No class rate is proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Classical MeasureTheory
open Boltzmann.Kinetic Boltzmann.Estimates Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Section14ActualCompletePointwiseCoveredNativeRecursion
open Boltzmann.Estimates.BlueprintActualCoveredNativeLayerRecursion
open scoped ENNReal NNReal

noncomputable section

/-- **The previous-layer input split.** Under the horizon `L tau ≤ T`, an
admitted finite classical solution `q` with the standing bound
`Bol_beta(q t) ≤ R` on `[0, T]`, and the strict induction hypothesis at a
physical layer `ell ≥ 1`, the covered factor of layer `ell - 1` is the sum of
the measurable solution slice `f = (q t).toReal` at `t = (ell - 1) tau`, with
`Bol_beta(f) ≤ R`, and the measurable remainder `r = g_{ell-1} - f`, with
`Bol_{beta_{ell-1}}(r) ≤ eps^{theta_{ell-1}}`. -/
theorem coveredLayerInput_split {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ ell, 1 ≤ ell → ell ≤ p.L → 2 ≤ p.Lambda ell)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
    {T beta R : ℝ} {q : TimeDependentDensity d}
    (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f0 q)
    (standing : ∀ t ∈ paperSolutionTimeInterval T, BolNormBounded beta (q t) R)
    (ell : ℕ) (positive : 1 ≤ ell)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell) :
    ∃ f remainder : Boltzmann.PhasePoint d → ℝ, Measurable f ∧ Measurable remainder ∧
      (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite (ell - 1)).1 =
        (fun z => f z + remainder z) ∧
      bolNormReal beta f ≤ ENNReal.ofReal R ∧
      bolNormReal (Boltzmann.layerBeta p.L beta (ell - 1)) remainder ≤
        ENNReal.ofReal (p.epsilon ^ Boltzmann.layerTheta p.L d (ell - 1)) := by
  have earlier : ell - 1 < ell := by omega
  have timeEq : BlueprintNativeLayerRecursion.nativeGridTime p (ell - 1) =
      ((ell - 1 : ℕ) : ℝ) * (p.tau.1 : ℝ) := by
    unfold BlueprintNativeLayerRecursion.nativeGridTime
    rw [NNReal.coe_mul, NNReal.coe_natCast]
  have timeMem : BlueprintNativeLayerRecursion.nativeGridTime p (ell - 1) ∈
      paperSolutionTimeInterval T := by
    refine ⟨NNReal.coe_nonneg _, ?_⟩
    rw [timeEq]
    have layers : ((ell - 1 : ℕ) : ℝ) ≤ (p.L : ℝ) := by
      exact_mod_cast (Nat.sub_le ell 1).trans before.ell_le
    exact (mul_le_mul_of_nonneg_right layers (NNReal.coe_nonneg _)).trans horizon
  have sliceMeasurable := solution.measurable_on_interval _ timeMem
  refine ⟨fun z => (q (BlueprintNativeLayerRecursion.nativeGridTime p (ell - 1)) z).toReal,
    fun z => (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite (ell - 1)).1 z -
      (q (BlueprintNativeLayerRecursion.nativeGridTime p (ell - 1)) z).toReal,
    sliceMeasurable.ennreal_toReal,
    (before.measurable (ell - 1) earlier).sub sliceMeasurable.ennreal_toReal, ?_, ?_,
    before.bound (ell - 1) earlier⟩
  · funext z
    ring
  · refine le_trans ?_ (standing _ timeMem)
    unfold bolNormReal
    apply bolNorm_mono
    intro z
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le

end

end Boltzmann.Main

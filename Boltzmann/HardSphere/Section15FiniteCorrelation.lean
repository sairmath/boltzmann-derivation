module

public import Boltzmann.HardSphere.Section15SectorFinalTime
public import Boltzmann.HardSphere.Proposition512Equation538ConfigurationHeadTailFubini

/-!
# Finite literal correlation tails of the actual signed final-time error

Source: (4.17)--(4.18) and the first bad-mass estimate in (5.98).
The marginal uses the original ordered configuration append, the original
inverse tail factorial, and epsilon^(s*(d-1)). Actual E and ordered causal
densities come from finite AE layer dynamics, not the legacy Definition48
grand-canonical dynamics structure. Fubini derives all needed marginal
integrability. Subtraction of the genuine density tails is identified AE,
not pointwise. Only finite particle sums are asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open MeasureTheory
open scoped NNReal
noncomputable section

private instance configuration_sigmaFinite (d N : ℕ) :
    SigmaFinite (volume : Measure (Configuration d N)) := by
  change SigmaFinite (Measure.pi (fun _ : Fin N => (volume : Measure (PhasePoint d))))
  exact Measure.pi.sigmaFinite (fun _ : Fin N => (volume : Measure (PhasePoint d)))

private theorem density_append_integrable {d s n : ℕ}
    (density : Definition48IntegrableSectorDensity d (s + n)) :
    Integrable (fun parts : Configuration d s × Configuration d n =>
      density (Statistical.appendConfiguration parts.1 parts.2))
      ((volume : Measure (Configuration d s)).prod volume) := by
  have transported := ((measurePreserving_definition538ConfigurationHeadTailMeasurableEquiv
    d s n).symm.integrable_comp_emb
      (definition538ConfigurationHeadTailMeasurableEquiv d s n).symm.measurableEmbedding
      (g := density)).2 density.integrable
  simpa only [Function.comp_def, definition538ConfigurationHeadTailMeasurableEquiv_symm_apply,
    Statistical.configurationAppendEquiv_apply] using transported

private theorem density_tail_integrable {d s n : ℕ}
    (density : Definition48IntegrableSectorDensity d (s + n)) :
    Integrable (fun head : Configuration d s => ∫ tail : Configuration d n,
      density (Statistical.appendConfiguration head tail)) :=
  (density_append_integrable density).integral_prod_left

private theorem density_tail_integral_abs_le {d s n : ℕ}
    (density : Definition48IntegrableSectorDensity d (s + n)) :
    (∫ head : Configuration d s,
      |∫ tail : Configuration d n, density (Statistical.appendConfiguration head tail)|) ≤
      ∫ whole : Configuration d (s + n), |density whole| := by
  have bound : Integrable (fun head : Configuration d s =>
      ∫ tail : Configuration d n, |density (Statistical.appendConfiguration head tail)|) := by
    simpa only [Real.norm_eq_abs] using
      (density_append_integrable density).integral_norm_prod_left
  calc
    _ ≤ ∫ head : Configuration d s,
        ∫ tail : Configuration d n, |density (Statistical.appendConfiguration head tail)| := by
      apply integral_mono (density_tail_integrable density).abs bound
      intro head
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun tail : Configuration d n =>
          density (Statistical.appendConfiguration head tail))
    _ = _ := (definition538_integral_configuration_eq_head_tail_integral
      (fun whole => |density whole|) density.integrable.abs).symm

/-- Finite truncation of the original signed correlation normalization.
There is no particle factorial inside any supplied sector density. -/
def section15FiniteSignedCorrelation {d : ℕ} (epsilon : ℝ)
    (density : ∀ N : ℕ, Definition48IntegrableSectorDensity d N)
    (s : ℕ) (tails : Finset ℕ) (head : Configuration d s) : ℝ :=
  epsilon ^ (s * (d - 1)) * ∑ n ∈ tails, definition48InverseFactorialReal n *
    ∫ tail : Configuration d n, density (s + n) (Statistical.appendConfiguration head tail)

/-- The finite original correlation tail is genuinely integrable, derived
from the unchanged sector density bundle through the actual append map. -/
theorem section15FiniteSignedCorrelation_integrable {d : ℕ} (epsilon : ℝ)
    (density : ∀ N : ℕ, Definition48IntegrableSectorDensity d N)
    (s : ℕ) (tails : Finset ℕ) :
    Integrable (section15FiniteSignedCorrelation epsilon density s tails) :=
  (integrable_finsetSum tails fun n _ =>
    (density_tail_integrable (density (s + n))).const_mul
      (definition48InverseFactorialReal n)).const_mul _

/-- Fubini supplies integrable slices almost everywhere. Consequently the
literal finite difference of tails equals the tail of the density
difference AE, without a pointwise integrability or equality upgrade. -/
theorem section15FiniteSignedCorrelation_sub_ae {d : ℕ} (epsilon : ℝ)
    (first second : ∀ N : ℕ, Definition48IntegrableSectorDensity d N)
    (s : ℕ) (tails : Finset ℕ) :
    (fun head => section15FiniteSignedCorrelation epsilon first s tails head -
      section15FiniteSignedCorrelation epsilon second s tails head) =ᵐ[volume]
    section15FiniteSignedCorrelation epsilon
      (fun N => definition48DensitySub (first N) (second N)) s tails := by
  have firstSlices := ae_all_iff.mpr fun n : ℕ =>
    (density_append_integrable (first (s + n))).prod_right_ae
  have secondSlices := ae_all_iff.mpr fun n : ℕ =>
    (density_append_integrable (second (s + n))).prod_right_ae
  filter_upwards [firstSlices, secondSlices] with head firstAt secondAt
  simp only [section15FiniteSignedCorrelation, definition48DensitySub_apply,
    integral_sub (firstAt _) (secondAt _), mul_sub, Finset.sum_sub_distrib]

/-- Exact finite factorial-weighted L1 contraction of the tail marginal.
The original positive epsilon scale is retained outside the sector sum. -/
theorem section15FiniteSignedCorrelation_integral_abs_le {d : ℕ}
    {epsilon : ℝ} (positive : 0 < epsilon)
    (density : ∀ N : ℕ, Definition48IntegrableSectorDensity d N)
    (s : ℕ) (tails : Finset ℕ) :
    (∫ head, |section15FiniteSignedCorrelation epsilon density s tails head|) ≤
      epsilon ^ (s * (d - 1)) * ∑ n ∈ tails, definition48InverseFactorialReal n *
        ∫ whole : Configuration d (s + n), |density (s + n) whole| := by
  have scale : 0 ≤ epsilon ^ (s * (d - 1)) := pow_nonneg positive.le _
  have coefficient (n : ℕ) : 0 ≤ definition48InverseFactorialReal n := ENNReal.toReal_nonneg
  have term (n : ℕ) := (density_tail_integrable (density (s + n))).const_mul
    (definition48InverseFactorialReal n)
  have absTerm (n : ℕ) := (density_tail_integrable (density (s + n))).abs.const_mul
    (definition48InverseFactorialReal n)
  simp only [section15FiniteSignedCorrelation, abs_mul, abs_of_nonneg scale,
    integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ scale
  calc
    _ ≤ ∫ head : Configuration d s, ∑ n ∈ tails, definition48InverseFactorialReal n *
        |∫ tail : Configuration d n, density (s + n) (Statistical.appendConfiguration head tail)| := by
      apply integral_mono (integrable_finsetSum tails fun n _ => term n).abs
        (integrable_finsetSum tails fun n _ => absTerm n)
      intro head
      simpa only [abs_mul, abs_of_nonneg (coefficient _)] using
        Finset.abs_sum_le_sum_abs (fun n => definition48InverseFactorialReal n *
          ∫ tail : Configuration d n, density (s + n) (Statistical.appendConfiguration head tail)) tails
    _ = ∑ n ∈ tails, definition48InverseFactorialReal n *
        ∫ head : Configuration d s,
          |∫ tail : Configuration d n, density (s + n) (Statistical.appendConfiguration head tail)| := by
      rw [integral_finsetSum tails (fun n _ => absTerm n)]
      simp only [integral_const_mul]
    _ ≤ _ := Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
      (density_tail_integral_abs_le (density (s + n))) (coefficient n)

section Actual

variable {d : ℕ} {parameters : Definition48Parameters} (hd : 0 < d)
  (sector : ∀ N : ℕ, Section15FiniteAELayerDynamics d N parameters)
  (initial : ∀ N : ℕ, Definition48IntegrableSectorDensity d N)

/-- The actual signed final-time E minus ordered-causal error, integrated
over a finite set of literal correlation tails with the original 1/n!. -/
def section15ActualErrorCorrelationPartial (s : ℕ) (tails : Finset ℕ) :
    Configuration d s → ℝ :=
  section15FiniteSignedCorrelation parameters.epsilon
    (fun N => definition48DensitySub
      (section15ExtendedSectorTransport hd parameters.epsilon_positive
        (sector N).extended (sector N).extendedFinite parameters.finalTime (initial N))
      ((sector N).orderedDensity hd (initial N) parameters.terminalLayer)) s tails

/-- Integrability is constructed for the actual finite signed error. -/
theorem section15ActualErrorCorrelationPartial_integrable (s : ℕ) (tails : Finset ℕ) :
    Integrable (section15ActualErrorCorrelationPartial hd sector initial s tails) :=
  section15FiniteSignedCorrelation_integrable _ _ _ _

/-- The constructed error partial is AE the difference of the two actual
finite E and ordered-causal correlation tails, not an arbitrary error. -/
theorem section15ActualErrorCorrelationPartial_ae_difference (s : ℕ) (tails : Finset ℕ) :
    section15ActualErrorCorrelationPartial hd sector initial s tails =ᵐ[volume]
      fun head => section15FiniteSignedCorrelation parameters.epsilon
        (fun N => section15ExtendedSectorTransport hd parameters.epsilon_positive
          (sector N).extended (sector N).extendedFinite parameters.finalTime (initial N)) s tails head -
        section15FiniteSignedCorrelation parameters.epsilon
          (fun N => (sector N).orderedDensity hd (initial N) parameters.terminalLayer) s tails head :=
  (section15FiniteSignedCorrelation_sub_ae _ _ _ _ _).symm

/-- Actual finite tail integration of the proved sector bad-mass bound.
The exact coefficient 2, tail factorial and epsilon exponent are unchanged. -/
theorem section15ActualErrorCorrelationPartial_integral_abs_le_badMass
    (s : ℕ) (tails : Finset ℕ) :
    (∫ head, |section15ActualErrorCorrelationPartial hd sector initial s tails head|) ≤
      2 * parameters.epsilon ^ (s * (d - 1)) * ∑ n ∈ tails,
        definition48InverseFactorialReal n * ∑ i : Fin parameters.L,
          ∫ point in (sector (s + n)).layerBadDomain i,
            |(sector (s + n)).orderedDensity hd (initial (s + n))
              (definition48PreviousLayerOfFin i) point| := by
  have marginal := section15FiniteSignedCorrelation_integral_abs_le parameters.epsilon_positive
    (fun N => definition48DensitySub
      (section15ExtendedSectorTransport hd parameters.epsilon_positive
        (sector N).extended (sector N).extendedFinite parameters.finalTime (initial N))
      ((sector N).orderedDensity hd (initial N) parameters.terminalLayer)) s tails
  refine marginal.trans ?_
  calc
    _ ≤ parameters.epsilon ^ (s * (d - 1)) * ∑ n ∈ tails,
        definition48InverseFactorialReal n * (2 * ∑ i : Fin parameters.L,
          ∫ point in (sector (s + n)).layerBadDomain i,
            |(sector (s + n)).orderedDensity hd (initial (s + n))
              (definition48PreviousLayerOfFin i) point|) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg parameters.epsilon_positive.le _)
      exact Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
        ((sector (s + n)).finalTimeExtended_sub_ordered_integral_abs_le_badMass hd (initial (s + n)))
        ENNReal.toReal_nonneg
    _ = _ := by
      rw [Finset.mul_sum (s := tails), Finset.mul_sum (s := tails)]
      apply Finset.sum_congr rfl
      intro n _
      ring

/-- The same genuine bad-mass estimate stated directly for the difference
of actual finite E and causal correlation tails. -/
theorem section15ActualCorrelationPartial_difference_integral_abs_le_badMass
    (s : ℕ) (tails : Finset ℕ) :
    (∫ head : Configuration d s,
      |section15FiniteSignedCorrelation parameters.epsilon
          (fun N => section15ExtendedSectorTransport hd parameters.epsilon_positive
            (sector N).extended (sector N).extendedFinite parameters.finalTime (initial N)) s tails head -
        section15FiniteSignedCorrelation parameters.epsilon
          (fun N => (sector N).orderedDensity hd (initial N) parameters.terminalLayer) s tails head|) ≤
      2 * parameters.epsilon ^ (s * (d - 1)) * ∑ n ∈ tails,
        definition48InverseFactorialReal n * ∑ i : Fin parameters.L,
          ∫ point in (sector (s + n)).layerBadDomain i,
            |(sector (s + n)).orderedDensity hd (initial (s + n))
              (definition48PreviousLayerOfFin i) point| := by
  rw [← integral_congr_ae
    ((section15ActualErrorCorrelationPartial_ae_difference hd sector initial s tails).mono
      fun _ equal => congrArg abs equal)]
  exact section15ActualErrorCorrelationPartial_integral_abs_le_badMass hd sector initial s tails

/-- Separate finite grand-canonical sector normalization uses 1/N!,
not the correlation tail coefficient 1/n!, and keeps it outside rho_N. -/
theorem section15ActualFinalSectorError_finiteGrandCanonical_le_badMass (sectors : Finset ℕ) :
    (∑ N ∈ sectors, definition48InverseFactorialReal N * ∫ point : Configuration d N,
      |section15ExtendedSectorTransport hd parameters.epsilon_positive
        (sector N).extended (sector N).extendedFinite parameters.finalTime (initial N) point -
        (sector N).orderedDensity hd (initial N) parameters.terminalLayer point|) ≤
      2 * ∑ N ∈ sectors, definition48InverseFactorialReal N * ∑ i : Fin parameters.L,
        ∫ point in (sector N).layerBadDomain i,
          |(sector N).orderedDensity hd (initial N) (definition48PreviousLayerOfFin i) point| := by
  calc
    _ ≤ ∑ N ∈ sectors, definition48InverseFactorialReal N * (2 * ∑ i : Fin parameters.L,
        ∫ point in (sector N).layerBadDomain i,
          |(sector N).orderedDensity hd (initial N) (definition48PreviousLayerOfFin i) point|) :=
      Finset.sum_le_sum fun N _ => mul_le_mul_of_nonneg_left
        ((sector N).finalTimeExtended_sub_ordered_integral_abs_le_badMass hd (initial N))
        ENNReal.toReal_nonneg
    _ = _ := by
      rw [Finset.mul_sum (s := sectors)]
      apply Finset.sum_congr rfl
      intro N _
      ring

end Actual
end
end Boltzmann.HardSphere



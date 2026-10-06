module

public import Boltzmann.Estimates.MaxwellianDensity
public import Boltzmann.Estimates.PageSixtyTwo
public import Boltzmann.Estimates.Proposition325CommonLayerErrorIteration
public import Boltzmann.Estimates.Proposition325ExactRootFiberMainEstimateContextBoundary
public import Boltzmann.Estimates.Proposition325RepresentationNeutralMainEstimates
public import Boltzmann.Estimates.TensorDifference
public import Boltzmann.Molecule.CumulantFormula
public import Boltzmann.Molecule.Proposition325RepresentationNeutralConsumerView

/-!
# Common-context inputs consumed on page 62

This module proves the representation-neutral forms of Steps 1--4 on printed
page 62.  Their hypotheses are the common-context versions of Proposition 6.1,
Proposition 6.2, and Proposition 6.3 on printed page 61, together with the
Proposition-3.25 identities consumed by those steps.  The statements preserve
the paper's configuration carriers, layer and particle ranges, normalizations,
and powers.

Source map:

* Step 1 combines equation (3.14) with equation (6.5), for
  `1 <= s <= A_L`.
* Step 2 iterates equation (3.19) and substitutes equation (6.4), retaining
  every `Finset.Icc` range and cap condition.  Equation (3.19), printed on
  page 34, has exponent `-2 * (d - 1) * Lambda_ell^2 * A_ell`; the displayed
  product on page 62 omits the factor `2`.  For `0 < epsilon < 1` the direct
  equation-(3.19) factor is larger, so this module retains the factor `2` and
  does not claim the stronger page-62 display.
* Step 3 uses equation (6.1) and an explicit common-context `L1` remainder
  premise with the closed-radius-sqrt(d)-ball volume, Gaussian mass, and equation-(6.2)
  epsilon power.  The author-corrected Euclidean radius `sqrt(d)` gives
  lattice coverage in every dimension.  The common remainder-boundary module
  derives this premise from equation (6.2) using that coverage; this consumer
  retains the resulting `L1` premise explicitly.
* Step 4 combines equation (3.15), the empty-cumulant normalization, equation
  (6.3), and explicit measurability and one-particle mass hypotheses.  Its sum
  is exactly over nonempty paper-label subsets, with exponent
  `base + (Cstar 14)^{-1} * |H|` and the complement-cardinality mass power.

The words "negligible" used for Steps 2 and 4 on page 62 are not supplied
there with a quantitative threshold or rate, so this module proves only the
displayed quantitative inequalities.  It proves no Step 5, final assembly,
Proposition 5.18, or main theorem; constructs no standalone inhabitant from a
common context alone; supplies no layer iteration or negligibility rate beyond
the stated premises; and provides no view-to-Formulae, exact-to-legacy, or
aggregate-to-termwise implication.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open MeasureTheory Boltzmann.Molecule
open scoped ENNReal BigOperators

noncomputable section

variable {d : ℕ}

/-! ## Step 1 -/

/-- The final-time truncation gap on the common context. -/
def commonCorrelationTruncationGap (ctx : MainEstimateCommonContext d)
    (s : ℕ) : ℝ≥0∞ :=
  paperConfigurationL1Norm fun z ↦
    ctx.data.correlation s ctx.parameters.finalTime z -
      ctx.data.truncatedCorrelation s ctx.parameters.finalTime z

/-- Step 1 consumes only equation (3.14) and Proposition 6.3. -/
private theorem commonCorrelationTruncationGap_le
    {ctx : MainEstimateCommonContext d} {s : ℕ}
    (h314 : Proposition325Equation314 ctx.data)
    (h63 : CommonProposition63Bounds ctx) (hs1 : 1 ≤ s)
    (hsA : s ≤ ctx.parameters.A ctx.layerCount) :
    commonCorrelationTruncationGap ctx s ≤
      ENNReal.ofReal
        (ctx.parameters.epsilon ^ mainEstimateBaseExponent d) := by
  have hpt : ∀ z : PaperConfiguration d s,
      ctx.data.correlation s ctx.parameters.finalTime z -
          ctx.data.truncatedCorrelation s ctx.parameters.finalTime z =
        ctx.data.truncationError s z := by
    intro z
    rw [h314 s hs1 hsA z]
    ring
  have heq : commonCorrelationTruncationGap ctx s =
      paperConfigurationL1Norm (ctx.data.truncationError s) := by
    unfold commonCorrelationTruncationGap
    simp only [hpt]
  rw [heq]
  exact h63 s hs1 hsA

/-! ## Step 2 -/

/-- Step 2 with equation (6.4) substituted, on the common context. -/
private theorem commonLayerErrorNorm_le_sum_tau
    {ctx : MainEstimateCommonContext d} {s : ℕ}
    (hmeas : ∀ ell : ℕ, AEMeasurable (fun z : PaperConfiguration d s ↦
      ENNReal.ofReal
        |ctx.data.errorOne s (ctx.parameters.layerTime ell) z|) volume)
    (formulae : Proposition325RepresentationNeutralConsumerView ctx.data)
    (h61 : CommonProposition61Bounds ctx)
    (h62 : CommonProposition62Bounds ctx)
    (hs1 : 1 ≤ s)
    (hsA : ∀ ell : ℕ, ell ≤ ctx.layerCount →
      s ≤ ctx.parameters.A ell)
    (hs0 : s ≤ ctx.parameters.A 0)
    {ell : ℕ} (hL : ell ≤ ctx.layerCount) :
    commonLayerErrorNorm ctx s ell ≤
      ∑ k ∈ Finset.Icc 1 ell,
        ENNReal.ofReal
            (((ctx.parameters.tau.1 : NNReal) : ℝ) ^
              ((ctx.parameters.Lambda k : ℝ) / 10)) *
          ∏ j ∈ Finset.Icc (k + 1) ell, commonLayerFactor ctx j := by
  refine (commonLayerErrorNorm_le_sum hmeas
    formulae.initialTotalErrorZero
    formulae.positiveLayerTotalErrorSplit formulae.equation319
    hs1 hsA hs0 hL).trans ?_
  refine Finset.sum_le_sum fun k hk ↦ ?_
  obtain ⟨hk1, hkl⟩ := Finset.mem_Icc.mp hk
  have hkL : k ≤ ctx.layerCount := hkl.trans hL
  have hbound :=
    (CommonProposition62Bounds.of_proposition61 h61 h62 hk1 hkL).2
      s hs1 (hsA k hkL)
  gcongr
  exact hbound

/-! ## The neutral bundle feeds both exact quantitative steps -/

theorem RepresentationNeutralMainEstimates.stepOne
    {ctx : MainEstimateCommonContext d}
    (estimates : RepresentationNeutralMainEstimates ctx) {s : ℕ}
    (hs1 : 1 ≤ s) (hsA : s ≤ ctx.parameters.A ctx.layerCount) :
    commonCorrelationTruncationGap ctx s ≤
      ENNReal.ofReal
        (ctx.parameters.epsilon ^ mainEstimateBaseExponent d) :=
  commonCorrelationTruncationGap_le estimates.proposition325.equation314
    estimates.proposition63 hs1 hsA

theorem RepresentationNeutralMainEstimates.stepTwo
    {ctx : MainEstimateCommonContext d}
    (estimates : RepresentationNeutralMainEstimates ctx) {s : ℕ}
    (hmeas : ∀ ell : ℕ, AEMeasurable (fun z : PaperConfiguration d s ↦
      ENNReal.ofReal
        |ctx.data.errorOne s (ctx.parameters.layerTime ell) z|) volume)
    (hs1 : 1 ≤ s)
    (hsA : ∀ ell : ℕ, ell ≤ ctx.layerCount →
      s ≤ ctx.parameters.A ell)
    (hs0 : s ≤ ctx.parameters.A 0)
    {ell : ℕ} (hL : ell ≤ ctx.layerCount) :
    commonLayerErrorNorm ctx s ell ≤
      ∑ k ∈ Finset.Icc 1 ell,
        ENNReal.ofReal
            (((ctx.parameters.tau.1 : NNReal) : ℝ) ^
              ((ctx.parameters.Lambda k : ℝ) / 10)) *
          ∏ j ∈ Finset.Icc (k + 1) ell, commonLayerFactor ctx j :=
  commonLayerErrorNorm_le_sum_tau hmeas estimates.proposition325
    estimates.proposition61 estimates.proposition62 hs1 hsA hs0 hL

/-! ## Step 3 -/

/-- The canonical equation-(6.1) remainder makes the all-dimensional `L1`
premise a bound on the approximation/solution difference. -/
private theorem commonLintegral_abs_fA_sub_solution_le_of_remainderL1
    {ctx : MainEstimateCommonContext d} {ell : ℕ}
    (_h61 : CommonProposition61At ctx ell)
    (hremainder :
      (∫⁻ z : Boltzmann.PhasePoint d,
          ENNReal.ofReal
            |ctx.proposition61Remainder ell z| ∂volume) ≤
        volume (Metric.closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
          (gaussianMass (ctx.weight ell) d *
            ENNReal.ofReal
              (ctx.parameters.epsilon ^ ctx.exponent ell))) :
    (∫⁻ z : Boltzmann.PhasePoint d,
        ENNReal.ofReal
          |ctx.data.fA (ctx.parameters.layerTime ell) z -
            (ctx.solution (ctx.time ell) z).toReal| ∂volume) ≤
      volume (Metric.closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
        (gaussianMass (ctx.weight ell) d *
          ENNReal.ofReal
            (ctx.parameters.epsilon ^ ctx.exponent ell)) := by
  have hpt : ∀ z : Boltzmann.PhasePoint d,
      ctx.data.fA (ctx.parameters.layerTime ell) z -
          (ctx.solution (ctx.time ell) z).toReal =
        ctx.proposition61Remainder ell z := by
    intro z
    rfl
  simp only [hpt]
  exact hremainder

/-- The zero-based tensor-power form of quantitative Step 3. -/
private theorem commonTensorPowerGap_le_of_remainderL1
    {ctx : MainEstimateCommonContext d} {ell s : ℕ}
    (h61 : CommonProposition61At ctx ell)
    (hremainder :
      (∫⁻ z : Boltzmann.PhasePoint d,
          ENNReal.ofReal
            |ctx.proposition61Remainder ell z| ∂volume) ≤
        volume (Metric.closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
          (gaussianMass (ctx.weight ell) d *
            ENNReal.ofReal
              (ctx.parameters.epsilon ^ ctx.exponent ell)))
    (hmeasFA : Measurable (ctx.data.fA (ctx.parameters.layerTime ell)))
    (hmeasSolReal : Measurable fun z : Boltzmann.PhasePoint d ↦
      (ctx.solution (ctx.time ell) z).toReal)
    {M : ℝ≥0∞}
    (hfAM : (∫⁻ z : Boltzmann.PhasePoint d,
      ENNReal.ofReal
        |ctx.data.fA (ctx.parameters.layerTime ell) z| ∂volume) ≤ M)
    (hsolM : (∫⁻ z : Boltzmann.PhasePoint d,
      ENNReal.ofReal
        |(ctx.solution (ctx.time ell) z).toReal| ∂volume) ≤ M) :
    (∫⁻ z : Boltzmann.Configuration d (s + 1),
        ENNReal.ofReal
          |(∏ p, ctx.data.fA (ctx.parameters.layerTime ell) (z p)) -
            ∏ p, (ctx.solution (ctx.time ell) (z p)).toReal| ∂volume) ≤
      (s + 1 : ℕ) * M ^ s *
        (volume (Metric.closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
          (gaussianMass (ctx.weight ell) d *
            ENNReal.ofReal
              (ctx.parameters.epsilon ^ ctx.exponent ell))) := by
  refine (lintegral_prod_sub_le hmeasFA hmeasSolReal hfAM hsolM s).trans ?_
  gcongr
  exact commonLintegral_abs_fA_sub_solution_le_of_remainderL1 h61 hremainder

/-- The paper-label form of Step 3, with the exact coefficient
`s * M^(s-1)`. -/
private theorem commonPaperConfigurationTensorPowerGap_le_of_remainderL1
    {ctx : MainEstimateCommonContext d} {ell s : ℕ} (hs : 1 ≤ s)
    (h61 : CommonProposition61At ctx ell)
    (hremainder :
      (∫⁻ z : Boltzmann.PhasePoint d,
          ENNReal.ofReal
            |ctx.proposition61Remainder ell z| ∂volume) ≤
        volume (Metric.closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
          (gaussianMass (ctx.weight ell) d *
            ENNReal.ofReal
              (ctx.parameters.epsilon ^ ctx.exponent ell)))
    (hmeasFA : Measurable (ctx.data.fA (ctx.parameters.layerTime ell)))
    (hmeasSolReal : Measurable fun z : Boltzmann.PhasePoint d ↦
      (ctx.solution (ctx.time ell) z).toReal)
    {M : ℝ≥0∞}
    (hfAM : (∫⁻ z : Boltzmann.PhasePoint d,
      ENNReal.ofReal
        |ctx.data.fA (ctx.parameters.layerTime ell) z| ∂volume) ≤ M)
    (hsolM : (∫⁻ z : Boltzmann.PhasePoint d,
      ENNReal.ofReal
        |(ctx.solution (ctx.time ell) z).toReal| ∂volume) ≤ M) :
    paperConfigurationL1Norm
        (fun z : PaperConfiguration d s ↦
          oneParticleTensorComplement
              (ctx.data.fA (ctx.parameters.layerTime ell)) ∅ z -
            oneParticleTensorComplement
              (fun w ↦ (ctx.solution (ctx.time ell) w).toReal) ∅ z) ≤
      (s : ℕ) * M ^ (s - 1) *
        (volume (Metric.closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
          (gaussianMass (ctx.weight ell) d *
            ENNReal.ofReal
              (ctx.parameters.epsilon ^ ctx.exponent ell))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  rw [paperConfigurationL1Norm_emptyTensor_sub_emptyTensor_eq_configuration]
  simpa [Nat.succ_eq_add_one] using
    (commonTensorPowerGap_le_of_remainderL1
      (ctx := ctx) (ell := ell) (s := n) h61 hremainder
      hmeasFA hmeasSolReal hfAM hsolM)

/-- The neutral bundle supplies the equation-(6.1) identity to exact
quantitative Step 3; its `L1` remainder boundary remains explicit. -/
theorem RepresentationNeutralMainEstimates.stepThree
    {ctx : MainEstimateCommonContext d}
    (estimates : RepresentationNeutralMainEstimates ctx) {ell s : ℕ}
    (hell : ell ≤ ctx.layerCount) (hs : 1 ≤ s)
    (hremainder :
      (∫⁻ z : Boltzmann.PhasePoint d,
          ENNReal.ofReal
            |ctx.proposition61Remainder ell z| ∂volume) ≤
        volume (Metric.closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
          (gaussianMass (ctx.weight ell) d *
            ENNReal.ofReal
              (ctx.parameters.epsilon ^ ctx.exponent ell)))
    (hmeasFA : Measurable (ctx.data.fA (ctx.parameters.layerTime ell)))
    (hmeasSolReal : Measurable fun z : Boltzmann.PhasePoint d ↦
      (ctx.solution (ctx.time ell) z).toReal)
    {M : ℝ≥0∞}
    (hfAM : (∫⁻ z : Boltzmann.PhasePoint d,
      ENNReal.ofReal
        |ctx.data.fA (ctx.parameters.layerTime ell) z| ∂volume) ≤ M)
    (hsolM : (∫⁻ z : Boltzmann.PhasePoint d,
      ENNReal.ofReal
        |(ctx.solution (ctx.time ell) z).toReal| ∂volume) ≤ M) :
    paperConfigurationL1Norm
        (fun z : PaperConfiguration d s ↦
          oneParticleTensorComplement
              (ctx.data.fA (ctx.parameters.layerTime ell)) ∅ z -
            oneParticleTensorComplement
              (fun w ↦ (ctx.solution (ctx.time ell) w).toReal) ∅ z) ≤
      (s : ℕ) * M ^ (s - 1) *
        (volume (Metric.closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
          (gaussianMass (ctx.weight ell) d *
            ENNReal.ofReal
              (ctx.parameters.epsilon ^ ctx.exponent ell))) :=
  commonPaperConfigurationTensorPowerGap_le_of_remainderL1 hs
    (estimates.proposition61 ell hell) hremainder
    hmeasFA hmeasSolReal hfAM hsolM

/-! ## Step 4 -/

private def commonEmptyPaperLabelSubset (s : ℕ) : PaperLabelSubset s :=
  ⟨∅, by simp [paperParticleLabelSet]⟩

@[simp] private theorem commonEmptyPaperLabelSubset_val (s : ℕ) :
    (commonEmptyPaperLabelSubset s).1 = ∅ := rfl

private theorem commonPaperLabelSubset_ne_empty_iff_nonempty
    {s : ℕ} (H : PaperLabelSubset s) :
    H ≠ commonEmptyPaperLabelSubset s ↔ H.1.Nonempty := by
  constructor
  · intro hne
    rw [Finset.nonempty_iff_ne_empty]
    intro hval
    apply hne
    apply Subtype.ext
    simpa using hval
  · intro hnonempty hEq
    apply (Finset.nonempty_iff_ne_empty.mp hnonempty)
    simpa using congrArg Subtype.val hEq

private theorem commonErase_emptyPaperLabelSubset_eq_filter_nonempty
    (s : ℕ) :
    Finset.univ.erase (commonEmptyPaperLabelSubset s) =
      Finset.univ.filter (fun H : PaperLabelSubset s ↦ H.1.Nonempty) := by
  ext H
  simp only [Finset.mem_erase, Finset.mem_univ, and_true,
    Finset.mem_filter, true_and,
    commonPaperLabelSubset_ne_empty_iff_nonempty]

private theorem
    commonTruncatedCorrelation_sub_emptyTensor_eq_nonemptyCumulantSum_add_totalError
    {ctx : MainEstimateCommonContext d}
    (ell : CumulantLayerIndex ctx.parameters.L) {s : ℕ}
    (h315 : Proposition325Equation315 ctx.data)
    (hEmpty : Proposition325EmptyCumulant ctx.data)
    (hs1 : 1 ≤ s) (hsA : s ≤ ctx.parameters.A ell.1)
    (z : PaperConfiguration d s) :
    ctx.data.truncatedCorrelation s (ctx.parameters.layerTime ell.1) z -
        oneParticleTensorComplement
          (ctx.data.fA (ctx.parameters.layerTime ell.1)) ∅ z =
      (∑ H ∈ Finset.univ.erase (commonEmptyPaperLabelSubset s),
        oneParticleTensorComplement
            (ctx.data.fA (ctx.parameters.layerTime ell.1)) H.1 z *
          ctx.data.cumulant H.1 (ctx.parameters.layerTime ell.1)
            (restrictPaperConfiguration H z)) +
        ctx.data.totalError s (ctx.parameters.layerTime ell.1) z := by
  let term : PaperLabelSubset s → ℝ := fun H ↦
    oneParticleTensorComplement
        (ctx.data.fA (ctx.parameters.layerTime ell.1)) H.1 z *
      ctx.data.cumulant H.1 (ctx.parameters.layerTime ell.1)
        (restrictPaperConfiguration H z)
  have hsum : (∑ H : PaperLabelSubset s, term H) =
      (∑ H ∈ Finset.univ.erase (commonEmptyPaperLabelSubset s), term H) +
        term (commonEmptyPaperLabelSubset s) := by
    exact (Finset.sum_erase_add _ _ (Finset.mem_univ _)).symm
  have hemptyTerm : term (commonEmptyPaperLabelSubset s) =
      oneParticleTensorComplement
        (ctx.data.fA (ctx.parameters.layerTime ell.1)) ∅ z := by
    unfold term
    change oneParticleTensorComplement
          (ctx.data.fA (ctx.parameters.layerTime ell.1)) ∅ z *
        ctx.data.cumulant ∅ (ctx.parameters.layerTime ell.1)
          (restrictPaperConfiguration (commonEmptyPaperLabelSubset s) z) =
      oneParticleTensorComplement
        (ctx.data.fA (ctx.parameters.layerTime ell.1)) ∅ z
    rw [show ctx.data.cumulant ∅ (ctx.parameters.layerTime ell.1)
        (restrictPaperConfiguration (commonEmptyPaperLabelSubset s) z) = 1 by
      exact hEmpty ell
        (restrictPaperConfiguration (commonEmptyPaperLabelSubset s) z)]
    simp
  rw [h315 ell s hs1 hsA z]
  change (∑ H : PaperLabelSubset s, term H) +
      ctx.data.totalError s (ctx.parameters.layerTime ell.1) z -
        oneParticleTensorComplement
          (ctx.data.fA (ctx.parameters.layerTime ell.1)) ∅ z = _
  rw [hsum, hemptyTerm]
  ring

/-- The exact structural Step-4 inequality on the common context. -/
private theorem commonTruncatedCorrelationApproximationTensorGap_le
    {ctx : MainEstimateCommonContext d}
    (ell : CumulantLayerIndex ctx.parameters.L) {s : ℕ}
    (h315 : Proposition325Equation315 ctx.data)
    (hEmpty : Proposition325EmptyCumulant ctx.data)
    (hs1 : 1 ≤ s) (hsA : s ≤ ctx.parameters.A ell.1)
    (hfA : Measurable (ctx.data.fA (ctx.parameters.layerTime ell.1)))
    (hE : ∀ H : PaperLabelSubset s, H.1.Nonempty →
      Measurable (ctx.data.cumulant H.1
        (ctx.parameters.layerTime ell.1))) :
    paperConfigurationL1Norm (fun z : PaperConfiguration d s ↦
        ctx.data.truncatedCorrelation s (ctx.parameters.layerTime ell.1) z -
          oneParticleTensorComplement
            (ctx.data.fA (ctx.parameters.layerTime ell.1)) ∅ z) ≤
      (∑ H ∈ Finset.univ.filter
          (fun H : PaperLabelSubset s ↦ H.1.Nonempty),
        labelConfigurationL1Norm
            (ctx.data.cumulant H.1 (ctx.parameters.layerTime ell.1)) *
          (∫⁻ w : Boltzmann.PhasePoint d,
            ENNReal.ofReal
              |ctx.data.fA (ctx.parameters.layerTime ell.1) w| ∂volume) ^
            Fintype.card
              {label : PaperParticleLabel s // label.1 ∉ H.1}) +
        commonLayerErrorNorm ctx s ell.1 := by
  classical
  let t : Finset (PaperLabelSubset s) :=
    Finset.univ.erase (commonEmptyPaperLabelSubset s)
  let g : PaperLabelSubset s → PaperConfiguration d s → ℝ := fun H z ↦
    oneParticleTensorComplement
        (ctx.data.fA (ctx.parameters.layerTime ell.1)) H.1 z *
      ctx.data.cumulant H.1 (ctx.parameters.layerTime ell.1)
        (restrictPaperConfiguration H z)
  have ht_nonempty {H : PaperLabelSubset s} (hHt : H ∈ t) :
      H.1.Nonempty := by
    change H ∈ Finset.univ.erase (commonEmptyPaperLabelSubset s) at hHt
    apply (commonPaperLabelSubset_ne_empty_iff_nonempty H).mp
    exact (Finset.mem_erase.mp hHt).1
  have hg : ∀ H, H ∈ t → Measurable (g H) := by
    intro H hHt
    exact (measurable_oneParticleTensorComplement hfA H.1).mul
      ((hE H (ht_nonempty hHt)).comp
        (measurable_restrictPaperConfiguration H))
  have hsumMeas : Measurable fun z : PaperConfiguration d s ↦
      ∑ H ∈ t, g H z := by
    exact Finset.measurable_sum _ fun H hHt ↦ hg H hHt
  have hpoint : ∀ z : PaperConfiguration d s,
      ctx.data.truncatedCorrelation s (ctx.parameters.layerTime ell.1) z -
          oneParticleTensorComplement
            (ctx.data.fA (ctx.parameters.layerTime ell.1)) ∅ z =
        (∑ H ∈ t, g H z) +
          ctx.data.totalError s (ctx.parameters.layerTime ell.1) z := by
    intro z
    simpa [t, g] using
      commonTruncatedCorrelation_sub_emptyTensor_eq_nonemptyCumulantSum_add_totalError
        ell h315 hEmpty hs1 hsA z
  have hsumBound :
      (∫⁻ z : PaperConfiguration d s,
          ENNReal.ofReal |∑ H ∈ t, g H z| ∂volume) ≤
        ∑ H ∈ t,
          labelConfigurationL1Norm
              (ctx.data.cumulant H.1 (ctx.parameters.layerTime ell.1)) *
            (∫⁻ w : Boltzmann.PhasePoint d,
              ENNReal.ofReal
                |ctx.data.fA (ctx.parameters.layerTime ell.1) w| ∂volume) ^
              Fintype.card
                {label : PaperParticleLabel s // label.1 ∉ H.1} := by
    refine (lintegral_ofReal_abs_sum_le t g fun H hHt ↦ hg H hHt).trans_eq ?_
    exact Finset.sum_congr rfl fun H hHt ↦
      lintegral_cumulantTerm_eq H hfA (hE H (ht_nonempty hHt))
  unfold paperConfigurationL1Norm
  simp only [hpoint]
  calc
    (∫⁻ z : PaperConfiguration d s,
        ENNReal.ofReal
          |(∑ H ∈ t, g H z) +
            ctx.data.totalError s (ctx.parameters.layerTime ell.1) z| ∂volume)
        ≤ ∫⁻ z : PaperConfiguration d s,
            (ENNReal.ofReal |∑ H ∈ t, g H z| +
              ENNReal.ofReal
                |ctx.data.totalError s
                  (ctx.parameters.layerTime ell.1) z|) ∂volume := by
          refine lintegral_mono fun z ↦ ?_
          rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)
    _ = (∫⁻ z : PaperConfiguration d s,
          ENNReal.ofReal |∑ H ∈ t, g H z| ∂volume) +
        ∫⁻ z : PaperConfiguration d s,
          ENNReal.ofReal
            |ctx.data.totalError s
              (ctx.parameters.layerTime ell.1) z| ∂volume :=
      lintegral_add_left' hsumMeas.abs.ennreal_ofReal.aemeasurable _
    _ ≤ (∑ H ∈ t,
          labelConfigurationL1Norm
              (ctx.data.cumulant H.1 (ctx.parameters.layerTime ell.1)) *
            (∫⁻ w : Boltzmann.PhasePoint d,
              ENNReal.ofReal
                |ctx.data.fA (ctx.parameters.layerTime ell.1) w| ∂volume) ^
              Fintype.card
                {label : PaperParticleLabel s // label.1 ∉ H.1}) +
          commonLayerErrorNorm ctx s ell.1 := by
      exact add_le_add hsumBound le_rfl
    _ = _ := by
      rw [show t = Finset.univ.filter
          (fun H : PaperLabelSubset s ↦ H.1.Nonempty) by
        simpa [t] using
          commonErase_emptyPaperLabelSubset_eq_filter_nonempty s]

/-- The neutral bundle supplies equation (3.15), the empty-cumulant
normalization, and equation (6.3) to quantitative Step 4. -/
theorem RepresentationNeutralMainEstimates.stepFour
    {ctx : MainEstimateCommonContext d}
    (estimates : RepresentationNeutralMainEstimates ctx)
    (ell : CumulantLayerIndex ctx.parameters.L) (hell1 : 1 ≤ ell.1)
    {s : ℕ} (hs1 : 1 ≤ s) (hsA : s ≤ ctx.parameters.A ell.1)
    (hfA : Measurable (ctx.data.fA (ctx.parameters.layerTime ell.1)))
    (hE : ∀ H : PaperLabelSubset s, H.1.Nonempty →
      Measurable (ctx.data.cumulant H.1
        (ctx.parameters.layerTime ell.1)))
    {M : ℝ≥0∞}
    (hfAM : (∫⁻ w : Boltzmann.PhasePoint d,
      ENNReal.ofReal
        |ctx.data.fA (ctx.parameters.layerTime ell.1) w| ∂volume) ≤ M) :
    paperConfigurationL1Norm (fun z : PaperConfiguration d s ↦
        ctx.data.truncatedCorrelation s (ctx.parameters.layerTime ell.1) z -
          oneParticleTensorComplement
            (ctx.data.fA (ctx.parameters.layerTime ell.1)) ∅ z) ≤
      (∑ H ∈ Finset.univ.filter
          (fun H : PaperLabelSubset s ↦ H.1.Nonempty),
        ENNReal.ofReal
            (ctx.parameters.epsilon ^
              (mainEstimateBaseExponent d +
                (ctx.Cstar 14)⁻¹ * (H.1.card : ℝ))) *
          M ^ Fintype.card
            {label : PaperParticleLabel s // label.1 ∉ H.1}) +
        commonLayerErrorNorm ctx s ell.1 := by
  refine (commonTruncatedCorrelationApproximationTensorGap_le ell
    estimates.proposition325.equation315
    estimates.proposition325.emptyCumulant hs1 hsA hfA hE).trans ?_
  refine add_le_add (Finset.sum_le_sum fun H hH ↦ ?_) le_rfl
  have hnonempty : H.1.Nonempty := (Finset.mem_filter.mp hH).2
  have hellL : ell.1 ≤ ctx.layerCount := (Finset.mem_Icc.mp ell.2).2
  have hcumulant := estimates.cumulantBound hell1 hellL H.1 hnonempty
  exact mul_le_mul' hcumulant (pow_le_pow_left' hfAM _)

end

end Boltzmann.Estimates

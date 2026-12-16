module

public import Boltzmann.Main.Proposition518Equation579H0RestrictedTensorMoleculeSpatialDensityLogRangeThreshold

/-!
# Canonical-`H0` equation-(3.16) tensor specialization toward equation (5.82)

## Source map

Proposition 3.25, equation (3.16) on printed page 34, identifies
`f^A(0)` with the real initial one-particle density.  Equation (5.79) on
printed page 55 writes the retained tensor with an unsubscripted carrier
`H`, while equation (5.82) on printed page 56 explicitly displays the
carrier `H0`.  This module makes the latter choice visible in Lean by
specializing the independent tensor carrier to `H = H0`; it does not infer
that equality from the Penrose support condition `H1 union p(L2) = H0`.

The first public definition is the literal real `f^A(0)` product on `H0`.
Under the supplied `Proposition325Equation316`, the exact bridge theorem
rewrites the native initial-density product transported by `ENNReal.toReal`
to that real tensor.  The equality uses the same dependency record and is
pointwise on a local `H0` configuration.  If `H0` is empty, both sides are
the literal empty product `1`; no nonemptiness premise is imposed.

The final theorem specializes the committed source-facing
spatial-density/log-range molecule threshold to `H = H0` and applies the
exact tensor bridge.  For fixed `d`, `L`, and finite spatial-density constant
`rho`, one positive epsilon threshold works for every later compatible
parameter record, dependency record, equation-(3.16) realization,
logarithmic-range particle sector, literal `H0`, and supplied dependent
bottom-forest source family.  The conclusion retains the same
`parameters.epsilon`, the exact real `f^A(0)` tensor, the finite sum of
actual complete molecule initial-link factors, and the inherited
almost-everywhere direction.

## Nonclaims

This is an explicit canonical-`H0` specialization, not a proof that the
unsubscripted `H` in printed equation (5.79) denotes `H0`, `H1`, or any
other paper carrier.  It does not construct or prove equation (3.16), an
`AESpatialDensityBound`, or a bottom-forest source family; validate printed
equation (5.81); identify the corrected `H0`-filtered ambient series with
the actual cumulant `E_H0`; or establish the full signed equation (5.79) or
complete displayed bound (5.82).

No tensor factor is bounded by `1`, no aggregate identity is reversed to a
termwise statement, and no cancellation or paper-forest exhaustiveness is
inferred.  The module proves no cumulant representation, Proposition 5.18,
missing `B0` estimate, zero-time correlation bound, or Theorem 1.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Combinatorics Boltzmann.Estimates Boltzmann.Molecule
  Boltzmann.Statistical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false
set_option warningAsError true

/-- The literal real `f^A(0)` tensor on the canonical `H0` carrier. -/
noncomputable def equation579H0FAZeroRealTensor
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H0 : PaperLabelSubset s) (zH0 : LabelConfiguration d H0.1) : ℝ :=
  ∏ label : {label : ℕ // label ∈ H0.1}, data.fA 0 (zH0 label)

/-- Equation (3.16) identifies the native canonical-`H0` tensor with the
literal real `f^A(0)` tensor.  The equality `H = H0` is an explicit
specialization, not an inference from the Penrose support condition. -/
theorem equation579H0LocalTensorRealFactor_eq_fAZeroTensor
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H0 : PaperLabelSubset s) (zH0 : LabelConfiguration d H0.1) :
    equation579H0LocalTensorRealFactor data H0 H0 (fun _ h ↦ h) zH0 =
      equation579H0FAZeroRealTensor data H0 zH0 := by
  classical
  unfold equation579H0LocalTensorRealFactor equation579H0FAZeroRealTensor
  rw [ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro label _
  exact initialOneParticleDensity_toReal_eq_fA_zero h316 (zH0 label)

/-- The source-facing spatial-density/log-range threshold, specialized
explicitly to the canonical tensor carrier `H = H0` and rewritten through
equation (3.16) to the literal real `f^A(0)` tensor. -/
theorem
    exists_pos_abs_equation579H0FilteredAmbientSeriesSum_ae_le_fAZeroTensor_mul_retainedMoleculeSum_of_bottomForestSources_of_aeSpatialDensityBound_of_cast_le_log_fixedScales
    (d L : ℕ) (rho : ℝ≥0∞)
    (hd : 2 ≤ d) (hrho_top : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.DimensionCompatible d → parameters.L = L →
        parameters.epsilon ≤ epsilon0 →
        ∀ (data : Proposition325Dependencies d parameters)
          (classes : Proposition325ClassEnumerations parameters)
          (integrals : Proposition325IntegralRealizations d parameters data.fA
            classes),
          Proposition325Equation316 data classes integrals →
          ∀ {s : ℕ},
            (s : ℝ) ≤ |Real.log parameters.epsilon| →
            ∀ (H0 : PaperLabelSubset s)
              (sources : (H1 : PaperLabelSubset s) →
                (F : {output : Equation579UnorderedPenroseForest H1 //
                  output ∈
                    (equation579UnorderedPenroseSpecification H1).range
                      (equation579UnorderedPenrosePossibleEdges H1)}) →
                (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
                    (equation579UnorderedPenroseSpecification H1) F = H0 →
                  Equation579RetainedMoleculeBottomForestSource (d := d) H1 F),
              AESpatialDensityBound
                  (fun w ↦ data.initialOneParticleDensity w) rho →
                ∀ᵐ z : PaperConfiguration d s ∂volume,
                  |equation579H0FilteredAmbientSeriesSum data H0 H0 z| ≤
                    equation579H0FAZeroRealTensor data H0
                        (restrictPaperConfiguration H0 z) *
                      equation579H0RetainedMoleculeInitialLinkFactorSum
                        (parameters := parameters) H0
                          (fun H1 F hH0 ↦
                            equation579RetainedMoleculeTerm_of_bottomForestSource
                              (sources H1 F hH0)) z := by
  obtain ⟨epsilon0, hepsilon0, hthreshold⟩ :=
    exists_pos_abs_equation579H0FilteredAmbientSeriesSum_ae_le_tensor_mul_retainedMoleculeSum_of_bottomForestSources_of_aeSpatialDensityBound_of_cast_le_log_fixedScales
      d L rho hd hrho_top
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro parameters hdimension hL hepsilon data classes integrals h316 s hslog
    H0 sources hrho
  filter_upwards [
    hthreshold parameters hdimension hL hepsilon data hslog H0 H0
      (fun _ h ↦ h) sources hrho] with z hz
  rw [equation579H0TensorMoleculeInitialLinkFactorSum,
    equation579H0LocalTensorRealFactor_eq_fAZeroTensor
      h316 H0 (restrictPaperConfiguration H0 z)] at hz
  exact hz

end

end Boltzmann.Main

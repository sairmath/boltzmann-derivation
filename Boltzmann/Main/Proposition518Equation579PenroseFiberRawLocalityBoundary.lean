module

public import Boltzmann.Estimates.Proposition518Equation579H0RestrictedCoverageCandidateBridge
public import Boltzmann.Main.Proposition518Equation579PenroseFiberCumulantRepresentationBoundary

/-!
# Raw Penrose-fiber `H0` locality boundary

## Source map and exact factorization

On printed page 55, equation (5.76) expands the complement interaction by
inclusion-exclusion, equation (5.77) groups graphs through Penrose fibers,
and equations (5.78)--(5.79) regroup by `H0 = H1 union p(L2)`.  The displayed
expression still contains the external indicator from `H1` to its full
complement in `[s]` and the complete Penrose multiplier.

The committed raw graph sum retains those literal factors and is pointwise
equal to the canonical signed ambient-series sum.  This module specializes
the established tensor--residual factorization to the self carrier `H = H0`.
The tensor then factors through `restrictPaperConfiguration H0`, so locality
of the raw graph sum reduces exactly to locality of the ambient coverage
residual whenever that tensor is everywhere nonzero.  Residual locality is
sufficient without a nonvanishing premise.

The canonical local representative evaluates the raw sum at the existing
zero extension of an `H0` configuration.  Its lift agrees with the original
ambient raw sum exactly when the latter factors through restriction.  A
single finite-carrier family lifting the same carrier `Q` in two ambient
sectors would additionally force equality of those two canonical values;
this exposes the cross-sector coherence not supplied by fixed-sector
factor-through alone.

## Conditional obstruction

The obstruction theorem is deliberately conditional.  Two supplied ambient
configurations with equal `H0` restrictions, a nonzero self tensor, and
different residual values refute factor-through for that fixed input.  No
such witnesses are constructed for arbitrary dependency data.

The canonical `h0Candidate = H0` filter implies `H1 subset H0` and localizes
the selected-edge support, but it does not remove the outside-`H0` cross
indicator or all allowed-edge dependence from the residual.  Thus the
existing retained filter does not by itself prove residual locality.

## Scope and nonclaims

This module proves neither unconditional locality nor unconditional
nonlocality of the raw graph sum or residual.  It does not prove the self
tensor nonzero, construct a global equation-(5.70) raw family or its ambient
lift, or infer cross-sector coherence.  The public cross-sector theorem only
records a necessary equality under two explicitly supplied lifts.

No declaration constructs a cumulant representation, a bounded
equation-(5.70) expansion, an all-paper-forest range, `L1`, or an identification
of isolated ambient labels with `H0`.  No unconditional full equation (5.79),
printed equation (5.81), complete equation (5.82), Proposition 5.18,
estimate, rate, zero-time correlation bound, or Theorem 1 follows.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Estimates Boltzmann.Molecule

noncomputable section

set_option autoImplicit false
set_option warningAsError true

private theorem equation579TensorRealFactor_self_factorsThrough
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H0 : PaperLabelSubset s) :
    Function.FactorsThrough
      (equation579TensorRealFactor data H0)
      (restrictPaperConfiguration H0) := by
  intro z z' hrestrict
  unfold equation579TensorRealFactor
  rw [hrestrict]

/-- The exact raw Penrose-fiber graph sum is the self-`H0` initial-density
tensor times the full ambient coverage residual. -/
theorem equation579H0FilteredPenroseFiberGraphSum_eq_selfTensor_mul_residual
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H0 : PaperLabelSubset s) (z : PaperConfiguration d s) :
    equation579H0FilteredPenroseFiberGraphSum data H0 z =
      equation579TensorRealFactor data H0 z *
        equation579AmbientCoverageResidual data H0 z := by
  rw [equation579H0FilteredPenroseFiberGraphSum_eq_ambientSeriesSum]
  exact equation579AmbientSeriesSum_eq_tensorFactor_mul_residual
    data H0 H0 z

private theorem
    equation579H0FilteredPenroseFiberGraphSum_factorsThrough_of_residual
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H0 : PaperLabelSubset s)
    (hresidual : Function.FactorsThrough
      (equation579AmbientCoverageResidual data H0)
      (restrictPaperConfiguration H0)) :
    Function.FactorsThrough
      (equation579H0FilteredPenroseFiberGraphSum data H0)
      (restrictPaperConfiguration H0) := by
  intro z z' hrestrict
  rw [equation579H0FilteredPenroseFiberGraphSum_eq_selfTensor_mul_residual,
    equation579H0FilteredPenroseFiberGraphSum_eq_selfTensor_mul_residual,
    equation579TensorRealFactor_self_factorsThrough data H0 hrestrict,
    hresidual hrestrict]

private theorem
    equation579AmbientCoverageResidual_factorsThrough_of_raw_of_tensor_ne
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H0 : PaperLabelSubset s)
    (hraw : Function.FactorsThrough
      (equation579H0FilteredPenroseFiberGraphSum data H0)
      (restrictPaperConfiguration H0))
    (htensor : ∀ z : PaperConfiguration d s,
      equation579TensorRealFactor data H0 z ≠ 0) :
    Function.FactorsThrough
      (equation579AmbientCoverageResidual data H0)
      (restrictPaperConfiguration H0) := by
  intro z z' hrestrict
  have hvalue := hraw hrestrict
  rw [equation579H0FilteredPenroseFiberGraphSum_eq_selfTensor_mul_residual,
    equation579H0FilteredPenroseFiberGraphSum_eq_selfTensor_mul_residual,
    equation579TensorRealFactor_self_factorsThrough data H0 hrestrict]
      at hvalue
  exact mul_left_cancel₀ (htensor z') hvalue

/-- Under pointwise nonvanishing of the self-`H0` tensor, raw graph-sum
locality is equivalent to locality of the full ambient residual. -/
theorem
    equation579H0FilteredPenroseFiberGraphSum_factorsThrough_iff_residual_of_tensor_ne
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H0 : PaperLabelSubset s)
    (htensor : ∀ z : PaperConfiguration d s,
      equation579TensorRealFactor data H0 z ≠ 0) :
    Function.FactorsThrough
        (equation579H0FilteredPenroseFiberGraphSum data H0)
        (restrictPaperConfiguration H0) ↔
      Function.FactorsThrough
        (equation579AmbientCoverageResidual data H0)
        (restrictPaperConfiguration H0) := by
  constructor
  · intro hraw
    exact
      equation579AmbientCoverageResidual_factorsThrough_of_raw_of_tensor_ne
        data H0 hraw htensor
  · exact
      equation579H0FilteredPenroseFiberGraphSum_factorsThrough_of_residual
        data H0

/-- Equal restrictions with a nonzero self tensor and unequal residuals are
explicit witnesses that the fixed raw graph sum does not factor through
`H0`. -/
theorem
    not_factorsThrough_equation579H0FilteredPenroseFiberGraphSum_of_residual_witnesses
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H0 : PaperLabelSubset s) (z z' : PaperConfiguration d s)
    (hrestrict : restrictPaperConfiguration H0 z =
      restrictPaperConfiguration H0 z')
    (htensor : equation579TensorRealFactor data H0 z ≠ 0)
    (hresidual : equation579AmbientCoverageResidual data H0 z ≠
      equation579AmbientCoverageResidual data H0 z') :
    ¬ Function.FactorsThrough
      (equation579H0FilteredPenroseFiberGraphSum data H0)
      (restrictPaperConfiguration H0) := by
  intro hfactor
  have hvalue := hfactor hrestrict
  have htensor_eq :=
    equation579TensorRealFactor_self_factorsThrough data H0 hrestrict
  rw [equation579H0FilteredPenroseFiberGraphSum_eq_selfTensor_mul_residual,
    equation579H0FilteredPenroseFiberGraphSum_eq_selfTensor_mul_residual,
    htensor_eq] at hvalue
  have htensor' : equation579TensorRealFactor data H0 z' ≠ 0 := by
    rwa [← htensor_eq]
  exact hresidual (mul_left_cancel₀ htensor' hvalue)

/-- The canonical fixed-sector local raw value obtained by extending an
`H0` configuration by zero on its ambient complement. -/
noncomputable def equation579H0LocalPenroseFiberGraphSum
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H0 : PaperLabelSubset s) (zH0 : LabelConfiguration d H0.1) : ℝ :=
  equation579H0FilteredPenroseFiberGraphSum data H0
    (equation579H0PaperConfigurationExtension H0 zH0)

private theorem
    restrictPaperConfiguration_equation579H0PaperConfigurationExtension_self
    {d s : ℕ} (H0 : PaperLabelSubset s)
    (zH0 : LabelConfiguration d H0.1) :
    restrictPaperConfiguration H0
        (equation579H0PaperConfigurationExtension H0 zH0) = zH0 := by
  funext label
  exact
    restrictPaperConfiguration_H1_equation579H0PaperConfigurationExtension
      H0 H0 (fun _ hlabel ↦ hlabel) zH0 label

/-- The canonical zero-extension lift agrees with the ambient raw sum at
every configuration exactly when that raw sum factors through `H0`. -/
theorem
    equation579H0FilteredPenroseFiberGraphSum_factorsThrough_iff_canonicalLift
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H0 : PaperLabelSubset s) :
    Function.FactorsThrough
        (equation579H0FilteredPenroseFiberGraphSum data H0)
        (restrictPaperConfiguration H0) ↔
      ∀ z : PaperConfiguration d s,
        equation579H0FilteredPenroseFiberGraphSum data H0 z =
          equation579H0LocalPenroseFiberGraphSum data H0
            (restrictPaperConfiguration H0 z) := by
  constructor
  · intro hfactor z
    unfold equation579H0LocalPenroseFiberGraphSum
    apply hfactor
    rw [restrictPaperConfiguration_equation579H0PaperConfigurationExtension_self]
  · intro hlift z z' hrestrict
    rw [hlift z, hlift z', hrestrict]

/-- If one finite-carrier raw family lifts the same carrier `Q` in two
ambient sectors, their canonical zero-extension values must agree. -/
theorem
    equation579H0FilteredPenroseFiberGraphSum_crossSector_eq_of_globalRawLift
    {d s t : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (raw : (Q : Finset ℕ) → LabelConfiguration d Q → ℝ)
    (Q : Finset ℕ)
    (hQs : Q ∈ (paperParticleLabelSet s).powerset)
    (hQt : Q ∈ (paperParticleLabelSet t).powerset)
    (hliftS : ∀ z : PaperConfiguration d s,
      raw Q (restrictPaperConfiguration
          (⟨Q, hQs⟩ : PaperLabelSubset s) z) =
        equation579H0FilteredPenroseFiberGraphSum data
          (⟨Q, hQs⟩ : PaperLabelSubset s) z)
    (hliftT : ∀ z : PaperConfiguration d t,
      raw Q (restrictPaperConfiguration
          (⟨Q, hQt⟩ : PaperLabelSubset t) z) =
        equation579H0FilteredPenroseFiberGraphSum data
          (⟨Q, hQt⟩ : PaperLabelSubset t) z)
    (zQ : LabelConfiguration d Q) :
    equation579H0FilteredPenroseFiberGraphSum data
        (⟨Q, hQs⟩ : PaperLabelSubset s)
        (equation579H0PaperConfigurationExtension
          (⟨Q, hQs⟩ : PaperLabelSubset s) zQ) =
      equation579H0FilteredPenroseFiberGraphSum data
        (⟨Q, hQt⟩ : PaperLabelSubset t)
        (equation579H0PaperConfigurationExtension
          (⟨Q, hQt⟩ : PaperLabelSubset t) zQ) := by
  rw [← hliftS, ← hliftT,
    restrictPaperConfiguration_equation579H0PaperConfigurationExtension_self,
    restrictPaperConfiguration_equation579H0PaperConfigurationExtension_self]

end

end Boltzmann.Main

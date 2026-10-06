module

public import Boltzmann.HardSphere.ExactPenroseEquation529CarrierExactFlowNaturality
public import Boltzmann.HardSphere.Proposition512Equation538UnsignedOperatorIntegral
public import Boltzmann.HardSphere.Remark513Equation515ChartConjugation

/-!
# Tail integration through a concrete factorized Penrose operator

The supported regular equation-(5.39) reduction must interchange one
fixed-`k` tail integral with the charted Penrose operator.  Such an
interchange is not valid for an arbitrary algebraic `Module.End`.  This
module instead proves it for the literal factorized equation-(5.29)
presentation.

Two physical provenance inputs remain explicit.  The presentation's
truncated multiplier must be the molecule indicator, and the associated
prescribed flow must be injective on that indicator's support.  The existing
unsigned-operator theorem then reduces every output fiber to at most one
active preimage, so no continuity or extra integrability premise is needed.
The finite `AL'(F)` multiplier is independent of the tail parameter and
passes through the scalar integral exactly.  Conjugation into an arbitrary
normalized line chart preserves the resulting equality.

This module does not construct either provenance input, assert the result for
an arbitrary carrier-exact Penrose family, assume orbit constancy, or replace
an operator by one chosen only from finite cardinality.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

namespace Definition510Equation529CarrierExactFactorizedRealization

private theorem integral_artificialPenroseOperator_eq
    {d ell : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realization : Definition510Equation529CarrierExactFactorizedRealization
      d ell epsilon tau)
    (M : Definition57OneLayerMolecule ell)
    (truncated_eq : ∀ z,
      realization.truncatedFactors.multiplier M z =
        (realization.associated M).moleculeIndicator z)
    (supportInjective : (realization.associated M).supportInjectiveAtTau)
    {alpha : Type*} [MeasurableSpace alpha]
    (mu : Measure alpha)
    (F : Boltzmann.Configuration d
        M.molecule.data.incidence.lineCount → alpha → ℝ)
    (output : Boltzmann.Configuration d
      M.molecule.data.incidence.lineCount) :
    (∫ a,
      realization.toPresentation.artificialPenroseOperator M
        (fun z ↦ F z a) output ∂mu) =
      realization.toPresentation.artificialPenroseOperator M
        (fun z ↦ ∫ a, F z a ∂mu) output := by
  let associated := realization.associated M
  let allowed := realization.allowedPrimeFactors.multiplier M
  let sign := overlapAtomSign M.molecule.data
  let G : Boltzmann.Configuration d
      M.molecule.data.incidence.lineCount → alpha → ℝ :=
    fun z a ↦ allowed z * F z a
  have operator_eq_unsigned : ∀
      (f : Boltzmann.Configuration d
        M.molecule.data.incidence.lineCount → ℝ),
      realization.toPresentation.artificialPenroseOperator M f output =
        sign * associated.unsignedOperator (fun z ↦ allowed z * f z) output := by
    intro f
    rw [Definition510Equation529CarrierExactPresentation.artificialPenroseOperator_apply]
    change sign * associated.transportOperator
        (fun z ↦ realization.truncatedFactors.multiplier M z *
          (allowed z * f z)) output = _
    apply congrArg (fun value : ℝ ↦ sign * value)
    apply congrArg
      (fun function ↦ associated.transportOperator function output)
    funext z
    rw [truncated_eq z]
    rfl
  calc
    (∫ a,
      realization.toPresentation.artificialPenroseOperator M
        (fun z ↦ F z a) output ∂mu) =
        ∫ a, sign * associated.unsignedOperator (fun z ↦ G z a) output ∂mu := by
      apply integral_congr_ae
      filter_upwards with a
      exact operator_eq_unsigned (fun z ↦ F z a)
    _ = sign * ∫ a, associated.unsignedOperator (fun z ↦ G z a) output ∂mu :=
      integral_const_mul sign _
    _ = sign * associated.unsignedOperator
        (fun z ↦ ∫ a, G z a ∂mu) output := by
      rw [associated.integral_unsignedOperator_eq_unsignedOperator_integral_of_supportInjective
        supportInjective mu G output]
    _ = sign * associated.unsignedOperator
        (fun z ↦ allowed z * ∫ a, F z a ∂mu) output := by
      apply congrArg (fun value : ℝ ↦ sign * value)
      apply congrArg (fun function ↦ associated.unsignedOperator function output)
      funext z
      exact integral_const_mul (allowed z) (F z)
    _ = realization.toPresentation.artificialPenroseOperator M
        (fun z ↦ ∫ a, F z a ∂mu) output :=
      (operator_eq_unsigned (fun z ↦ ∫ a, F z a ∂mu)).symm

/-- A concrete factorized equation-(5.29) Penrose operator commutes with an
arbitrary parameter integral after conjugation into any normalized line
chart, provided its exact molecule-indicator and support-injectivity
provenance is supplied. -/
theorem integral_chartedArtificialPenroseOperator_eq_of_supportInjective
    {d ell : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realization : Definition510Equation529CarrierExactFactorizedRealization
      d ell epsilon tau)
    (M : Definition57OneLayerMolecule ell)
    (labels : NormalizedLineLabeling M.molecule.data.incidence)
    (truncated_eq : ∀ z,
      realization.truncatedFactors.multiplier M z =
        (realization.associated M).moleculeIndicator z)
    (supportInjective : (realization.associated M).supportInjectiveAtTau)
    {alpha : Type*} [MeasurableSpace alpha]
    (mu : Measure alpha)
    (F : Boltzmann.Configuration d
        M.molecule.data.incidence.lineCount → alpha → ℝ)
    (output : Boltzmann.Configuration d
      M.molecule.data.incidence.lineCount) :
    (∫ a,
      definition57ChartedPenroseOperator
        realization.toPresentation.artificialPenroseOperator M labels
        (fun z ↦ F z a) output ∂mu) =
      definition57ChartedPenroseOperator
        realization.toPresentation.artificialPenroseOperator M labels
        (fun z ↦ ∫ a, F z a ∂mu) output := by
  let chart :=
    (MoleculeDataIso.refl M.molecule.data).normalizedLineConfigurationEquiv d
      labels (MoleculeDataIso.canonicalNormalizedLineLabeling M.molecule.data)
  change (∫ a,
      realization.toPresentation.artificialPenroseOperator M
        (fun targetZ ↦ F (chart targetZ) a) (chart.symm output) ∂mu) =
    realization.toPresentation.artificialPenroseOperator M
      (fun targetZ ↦ ∫ a, F (chart targetZ) a ∂mu) (chart.symm output)
  exact integral_artificialPenroseOperator_eq realization M truncated_eq
    supportInjective mu (fun targetZ a ↦ F (chart targetZ) a)
      (chart.symm output)

end Definition510Equation529CarrierExactFactorizedRealization

end

end Boltzmann.HardSphere

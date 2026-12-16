module

public import Boltzmann.HardSphere.Proposition512Equation538UnsignedOperatorHasSum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Integration through the equation-(5.32) unsigned operator

The paper-facing hypothesis is injectivity of the modified flow on the
support of the molecule indicator.  It implies that each output fiber has at
most one active summand.  Integration through the concrete unsigned operator
therefore reduces pointwise either to one identical integral or to zero; no
integrability or infinite-Fubini premise is needed.

For comparison, the older associated-transport interface assumes universal
summability for every real-valued input.  Testing it on the constant function
`1` makes the entire raw preimage fiber finite, even outside the indicator
support.  The finite-fiber interchanges are retained below as consequences of
that stronger legacy interface, but they are not the operative route for
Proposition 5.12.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory
open scoped BigOperators

noncomputable section

namespace Definition57AssociatedTransportRealization

variable {d ell : ℕ} {M : Definition57OneLayerMolecule ell}
  {epsilon : ℝ} {tau : PositiveLayerWidth}

/-- The exact paper-facing injectivity condition: the modified flow at the
one-layer time is injective on the support of the Definition-3.8 molecule
indicator.  Since that indicator is literally zero or one, its support is
represented without closure or almost-everywhere weakening by the set on
which it equals `1`. -/
def supportInjectiveAtTau
    (realization : Definition57AssociatedTransportRealization
      d ell M epsilon tau) : Prop :=
  Set.InjOn
    (modifiedFlowMap realization.flow.dynamics.realization tau.1)
    {z | moleculeReductionIndicator realization.flow realization.reducesToM
      z = 1}

/-- Under support injectivity, a Bochner integral commutes with the concrete
unsigned operator from equation (5.32).  There is no analytic premise: in
each modified-flow fiber there is either one indicator-one input, in which
case both sides are the same single integral, or there is none, in which case
both sides vanish. -/
theorem integral_unsignedOperator_eq_unsignedOperator_integral_of_supportInjective
    (realization : Definition57AssociatedTransportRealization
      d ell M epsilon tau)
    (supportInjective : realization.supportInjectiveAtTau)
    {alpha : Type*} [MeasurableSpace alpha]
    (mu : Measure alpha)
    (F : Boltzmann.Configuration d
        M.molecule.data.incidence.lineCount → alpha → ℝ)
    (output : Boltzmann.Configuration d
      M.molecule.data.incidence.lineCount) :
    (∫ a, realization.unsignedOperator (fun z ↦ F z a) output ∂mu) =
      realization.unsignedOperator (fun z ↦ ∫ a, F z a ∂mu) output := by
  let Fiber := ModifiedFlowPreimage realization.flow.dynamics.realization
    tau.1 output
  let indicator : Fiber → ℝ := fun input ↦
    moleculeReductionIndicator realization.flow realization.reducesToM
      input.1

  have active_unique : ∀ first second : Fiber,
      indicator first = 1 → indicator second = 1 → first = second := by
    intro first second first_active second_active
    apply Subtype.ext
    apply supportInjective first_active second_active
    exact first.2.trans second.2.symm

  have unsigned_eq_tsum : ∀ f : Boltzmann.Configuration d
      M.molecule.data.incidence.lineCount → ℝ,
      realization.unsignedOperator f output =
        ∑' input : Fiber, indicator input * f input.1 := by
    intro f
    rw [realization.unsignedOperator_eq_modifiedFlowOperator_tau,
      modifiedFlowOperator_eq_tsum]

  by_cases has_active : ∃ input : Fiber, indicator input = 1
  · obtain ⟨active, active_indicator⟩ := has_active
    have inactive_indicator : ∀ input : Fiber, input ≠ active →
        indicator input = 0 := by
      intro input input_ne
      rcases moleculeReductionIndicator_mem_zero_one realization.flow
          realization.reducesToM input.1 with indicator_zero | indicator_one
      · exact indicator_zero
      · exact False.elim (input_ne
          (active_unique input active indicator_one active_indicator))
    have unsigned_eq_active : ∀ f : Boltzmann.Configuration d
        M.molecule.data.incidence.lineCount → ℝ,
        realization.unsignedOperator f output = f active.1 := by
      intro f
      rw [unsigned_eq_tsum]
      rw [tsum_eq_single active]
      · rw [active_indicator, one_mul]
      · intro input input_ne
        rw [inactive_indicator input input_ne, zero_mul]
    calc
      (∫ a, realization.unsignedOperator (fun z ↦ F z a) output ∂mu) =
          ∫ a, F active.1 a ∂mu := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun a ↦
          unsigned_eq_active (fun z ↦ F z a)
      _ = realization.unsignedOperator
          (fun z ↦ ∫ a, F z a ∂mu) output :=
        (unsigned_eq_active (fun z ↦ ∫ a, F z a ∂mu)).symm
  · have indicator_zero : ∀ input : Fiber, indicator input = 0 := by
      intro input
      rcases moleculeReductionIndicator_mem_zero_one realization.flow
          realization.reducesToM input.1 with zero | one
      · exact zero
      · exact False.elim (has_active ⟨input, one⟩)
    have unsigned_eq_zero : ∀ f : Boltzmann.Configuration d
        M.molecule.data.incidence.lineCount → ℝ,
        realization.unsignedOperator f output = 0 := by
      intro f
      rw [unsigned_eq_tsum]
      simp only [indicator_zero, zero_mul, tsum_zero]
    calc
      (∫ a, realization.unsignedOperator (fun z ↦ F z a) output ∂mu) =
          ∫ _a, (0 : ℝ) ∂mu := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun a ↦
          unsigned_eq_zero (fun z ↦ F z a)
      _ = 0 := by simp
      _ = realization.unsignedOperator
          (fun z ↦ ∫ a, F z a ∂mu) output :=
        (unsigned_eq_zero (fun z ↦ ∫ a, F z a ∂mu)).symm

/-- The support-injective integral interchange in the reverse orientation
used when an integrated equation-(5.32) expression is expanded pointwise. -/
theorem unsignedOperator_integral_eq_integral_unsignedOperator_of_supportInjective
    (realization : Definition57AssociatedTransportRealization
      d ell M epsilon tau)
    (supportInjective : realization.supportInjectiveAtTau)
    {alpha : Type*} [MeasurableSpace alpha]
    (mu : Measure alpha)
    (F : Boltzmann.Configuration d
        M.molecule.data.incidence.lineCount → alpha → ℝ)
    (output : Boltzmann.Configuration d
      M.molecule.data.incidence.lineCount) :
    realization.unsignedOperator (fun z ↦ ∫ a, F z a ∂mu) output =
      ∫ a, realization.unsignedOperator (fun z ↦ F z a) output ∂mu :=
  (realization.integral_unsignedOperator_eq_unsignedOperator_integral_of_supportInjective
    supportInjective mu F output).symm

/-- The stronger legacy universal-summability interface forces
the modified-flow preimage fiber at the literal one-layer time `tau` to be
finite.  The constant function `1` is the decisive test function. -/
theorem finite_modifiedFlowPreimage_atTau
    (realization : Definition57AssociatedTransportRealization
      d ell M epsilon tau)
    (output : Boltzmann.Configuration d
      M.molecule.data.incidence.lineCount) :
    Finite (ModifiedFlowPreimage realization.flow.dynamics.realization
      tau.1 output) := by
  apply Finite.of_summable_const (b := (1 : ℝ)) zero_lt_one
  exact realization.rawSummableAtTau (fun _ ↦ (1 : ℝ)) output

/-- Under the stronger legacy finite-whole-fiber route, a Bochner integral
commutes with the concrete unsigned operator in equation (5.32).  The sole
analytic premise used here is integrability of every
indicator-weighted summand in the finite preimage fiber.  In particular,
integrability of `F input` is not demanded when that input's molecule
indicator vanishes.

The indicator remains inside each summand until finite-sum integration is
applied; it is then pulled through the integral as a scalar constant in the
integration variable. -/
theorem integral_unsignedOperator_eq_unsignedOperator_integral
    (realization : Definition57AssociatedTransportRealization
      d ell M epsilon tau)
    {alpha : Type*} [MeasurableSpace alpha]
    (mu : Measure alpha)
    (F : Boltzmann.Configuration d
        M.molecule.data.incidence.lineCount → alpha → ℝ)
    (output : Boltzmann.Configuration d
      M.molecule.data.incidence.lineCount)
    (summand_integrable : ∀ input :
      ModifiedFlowPreimage realization.flow.dynamics.realization tau.1 output,
      Integrable (fun a ↦
        moleculeReductionIndicator realization.flow realization.reducesToM
            input.1 *
          F input.1 a) mu) :
    (∫ a, realization.unsignedOperator (fun z ↦ F z a) output ∂mu) =
      realization.unsignedOperator (fun z ↦ ∫ a, F z a ∂mu) output := by
  let Fiber := ModifiedFlowPreimage realization.flow.dynamics.realization
    tau.1 output
  let indicator : Fiber → ℝ := fun input ↦
    moleculeReductionIndicator realization.flow realization.reducesToM
      input.1
  letI : Finite Fiber := realization.finite_modifiedFlowPreimage_atTau output
  letI : Fintype Fiber := Fintype.ofFinite Fiber

  have unsigned_eq_sum : ∀ f : Boltzmann.Configuration d
      M.molecule.data.incidence.lineCount → ℝ,
      realization.unsignedOperator f output =
        ∑ input : Fiber, indicator input * f input.1 := by
    intro f
    rw [realization.unsignedOperator_eq_modifiedFlowOperator_tau,
      modifiedFlowOperator_eq_tsum, tsum_fintype]

  calc
    (∫ a, realization.unsignedOperator (fun z ↦ F z a) output ∂mu) =
        ∫ a, ∑ input : Fiber, indicator input * F input.1 a ∂mu := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun a ↦
        unsigned_eq_sum (fun z ↦ F z a)
    _ = ∑ input : Fiber,
        ∫ a, indicator input * F input.1 a ∂mu := by
      exact integral_finsetSum Finset.univ fun input _ ↦ by
        simpa only [Fiber, indicator] using summand_integrable input
    _ = ∑ input : Fiber,
        indicator input * ∫ a, F input.1 a ∂mu := by
      apply Finset.sum_congr rfl
      intro input _
      exact integral_const_mul (indicator input) (fun a ↦ F input.1 a)
    _ = realization.unsignedOperator
        (fun z ↦ ∫ a, F z a ∂mu) output :=
      (unsigned_eq_sum (fun z ↦ ∫ a, F z a ∂mu)).symm

/-- The same stronger legacy finite-fiber integral interchange in the
orientation used when an already integrated equation-(5.32) expression is
expanded pointwise. -/
theorem unsignedOperator_integral_eq_integral_unsignedOperator
    (realization : Definition57AssociatedTransportRealization
      d ell M epsilon tau)
    {alpha : Type*} [MeasurableSpace alpha]
    (mu : Measure alpha)
    (F : Boltzmann.Configuration d
        M.molecule.data.incidence.lineCount → alpha → ℝ)
    (output : Boltzmann.Configuration d
      M.molecule.data.incidence.lineCount)
    (summand_integrable : ∀ input :
      ModifiedFlowPreimage realization.flow.dynamics.realization tau.1 output,
      Integrable (fun a ↦
        moleculeReductionIndicator realization.flow realization.reducesToM
            input.1 *
          F input.1 a) mu) :
    realization.unsignedOperator (fun z ↦ ∫ a, F z a ∂mu) output =
      ∫ a, realization.unsignedOperator (fun z ↦ F z a) output ∂mu :=
  (realization.integral_unsignedOperator_eq_unsignedOperator_integral
    mu F output summand_integrable).symm

end Definition57AssociatedTransportRealization

end

end Boltzmann.HardSphere

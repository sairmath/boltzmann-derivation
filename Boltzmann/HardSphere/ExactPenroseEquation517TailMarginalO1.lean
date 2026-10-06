module

public import Boltzmann.HardSphere.ExactPenroseEquation517Series
public import Boltzmann.Statistical.ConfigurationAppend

/-!
# Tail marginalization of equation-(5.17) operator domination

Definition 1.6(7) gives a pointwise domination of an actual error operator
by an unsigned majorant on the full one-based configuration carrier.  This
file records the exact block coordinate used to integrate out `k` tail
particles and proves that the domination survives that marginalization.

The result is deliberately generic.  It does not identify either operator
with a physical molecule realization, commute an operator with an integral,
or identify the majorant with the unsigned term in equation (5.32).
-/

@[expose] public section

namespace Boltzmann.HardSphere

open MeasureTheory

noncomputable section

/-- Assemble a retained zero-based configuration and a zero-based tail into
the paper's one-based full configuration carrier. -/
def definition517TailMarginalFullConfiguration
    {d p k : ℕ}
    (retained : Boltzmann.Configuration d p)
    (tail : Boltzmann.Configuration d k) :
    Definition51FullConfiguration d (p + k) :=
  (definition51FullConfigurationEquiv d (p + k)).symm
    (Boltzmann.Statistical.appendConfiguration retained tail)

@[simp]
theorem definition51FullConfigurationEquiv_definition517TailMarginalFullConfiguration
    {d p k : ℕ}
    (retained : Boltzmann.Configuration d p)
    (tail : Boltzmann.Configuration d k) :
    definition51FullConfigurationEquiv d (p + k)
        (definition517TailMarginalFullConfiguration retained tail) =
      Boltzmann.Statistical.appendConfiguration retained tail := by
  rfl

/-- The actual-error integrand on the `k`-particle tail block. -/
def definition517ActualErrorTailIntegrand
    {d p k : ℕ}
    (error : Definition57LinearOperator
      (Definition51FullConfiguration d (p + k)))
    (density : Definition57Function
      (Definition51FullConfiguration d (p + k)))
    (retained : Boltzmann.Configuration d p)
    (tail : Boltzmann.Configuration d k) : ℝ :=
  error density
    (definition517TailMarginalFullConfiguration retained tail)

/-- The unsigned-majorant integrand on the same `k`-particle tail block.
The input is the pointwise absolute value required by Definition 1.6(7). -/
def definition517PhysicalMajorantTailIntegrand
    {d p k : ℕ}
    (majorant : Definition57LinearOperator
      (Definition51FullConfiguration d (p + k)))
    (density : Definition57Function
      (Definition51FullConfiguration d (p + k)))
    (retained : Boltzmann.Configuration d p)
    (tail : Boltzmann.Configuration d k) : ℝ :=
  majorant (fun full ↦ |density full|)
    (definition517TailMarginalFullConfiguration retained tail)

/-- The retained-configuration marginal of the actual error operator. -/
noncomputable def definition517ActualErrorTailMarginal
    {d p k : ℕ}
    (error : Definition57LinearOperator
      (Definition51FullConfiguration d (p + k)))
    (density : Definition57Function
      (Definition51FullConfiguration d (p + k))) :
    Definition57Function (Boltzmann.Configuration d p) :=
  fun retained ↦
    ∫ tail : Boltzmann.Configuration d k,
      definition517ActualErrorTailIntegrand error density retained tail

/-- The retained-configuration marginal of the full-carrier physical
majorant.  No equation-(5.32) interpretation is built into this definition. -/
noncomputable def definition517PhysicalMajorantTailMarginal
    {d p k : ℕ}
    (majorant : Definition57LinearOperator
      (Definition51FullConfiguration d (p + k)))
    (density : Definition57Function
      (Definition51FullConfiguration d (p + k))) :
    Definition57Function (Boltzmann.Configuration d p) :=
  fun retained ↦
    ∫ tail : Boltzmann.Configuration d k,
      definition517PhysicalMajorantTailIntegrand majorant density retained tail

/-- Genuine integrability of both tail integrals.  The actual field is kept
explicit even though the comparison theorem itself only needs integrability
of the dominating function; later Fubini arguments require the actual
integral independently. -/
structure Definition517TailMarginalIntegralBoundary
    {d p k : ℕ}
    (error majorant : Definition57LinearOperator
      (Definition51FullConfiguration d (p + k)))
    (density : Definition57Function
      (Definition51FullConfiguration d (p + k))) : Prop where
  actual_integrable :
    ∀ retained : Boltzmann.Configuration d p,
      Integrable
        (definition517ActualErrorTailIntegrand error density retained)
  majorant_integrable :
    ∀ retained : Boltzmann.Configuration d p,
      Integrable
        (definition517PhysicalMajorantTailIntegrand majorant density retained)

/-- Pointwise Definition-1.6(7) domination survives integration over the
tail block. -/
theorem definition517ActualErrorTailMarginal_abs_le_physicalMajorant
    {d p k : ℕ}
    {error majorant : Definition57LinearOperator
      (Definition51FullConfiguration d (p + k))}
    {density : Definition57Function
      (Definition51FullConfiguration d (p + k))}
    (operatorO1 : Definition16OperatorO1 error majorant)
    (integrals : Definition517TailMarginalIntegralBoundary
      error majorant density)
    (retained : Boltzmann.Configuration d p) :
    |definition517ActualErrorTailMarginal error density retained| ≤
      definition517PhysicalMajorantTailMarginal majorant density retained := by
  have pointwiseBound : ∀ᵐ tail : Boltzmann.Configuration d k ∂volume,
      ‖definition517ActualErrorTailIntegrand error density retained tail‖ ≤
        definition517PhysicalMajorantTailIntegrand
          majorant density retained tail := by
    filter_upwards [] with tail
    simpa only [definition517ActualErrorTailIntegrand,
      definition517PhysicalMajorantTailIntegrand, Real.norm_eq_abs] using
      operatorO1 density
        (definition517TailMarginalFullConfiguration retained tail)
  simpa only [definition517ActualErrorTailMarginal,
    definition517PhysicalMajorantTailMarginal, Real.norm_eq_abs] using
    (norm_integral_le_of_norm_le
      (f := definition517ActualErrorTailIntegrand error density retained)
      (integrals.majorant_integrable retained) pointwiseBound)

end

end Boltzmann.HardSphere

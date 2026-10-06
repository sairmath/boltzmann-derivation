module

public import Boltzmann.HardSphere.Proposition512Equation539PhysicalPaperRootRealizedRegularSupportBridge

/-!
# Off-support vanishing of the regular target term, reduced to the integrand

The support-aware regular bridge and the paper-root equation-(5.33) endpoints
both carry, as an explicit input, that the target `k`-term vanishes at every
Definition-5.11 regular class and tail count without realized source support.
This module reduces that input from an equality about a finite permutation sum
of integrals to a pointwise vanishing of the post-`L1` tail summand.

Two facts about this input are worth recording, because they are easy to
misjudge.

It is not a step of the paper.  In the locked text the sums of (5.36)-(5.38)
range over molecules that fit the ambient count, `p(M) ⊆ [s+n]`, and after the
order of summation is switched in (5.38) the inner sum simply starts at
`n = |M|_p - s`.  Nothing there asserts that a class contributes zero at a tail
count where it is unsupported; classes that do not fit are absent from the index
set rather than present with value zero.  The condition is an artifact of this
formalization's design, which sums the source over every class and tail count
and extends it by zero off realized support, and therefore needs the target
side to vanish there for the two sides to match.

It is also not derivable inside the library.  The target `k`-term is built from
the artificial Penrose family, while realized support is a property of the
ambient source data; the two are independent inputs, so no argument from
existing content can connect them.  It is a genuine compatibility hypothesis
between them.

What this module does is therefore a change of shape only: the residual
assumption no longer mentions a finite sum, an inverse factorial, a root
rescaling, or an integral.  Nothing is proved unconditionally.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false

noncomputable section

/-- The target `k`-term vanishes as soon as its post-`L1` tail summand vanishes
pointwise, for every nonroot permutation and every nonroot configuration. -/
theorem definition539PhysicalPaperRootRealizedRegularTargetKTerm_eq_zero_of_tailSummand_eq_zero
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (z : PaperConfiguration d s)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (k : ℕ)
    (vanishing : ∀ permutation nonroot,
      definition539RegularPostL1OrbitTailSummand data i penrose
        definition511Class z permutation k nonroot = 0) :
    definition539PhysicalPaperRootRealizedRegularTargetKTerm data i penrose z
      definition511Class k = 0 := by
  classical
  rw [definition539PhysicalPaperRootRealizedRegularTargetKTerm]
  refine Finset.sum_eq_zero fun permutation _ ↦ ?_
  have integral_eq_zero :
      (∫ nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
          (d := d) i definition511Class,
        definition539RegularPostL1OrbitTailSummand data i penrose
          definition511Class z permutation k nonroot ∂volume) = 0 := by
    simp only [vanishing permutation, integral_zero]
  rw [integral_eq_zero, mul_zero, mul_zero]

/-- The off-support target vanishing input, in the form the support-aware
regular bridge and the equation-(5.33) endpoints ask for, from the pointwise
vanishing of the tail summand.

This changes the shape of the assumption and nothing else.  The pointwise
statement is still an assumption, and it still relates the artificial Penrose
family to the ambient source data, which are independent inputs. -/
theorem definition539PhysicalPaperRootRealizedRegularTargetK_eq_zero_of_not_realizedSupport_of_tailSummandVanishing
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (z : PaperConfiguration d s)
    (vanishing : ∀ definition511Class k,
      ¬ Definition538PhysicalPaperRootRealizedRegularClassTailSupport sources
          definition511Class k →
        ∀ permutation nonroot,
          definition539RegularPostL1OrbitTailSummand data i penrose
            definition511Class z permutation k nonroot = 0) :
    ∀ definition511Class k,
      ¬ Definition538PhysicalPaperRootRealizedRegularClassTailSupport sources
          definition511Class k →
        definition539PhysicalPaperRootRealizedRegularTargetKTerm data i penrose
          z definition511Class k = 0 :=
  fun definition511Class k notSupported ↦
    definition539PhysicalPaperRootRealizedRegularTargetKTerm_eq_zero_of_tailSummand_eq_zero
      data i penrose z definition511Class k
      (vanishing definition511Class k notSupported)

end

end Boltzmann.HardSphere

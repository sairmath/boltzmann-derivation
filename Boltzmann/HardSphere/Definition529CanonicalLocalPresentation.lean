module

public import Boltzmann.HardSphere.Definition529AllowedPrimePairSupportLocality
public import Boltzmann.HardSphere.ExactPenroseEquation529PhysicalFrozenComplementPresentation

/-!
# Retained presentations with their locality obligation discharged

The actual pair-support theorem supplies the existing retained-coordinate
locality predicate for every supplied equation-(5.29) boundary. Its existing
bounded presentation and arbitrary frozen-complement evaluation therefore
need no further locality input. The original transport, complete certified
truncated indicator, AL-prime multiplier, charts and arbitrary ambient input
are unchanged. This is a consumer of proved locality, not a construction of
the retained boundary or identification of its certified order factor with
the literal paper order, and not a component-factorization theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

namespace Definition510Equation529RetainedBoundary

variable {d N ell s Lambda Gamma : ℕ} {two_le_Lambda : 2 ≤ Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    {base : Definition55FullOneLayerCMolecule N ell} {s_le_N : s ≤ N}
    {F : Definition510SelectionForest base s_le_N Lambda}
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)

/-- The existing bounded presentation, with its factorwise locality
obligation filled by the actual pair-support theorem rather than assumed. -/
def toBoundedCarrierExactPresentationAtProvedLocality :
    Definition510Equation529BoundedCarrierExactPresentationAt
      d N ell realization.toBoundedMolecule :=
  realization.toBoundedCarrierExactPresentationAt
    realization.allowedPrimeFactorLocality_proved

/-- The canonical presentation is the original presentation for any proof
of its old locality interface. No field or mathematical value changes. -/
theorem toBoundedCarrierExactPresentationAtProvedLocality_eq
    (locality : Definition510Equation529AllowedPrimeFactorLocality realization) :
    realization.toBoundedCarrierExactPresentationAtProvedLocality =
      realization.toBoundedCarrierExactPresentationAt locality := rfl

/-- The full original ambient artificial Penrose operator is recovered on
every frozen complementary fiber, for arbitrary ambient input, without a
separate factor-locality assumption. Its certified multipliers remain the
original ones, so no source order-factor identification is inferred. -/
theorem toBoundedCarrierExactPresentationAtProvedLocality_eq_ambient_frozenComplement
    (f : Definition57Function (Definition51FullConfiguration d N))
    (z0 : Definition51FullConfiguration d N) :
    Definition510Equation529BoundedCarrierExactPresentationAt.artificialPenroseOperator
        realization.toBoundedCarrierExactPresentationAtProvedLocality
        (fun retained => f
          (definition51MergeConfiguration
            realization.equation510Boundary.ambient.particleSet
            (realization.retainedPhaseEquiv.symm retained)
            (definition51RestrictComplementConfiguration
              realization.equation510Boundary.ambient.particleSet z0)))
        (realization.retainedPhaseEquiv
          (definition51RestrictConfiguration
            realization.equation510Boundary.ambient.particleSet z0)) =
      realization.artificialPenroseOperator f z0 :=
  realization.toBoundedCarrierExactPresentationAt_artificialPenroseOperator_eq_ambient_frozenComplement
    realization.allowedPrimeFactorLocality_proved f z0

end Definition510Equation529RetainedBoundary

end

end Boltzmann.HardSphere

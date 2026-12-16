module

public import Boltzmann.HardSphere.Definition529ActualComponentAllowedPrimeFactor
public import Boltzmann.HardSphere.Definition529AllowedPrimeOwnerProduct

/-!
# The original AL-prime multiplier as a product of actual local factors

Source boundary: Proposition 5.10, equation (5.29), and the actual
Definition-5.14 component owner partition. The input remains the existing
full equation-(5.29) retained boundary. Its original AL-prime indices are
partitioned by their proved actual owners, with both endpoint identities
retained by the constructed owner-local potential pairs.

Every factor below is the complement of genuine Definition-5.3 interaction
existence in the ACTUAL reconstructed owner component, using the SAME
truncated dynamics and full ambient initial configuration. The pointwise
factor theorem includes the neutral value one off either cluster event.
Thus this consumes actual local dynamical factors, not merely reindexing
the original ambient factors under a new name.

The fibers still contain ORIGINAL AL-prime indices. No independently
selected local AL-prime boundary, local prescribed flow, certified-order
factorization, or complete operator identity is asserted. Empty owner
fibers contribute one without an additional nonemptiness hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics Classical
open scoped BigOperators

noncomputable section

namespace Definition510Equation529RetainedBoundary

variable {N ell s d : ℕ}
    {base : Definition55FullOneLayerCMolecule N ell} {s_le_N : s ≤ N}
    {Lambda : ℕ} {two_le_Lambda : 2 ≤ Lambda} {Gamma : ℕ}
    {F : Definition510SelectionForest base s_le_N Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)
    (Hprev : Finset ℕ)

/-- The COMPLETE original multiplier is the product of genuine actual
owner-local interaction complements over its original literal owner fibers.
Both stored local raw edges and the unchanged ambient datum occur in every
factor; no local context-existence or factor-alignment premise is supplied. -/
theorem allowedPrimeNoninteractionMultiplier_eq_actualComponentFactorProduct
    (z0 : Definition51FullConfiguration d N) :
    realization.allowedPrimeNoninteractionMultiplier z0 =
      ∏ part : Option
          (Definition514SingleRoot realization.retainedExactFAtRoot Hprev),
        ∏ index : {index : Definition510AllowedPrimeIndex
            base s_le_N Lambda two_le_Lambda F //
              realization.allowedPrimeComponentPart Hprev index = part},
          let pair := realization.retainedActualComponentAllowedPrimePair Hprev index.1
          let boundary := realization.retainedActualComponentCarrierBoundary Hprev
            (realization.allowedPrimeComponentPart Hprev index.1)
          1 - penroseEventIndicator
            (∃ context : Definition57FixedInteractionContext realization.truncated
              (boundary.clusters.molecule pair.first.1)
              (boundary.clusters.molecule pair.second.1) z0,
              Definition53EdgeInteraction context.toDefinition53InteractionContext
                pair.firstEdge pair.secondEdge) := by
  classical
  rw [realization.allowedPrimeNoninteractionMultiplier_eq_ownerProduct Hprev z0]
  apply Finset.prod_congr rfl
  intro part _
  unfold allowedPrimeOwnerMultiplier
  apply Finset.prod_congr rfl
  intro index _
  exact realization.retainedActualComponentAllowedPrime_noninteractionFactor_eq
    Hprev index.1 z0

end Definition510Equation529RetainedBoundary

end

end Boltzmann.HardSphere

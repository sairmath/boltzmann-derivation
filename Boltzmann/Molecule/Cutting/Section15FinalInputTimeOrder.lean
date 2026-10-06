module

public import Boltzmann.Molecule.Definition73LebesgueTimeCarrier

/-!
# Parent-time order on the original literal input support

Source: Definition 7.3, equations (7.5)--(7.8), and the ordered-support
use in Proposition 15.1. The existing strict-domain indicator forces
child time below parent time wherever the original input is nonzero.
Its real-time zero extension retains the same times on the nonnegative
orthant; outside it the input is identically zero. This is pointwise,
not an almost-everywhere physical-trajectory assertion.

The literal specialization keeps the existing printed-minus spatial
shift, pointwise absolute density factors, exact initial-link factor,
original star-edge integrated carrier and real-time zero extension.
No scheduled/artificial reader, physical realization, new Q definition,
or equality between the separately defined plus/minus inputs is used.
This does not establish the exact-root equation (3.20) consumer bridge.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section
open Classical

/-- Any existing input supported on (7.5) retains strict original parent
order on the pointwise support of its exact real-time zero extension. -/
theorem Definition73SupportedOnStrictTimeDomain.section15RealTimeZeroExtension_support_strictOrder
    {d : ℕ} {data : MoleculeData} {tau : PositiveLayerWidth}
    {α : Type*} [Zero α] {Q : Definition73AssociatedVariables d data.incidence → α}
    (supported : Definition73SupportedOnStrictTimeDomain data tau Q) :
    ∀ z ∈ Function.support (definition73RealTimeZeroExtension Q),
      ∀ parent child, data.incidence.Parent parent child → z.2 child < z.2 parent := by
  intro z member parent child relation
  change (definition73LiftedNonnegativeTimeOrthant d data.incidence).indicator
    (fun input => Q (definition73AssociatedTimeToNNReal d data.incidence input)) z ≠ 0 at member
  have orthant := Set.mem_of_indicator_ne_zero member
  rw [Set.indicator_of_mem orthant] at member
  have domain : (definition73AssociatedTimeToNNReal d data.incidence z).2 ∈
      definition73AssociatedTimeDomain data.layers tau := by
    by_contra outside
    exact member (supported _ outside)
  have order :
      (((definition73AssociatedTimeToNNReal d data.incidence z).2 child : ℝ)) <
        ((definition73AssociatedTimeToNNReal d data.incidence z).2 parent : ℝ) := by
    exact_mod_cast domain.2 parent child relation
  have recovered := definition73AssociatedTimeCoe_toNNReal_of_mem d data.incidence z orthant
  have reads (atom : data.incidence.Atom) :
      ((definition73AssociatedTimeToNNReal d data.incidence z).2 atom : ℝ) = z.2 atom :=
    congrArg (fun input : Definition73RealAssociatedVariables d data.incidence => input.2 atom) recovered
  rw [reads child, reads parent] at order
  exact order

/-- The actual literal equation-(7.8) input supplies the parent-time
ordering required by the final partition theorem without an extra
ordered-support or arbitrary-reader premise. -/
theorem section15FinalLiteralInput_ordered
    {d : ℕ} {data : MoleculeData} {wellFormed : data.WellFormed} {epsilon : ℝ}
    (full : data.IsFull) (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon) :
    ∀ z ∈ Function.support (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input full lowestLayerPositive labels tau fA initialLinks)),
      ∀ parent child, data.incidence.Parent parent child → z.2 child ≤ z.2 parent := by
  have supported := definition73FullLiteralEquation78Input_supportedOnStrictTimeDomain
    full lowestLayerPositive labels tau fA initialLinks
  intro z member parent child relation
  exact (supported.section15RealTimeZeroExtension_support_strictOrder
    z member parent child relation).le

end
end Boltzmann.Molecule

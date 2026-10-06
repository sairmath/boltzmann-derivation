module

public import Boltzmann.Estimates.ActualReverseBranchEnergy
public import Boltzmann.Estimates.ActualDescendantGaussianProduct

/-!
# The original ancestor Gaussian velocity product

Locked arXiv:2408.07818v3, printed90--92, equations(9.84),(9.90)
and the upside-down-tree argument. The proved descendant Gaussian estimate
is applied to the literal reversed incidence and C1672's same-slot reversed
presentation, on the SAME original edge velocities. Its incident-bottom
cardinality charge is therefore exactly the original incident-TOP charge;
isolated empty ends are included only in the final nonnegative energy sum.

Original momentum and energy conservation identify the incoming product
with the outgoing product that the reversed estimate controls. The actual
regular-contact endpoint derives these hypotheses from the original serial
output and actual local energy theorem. No reversed dynamics or reversed
regular-source identity is asserted or assumed.

The explicit constant is unchanged: c = 4 + ancestorWeightConstant and
C = c * exp(2*c^3). The original ancestor-count factor and exactly one
inverse sqrt(gamma) per atom give a prefactor at least one, including the
zero-atom case. The Gaussian uses ALL ORIGINAL TOP end velocities. This
does not make that energy constant on raw-bottom fibers, introduce a
source/layer/cover premise, or prove the complete forest estimate.

This is explicitly conservation-specialized. General Proposition9.8
assumes local energy but not momentum, so its energy-only upside-down
estimate is NOT supplied by this theorem.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualAncestorGaussianProduct

open Classical
open ActualClockOrientationReversal ActualReverseBranchEnergy
open scoped BigOperators

noncomputable section

/-- The explicit upside-down Gaussian prefactor is at least one. This
needs no path, one-child, velocity, energy or source hypothesis. -/
theorem one_le_scaled_ancestor_gaussian_prefactor
    (M : RawIncidence) {gamma : ℝ}
    (gammaPositive : 0 < gamma) (gammaLeOne : gamma ≤ 1) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let C := c * Real.exp (2 * c ^ 3)
    1 ≤ (∏ atom : M.Atom, ((M.ancestorsOf atom).card : ℝ)) ^ (5 / 6 : ℝ) *
      (C / Real.sqrt gamma) ^ M.atomCount := by
  simpa only [descendantsOf_toyReverse_eq_ancestorsOf] using
    ActualDescendantGaussianProduct.one_le_scaled_descendant_gaussian_prefactor
      M.toyReverse gammaPositive gammaLeOne

/-- Original incoming relative velocities, with ancestor counts and the
original top-end Gaussian energy, under literal local conservation. -/
theorem incoming_product_le_ancestor_scaled_gaussian_of_conservation
    {d : ℕ} (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (acyclic : M.ParentAcyclic)
    (oneChild : ∀ {parent first second : M.Atom},
      M.Parent parent first → M.Parent parent second → first = second)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (velocity : M.Edge → Velocity d)
    (localMomentum : ∀ atom : M.Atom,
      velocity ((presentations atom).bottomEdgeAtSlot 0) +
          velocity ((presentations atom).bottomEdgeAtSlot 1) =
        velocity ((presentations atom).topEdgeAtSlot 0) +
          velocity ((presentations atom).topEdgeAtSlot 1))
    (localEnergy : ∀ atom : M.Atom,
      ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2)
    {gamma : ℝ} (gammaPositive : 0 < gamma) (gammaLeOne : gamma ≤ 1) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let C := c * Real.exp (2 * c ^ 3)
    (∏ atom : M.Atom, (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
      velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
      (∏ atom : M.Atom, ((M.ancestorsOf atom).card : ℝ)) ^ (5 / 6 : ℝ) *
        (C / Real.sqrt gamma) ^ M.atomCount *
          Real.exp (gamma * ∑ edge ∈ M.topEndEdges, ‖velocity edge‖ ^ 2) := by
  classical
  let reversed : M.toyReverse.Definition73AtomBranchPresentationFamily :=
    fun atom => reversePresentation (presentations atom)
  have reversedEnergy : ∀ atom : M.toyReverse.Atom,
      ‖velocity ((reversed atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((reversed atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖velocity ((reversed atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((reversed atom).topEdgeAtSlot 1)‖ ^ 2 := by
    intro atom
    change ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
        ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2 =
      ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
        ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2
    exact (localEnergy atom).symm
  have gaussian := ActualDescendantGaussianProduct.velocity_product_le_descendant_product_scaled_gaussian
    M.toyReverse (M.toyReverse_linePath hpath) (M.toyReverse_parentAcyclic acyclic)
    (oneParent_toyReverse_of_oneChild M oneChild) reversed velocity reversedEnergy
    gammaPositive gammaLeOne
  have productEqual :
      (∏ atom : M.Atom, (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
        velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) =
      ∏ atom : M.Atom, (1 + ‖velocity ((presentations atom).topEdgeAtSlot 0) -
        velocity ((presentations atom).topEdgeAtSlot 1)‖) := by
    apply Finset.prod_congr rfl
    intro atom _
    rw [relative_speed_eq_of_conservation _ _ _ _ (localMomentum atom) (localEnergy atom)]
  dsimp only
  rw [productEqual]
  change (∏ atom : M.Atom, (1 + ‖velocity ((presentations atom).topEdgeAtSlot 0) -
    velocity ((presentations atom).topEdgeAtSlot 1)‖)) ≤ _ at gaussian
  simpa only [
    descendantsOf_toyReverse_eq_ancestorsOf, RawIncidence.toyReverse_bottomEndEdges] using gaussian

/-- Actual original regular-contact states supply conservation without
extra numerical, positivity or source-law premises. The top energy is
evaluated on the same state, not treated as fixed on a bottom fiber. -/
theorem incoming_product_le_ancestor_scaled_gaussian_of_regularContact
    {d : ℕ} (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (acyclic : M.ParentAcyclic)
    (oneChild : ∀ {parent first second : M.Atom},
      M.Parent parent first → M.Parent parent second → first = second)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (regular : ∀ atom : M.Atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    {gamma : ℝ} (gammaPositive : 0 < gamma) (gammaLeOne : gamma ≤ 1) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let C := c * Real.exp (2 * c ^ 3)
    (∏ atom : M.Atom, (1 + ‖(state.1 ((presentations atom).bottomEdgeAtSlot 0)).2 -
      (state.1 ((presentations atom).bottomEdgeAtSlot 1)).2‖)) ≤
      (∏ atom : M.Atom, ((M.ancestorsOf atom).card : ℝ)) ^ (5 / 6 : ℝ) *
        (C / Real.sqrt gamma) ^ M.atomCount *
          Real.exp (gamma * ∑ edge ∈ M.topEndEdges, ‖(state.1 edge).2‖ ^ 2) := by
  have momentum (atom : M.Atom) :
      (state.1 ((presentations atom).bottomEdgeAtSlot 0)).2 +
          (state.1 ((presentations atom).bottomEdgeAtSlot 1)).2 =
        (state.1 ((presentations atom).topEdgeAtSlot 0)).2 +
          (state.1 ((presentations atom).topEdgeAtSlot 1)).2 := by
    change ((presentations atom).incomingPhasePair state.1).1.2 +
        ((presentations atom).incomingPhasePair state.1).2.2 =
      ((presentations atom).outgoingPhasePair state.1).1.2 +
        ((presentations atom).outgoingPhasePair state.1).2.2
    rw [(regular atom).2.2]
    exact (toy_definition73SerialOutput_momentum (M.atomKind atom) epsilon
      (state.2 atom, (presentations atom).incomingPhasePair state.1)).symm
  exact incoming_product_le_ancestor_scaled_gaussian_of_conservation
    M hpath acyclic oneChild presentations (fun edge => (state.1 edge).2) momentum
    (fun atom => ActualRegularLocalEnergy.local_energy_eq_of_regularContact
      (presentations atom) epsilon state (regular atom)) gammaPositive gammaLeOne

end

end Boltzmann.Molecule.ActualAncestorGaussianProduct

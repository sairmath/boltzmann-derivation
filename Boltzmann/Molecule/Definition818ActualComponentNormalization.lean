module

public import Boltzmann.Molecule.Definition818ActualComponentCarrierPartition
public import Boltzmann.Molecule.Definition73AssociatedDomainNormalization

/-!
# Printed normalization across the actual complete-component partition

Locked arXiv:2408.07818v3, Definition 8.16 and (8.7), printed page 74.
Every actual singleton complete-component restriction contributes its own
integer-power factor from (7.6). The proved carrier partition, including
isolated empty edges and all inherited fixed ends, gives the exact sum of
integer exponents and product of real factors. The components are not
replaced by atom subsets or assumed to contain atoms. This is the scalar
part of the final-component refinement, not a singular kernel identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualComponentNormalization

open Classical ActualComponentCarrierPartition
open scoped BigOperators

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)

local notation "Part" => fun component : data.incidence.MoleculeComponent =>
  MoleculeData.incidence (componentRestrictionData data wellFormed (singleton component))

/-- All actual singleton components partition the original atom carrier. -/
theorem atomCount_sum :
    (∑ component, (Part component).atomCount) = data.incidence.atomCount := by
  simpa only [Fintype.card_sigma, Identity.card] using
    Fintype.card_congr (atomSigmaEquiv data wellFormed)

/-- The original integrated-edge count retains atom-free components and
does not include any original fixed nonempty end. -/
theorem starEdges_card_sum :
    (∑ component, (Part component).starEdges.card) = data.incidence.starEdges.card := by
  simpa only [Fintype.card_sigma, fintypeCard_definition73StarEdge] using
    Fintype.card_congr (starSigmaEquiv data wellFormed)

/-- Integer subtraction and every actual component's prefactor survive
the complete partition. No natural-number subtraction is introduced. -/
theorem associatedEpsilonExponent_sum (d : ℕ) :
    (∑ component, definition73AssociatedEpsilonExponent d (Part component)) =
      definition73AssociatedEpsilonExponent d data.incidence := by
  have edges : (∑ component, ((Part component).starEdges.card : ℤ)) =
      (data.incidence.starEdges.card : ℤ) := by
    exact_mod_cast starEdges_card_sum data wellFormed
  have atoms : (∑ component, ((Part component).atomCount : ℤ)) =
      (data.incidence.atomCount : ℤ) := by
    exact_mod_cast atomCount_sum data wellFormed
  unfold definition73AssociatedEpsilonExponent
  simp only [RawIncidence.atomNumber_eq_atomCount]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, edges, atoms]

/-- Each actual complete component carries its own printed real factor.
Nonzero epsilon is the exact integer-power premise; negative nonzero
epsilon and arbitrary dimension are also retained by this algebra. -/
theorem associatedEpsilonFactor_prod (d : ℕ) {epsilon : ℝ}
    (nonzero : epsilon ≠ 0) :
    (∏ component, definition73AssociatedEpsilonFactor d (Part component) epsilon) =
      definition73AssociatedEpsilonFactor d data.incidence epsilon := by
  have multiplication (components : Finset data.incidence.MoleculeComponent) :
      (∏ component ∈ components,
        epsilon ^ definition73AssociatedEpsilonExponent d (Part component)) =
      epsilon ^ (∑ component ∈ components,
        definition73AssociatedEpsilonExponent d (Part component)) := by
    induction components using Finset.induction_on with
    | empty => simp
    | @insert component components absent induction =>
        rw [Finset.prod_insert absent, Finset.sum_insert absent, induction,
          zpow_add₀ nonzero]
  exact (multiplication Finset.univ).trans
    (congrArg (fun exponent : ℤ => epsilon ^ exponent)
      (associatedEpsilonExponent_sum data wellFormed d))

end

end Boltzmann.Molecule.ActualComponentNormalization

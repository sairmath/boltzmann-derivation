module

public import Boltzmann.Estimates.ActualOutgoingDescendantProduct
public import Boltzmann.Estimates.ActualReverseBranchEnergy

/-!
# Original ancestor subquadratic product with energy alone

Locked arXiv:2408.07818v3, printed91--94, equations(9.90),(9.96).
Keep the 4/3 end exponent until the paper's recollision and layer steps.
The proved outgoing descendant estimate is applied to the literal reversed
incidence. Its outgoing slots are the original incoming slots. Unlike the
older conservation-specialized reverse theorem, this needs no momentum or
equality of the two relative speeds at an atom. Only local energy is used.

The sum is on incident ORIGINAL top ends, so isolated empty ends are not
charged. All original carriers, velocities and actual ancestor counts are
unchanged. This is a one-child estimate, not an assumed forest partition
or the completed recollision/multilayer Proposition9.8.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualAncestorSubquadraticProduct

open Classical
open ActualClockOrientationReversal ActualReverseBranchEnergy
open scoped BigOperators

noncomputable section

/-- The original incoming product on an upside-down block has the literal
4/3 controlled-top exponent using energy only, with the same count product
as its projected clock estimate. -/
theorem incoming_product_le_incident_ancestor_product_exp_of_energy
    {d : ℕ} (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (acyclic : M.ParentAcyclic)
    (oneChild : ∀ {parent first second : M.Atom},
      M.Parent parent first → M.Parent parent second → first = second)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (velocity : M.Edge → Velocity d)
    (localEnergy : ∀ atom : M.Atom,
      ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2) :
    (∏ atom : M.Atom, (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
      velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
      (∏ atom : M.Atom, ((M.ancestorsOf atom).card : ℝ)) ^ (5 / 6 : ℝ) *
        (4 + ActualAncestorWeightSummability.ancestorWeightConstant) ^ M.atomCount *
        Real.exp ((4 + ActualAncestorWeightSummability.ancestorWeightConstant) *
          ∑ edge ∈ M.topEndEdges.filter (fun edge =>
            ∃ atom : M.Atom, M.EdgeAtAtomOnSide atom .top edge),
            ‖velocity edge‖ ^ (4 / 3 : ℝ)) := by
  let reversed : M.toyReverse.Definition73AtomBranchPresentationFamily :=
    fun atom => reversePresentation (presentations atom)
  have reversedEnergy : ∀ atom : M.toyReverse.Atom,
      ‖velocity ((reversed atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((reversed atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖velocity ((reversed atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((reversed atom).topEdgeAtSlot 1)‖ ^ 2 := by
    intro atom
    exact (localEnergy atom).symm
  have estimate :=
    ActualOutgoingDescendantProduct.outgoing_velocity_product_le_incident_descendant_product_exp
      M.toyReverse (M.toyReverse_linePath hpath) (M.toyReverse_parentAcyclic acyclic)
      (oneParent_toyReverse_of_oneChild M oneChild) reversed velocity reversedEnergy
  change (∏ atom : M.Atom, (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
    velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤ _ at estimate
  simpa only [descendantsOf_toyReverse_eq_ancestorsOf,
    RawIncidence.toyReverse_bottomEndEdges, RawIncidence.toyReverse_edgeAtAtomOnSide,
    Side.toyReverse] using estimate

end

end Boltzmann.Molecule.ActualAncestorSubquadraticProduct

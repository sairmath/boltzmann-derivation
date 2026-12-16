module

public import Boltzmann.Molecule.Cutting.Section15BadPrefixErrorHistory

/-!
# The error-domain adapter to the actual first bad E prefix

Source: Definition 4.6, equations (4.5)--(4.6), and Section 15. Genuine
error membership supplies the actual-word violation through proved local
component transport and the original label-fibre partition. The existing
first-bad construction then proves the rank/particle alternative on the
same E trajectory, without a selected-rank-window hypothesis.

Pointwise endpoint noncontact, regularity, N >= 1 and the supplied current
Definition46Context remain explicit. That global context has the known
first-band semantic obstruction (in particular for N = 2); this adapter
does not construct or repair it and is not an unconditional closure claim.
No AE fact, arbitrary error function or source/oracle equality is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
noncomputable section
open Classical Boltzmann.Molecule Boltzmann.Combinatorics
open scoped NNReal

/-- Primary local source theorem: failure of the ORIGINAL partition
condition on ONE genuine endpoint witness selects a real first bad E
event. No globally sound oracle or Definition46Context is assumed. -/
theorem section15HistoryWitness_error_first_bad_prefix
    {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N} {tau query : ℝ≥0}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
    (view : Definition43CMoleculePrefixView N)
    (witness : Definition43HistoryReductionWitness (tau := tau) (certificate.history query) view)
    (noTerminal : ∀ extension : RawTrajectory d N,
      restrictTrajectory extension query = (certificate.history query).1 →
        ¬ CollisionAt epsilon extension query)
    (Lambda Gamma : ℕ) (nonempty : 1 ≤ N)
    (lambdaPositive : 1 ≤ Lambda) (gammaPositive : 1 ≤ Gamma)
    (error : ¬ Nonempty (Definition46ClusterPartitionWitness Lambda Gamma view)) :
    ∃ index : Fin regular.strictPastCollisionCount,
      regular.strictPastCollisionTime index < query ∧
      (∃ normal : Velocity d, CollisionAtPair epsilon certificate.trajectory
        (regular.strictPastCollisionTime index)
        (regular.strictPastCollisionOrderedPair index).1.1
        (regular.strictPastCollisionOrderedPair index).1.2 normal) ∧
      (∀ earlier ≤ index.val,
        (orderedPhysicalCollisionWordGraph
          (regular.strictPastCollisionOrderedPairs.take earlier)).Section15ComponentCaps Lambda Gamma) ∧
      let graph := orderedPhysicalCollisionWordGraph
        (regular.strictPastCollisionOrderedPairs.take (index.val + 1))
      let particle := (regular.strictPastCollisionOrderedPair index).1.1
      Fintype.card (graph.ComponentVertex (graph.componentOf particle)) ≤ 2 * Lambda ∧
        (graph.componentSubgraph (graph.componentOf particle)).circuitRank ≤ 2 * (Gamma : ℤ) ∧
        (Lambda < Fintype.card (graph.ComponentVertex (graph.componentOf particle)) ∨
          (Gamma : ℤ) < (graph.componentSubgraph (graph.componentOf particle)).circuitRank) := by
  exact section15ExtendedHistory_first_bad_prefix certificate regular Lambda Gamma
    lambdaPositive gammaPositive
    (section15HistoryWitness_error_actual_word_bad regular (certificate.history query) rfl
      view witness noTerminal Lambda Gamma nonempty lambdaPositive error)

/-- The actual selected E event and both proved doubled component bounds
follow from the original error set, subject to the stated source conditions. -/
theorem section15Definition46Error_first_bad_prefix
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (context : Definition46Context d N epsilon tau Lambda Gamma)
    (initial : Configuration d N) (nonempty : 1 ≤ N)
    (lambdaPositive : 1 ≤ Lambda) (gammaPositive : 1 ≤ Gamma)
    (regular : RegularTrajectoryOn epsilon
      (context.extendedRealization.certificate initial).trajectory tau)
    (noContact : ∀ first second : Fin N,
      dist (position ((context.extendedRealization.certificate initial).trajectory tau first))
        (position ((context.extendedRealization.certificate initial).trajectory tau second)) ≠ epsilon)
    (error : initial ∈ definition46ErrorDomain context) :
    ∃ index : Fin regular.strictPastCollisionCount,
      regular.strictPastCollisionTime index < tau ∧
      (∃ normal : Velocity d, CollisionAtPair epsilon
        (context.extendedRealization.certificate initial).trajectory
        (regular.strictPastCollisionTime index)
        (regular.strictPastCollisionOrderedPair index).1.1
        (regular.strictPastCollisionOrderedPair index).1.2 normal) ∧
      (∀ earlier ≤ index.val,
        (orderedPhysicalCollisionWordGraph
          (regular.strictPastCollisionOrderedPairs.take earlier)).Section15ComponentCaps Lambda Gamma) ∧
      let graph := orderedPhysicalCollisionWordGraph
        (regular.strictPastCollisionOrderedPairs.take (index.val + 1))
      let particle := (regular.strictPastCollisionOrderedPair index).1.1
      Fintype.card (graph.ComponentVertex (graph.componentOf particle)) ≤ 2 * Lambda ∧
        (graph.componentSubgraph (graph.componentOf particle)).circuitRank ≤ 2 * (Gamma : ℤ) ∧
        (Lambda < Fintype.card (graph.ComponentVertex (graph.componentOf particle)) ∨
          (Gamma : ℤ) < (graph.componentSubgraph (graph.componentOf particle)).circuitRank) := by
  exact section15ExtendedHistory_first_bad_prefix
    (context.extendedRealization.certificate initial) regular Lambda Gamma
    lambdaPositive gammaPositive
    (section15Definition46Error_actual_word_bad_of_noContact context initial nonempty
      lambdaPositive regular noContact error)

end
end Boltzmann.HardSphere

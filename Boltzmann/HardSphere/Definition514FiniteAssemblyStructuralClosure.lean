module

public import Boltzmann.HardSphere.Definition514DisjointUnionExactForest
public import Boltzmann.HardSphere.Definition514DisjointUnionExactBounds
public import Boltzmann.HardSphere.Definition514DisjointUnionExactClusterBounds

/-!
# Unconditional exact structural closure of the actual finite assembly

Proposition 5.16, equations (5.61)--(5.64), assembles a retained exact
representative with independently chosen single-root representatives.
The existing construction already supplies literal labels, disjointness,
all five finite carriers and their embeddings. This file proves the four
remaining structural clauses for that very construction, by its actual
nonempty nodup list recursion. It does not assert them for an arbitrary
record satisfying only the carrier/count interface.

The result constructs the existing structural-closure certificate without
any new hypothesis, and hence qualifies the actual assembled molecule as
an exact Definition-5.7 representative at the original root set Q.
Canonical decoder recovery and physical Penrose factorization remain
separate; no equation-(5.61) summation identity is claimed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

private def definition514AssemblyStructuralPredicates
    (parameters : Definition57Parameters) (M : LabeledMolecule) : Prop :=
  (∀ component : Definition57ExactComponent M,
    Definition57ExactComponentContainsRoot M component) ∧
  Definition57ExactEveryClusterWithinBounds parameters M ∧
  Definition57ExactClusterGraphIsForest M ∧
  (∀ component : Definition57ExactComponent M,
    definition57ExactComponentClusterNumber M component < parameters.Lambda)

private theorem definition514_actualFiniteAssembly_structural
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (parts : List (Definition514Equation561Component rhs.classChoice))
    (hnonempty : parts ≠ []) (hnodup : parts.Nodup) :
    definition514AssemblyStructuralPredicates parameters
      (definition514Equation561FiniteAssemblyStateOfList realization
        parts hnonempty hnodup).molecule := by
  revert hnonempty hnodup
  induction parts with
  | nil =>
      intro hnonempty _
      exact False.elim (hnonempty rfl)
  | cons head tail ih =>
      intro hnonempty hnodup
      have headExact := definition514Equation561AllocatedComponent_exact
        realization head
      have headGood : definition514AssemblyStructuralPredicates parameters
          (definition514Equation561AllocatedComponent realization head) :=
        ⟨headExact.1.2.2.2.1, headExact.1.2.2.2.2.1,
          headExact.1.2.2.2.2.2, headExact.2⟩
      cases tail with
      | nil => exact headGood
      | cons second tail =>
          let tailState := definition514Equation561FiniteAssemblyStateOfList
            realization (second :: tail) (by simp) (List.nodup_cons.1 hnodup).2
          have tailGood : definition514AssemblyStructuralPredicates parameters
              tailState.molecule :=
            ih (by simp) (List.nodup_cons.1 hnodup).2
          let headMolecule := definition514Equation561AllocatedComponent
            realization head
          have boundsEq : headMolecule.data.layers.bounds =
              tailState.molecule.data.layers.bounds :=
            (definition514Equation561AllocatedComponent_bounds realization head).trans
              tailState.bounds_eq.symm
          have labelsDisjoint : Disjoint headMolecule.labels.labelSet
              tailState.molecule.labels.labelSet := by
            rw [tailState.labelSet_eq]
            exact definition514Equation561AllocatedComponent_disjoint_tailUnion
              realization head (second :: tail) (List.nodup_cons.1 hnodup).1
          change definition514AssemblyStructuralPredicates parameters
            (LabeledMolecule.disjointUnion headMolecule tailState.molecule
              boundsEq labelsDisjoint)
          exact ⟨
            definition514LabeledDisjointUnion_everyExactComponentContainsRoot
              headMolecule tailState.molecule boundsEq labelsDisjoint
              headGood.1 tailGood.1,
            definition57ExactEveryClusterWithinBounds_disjointUnion parameters
              headMolecule tailState.molecule boundsEq labelsDisjoint
              headGood.2.1 tailGood.2.1,
            definition57ExactClusterGraphIsForest_disjointUnion
              headMolecule tailState.molecule boundsEq labelsDisjoint
              headGood.2.2.1 tailGood.2.2.1,
            definition514LabeledDisjointUnion_exactComponentClusterNumber_lt
              headMolecule tailState.molecule boundsEq labelsDisjoint parameters.Lambda
              headGood.2.2.2 tailGood.2.2.2⟩

/-- The existing actual independent-RHS assembly satisfies all four
previously explicit structural closure obligations, without an additional
cluster, root, forest, or cap hypothesis. -/
theorem definition514Equation561FiniteAssembly_structuralClosure
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    Definition514Equation561FiniteAssemblyStructuralClosure realization := by
  have good := definition514_actualFiniteAssembly_structural realization
    rhs.componentOrder (definition514Equation561ComponentOrder_nonempty rhs)
    rhs.componentOrder_nodup
  exact ⟨good.1, good.2.1, good.2.2.1, good.2.2.2⟩

/-- The actual finite assembly is an exact Definition-5.7 representative
at the original literal root set Q. This discharges structural membership,
not canonical decoder recovery or analytic factorization. -/
theorem definition514Equation561Assembled_exact
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    Definition57ExactIsFRepresentativeAtRoot parameters ell Q
      (definition514Equation561AssembledMolecule realization) :=
  definition514Equation561Assembled_exact_of_structuralClosure realization
    (definition514Equation561FiniteAssembly_structuralClosure realization)

end

end Boltzmann.HardSphere

module

public import Boltzmann.HardSphere.Proposition512Equation537Definition511TailFibers

/-!
# Strict physical pair classes indexed through equation (5.37)

The physical equation-(5.17) series is indexed by strict retained/discarded
pair classes.  Equation (5.37) first fixes the Definition-5.11 class of the
retained molecule and then chooses its nonroot labels from the ambient tail.

This file composes the three exact fiber decompositions already available:

* a pair class is a retained class and a point of its discarded-complement
  fiber;
* a retained class is a Definition-5.11 class and a point of the strict
  projection fiber;
* that strict projection fiber is a physical tail subset and a point of its
  residual placement fiber.

The resulting equivalences and `tsum` formulas retain both unresolved
fibers.  In particular, they do not assume that every admissible tail subset
is realized, that a realized placement is unique, or that the discarded
complement series has already collapsed to a partial-flow operator.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

noncomputable section

/-! ## Complete regular and error index families -/

/-- The complete fixed-ambient index obtained from a strict regular physical
pair after exposing its Definition-5.11 class, tail subset, residual strict
placement, and genuine discarded-complement fiber. -/
abbrev Definition537PhysicalRegularPairTailFiberIndex
    (n ell s : ℕ) (parameters : Definition57Parameters) :=
  Σ definition511Class : Definition511F parameters ell s,
    Σ subset : Definition537PhysicalRegularAdmissibleTailSubset
        n definition511Class,
      Σ placement : Definition537PhysicalRegularTailPlacementFiber subset,
        Definition510Equation517PhysicalRegularDiscardedComplementFiber
          placement.1.1

/-- The analogous complete fixed-ambient index for the exact-error branch. -/
abbrev Definition537PhysicalErrorPairTailFiberIndex
    (n ell s : ℕ) (parameters : Definition57Parameters) :=
  Σ definition511Class : Definition511FError parameters ell s,
    Σ subset : Definition537PhysicalErrorAdmissibleTailSubset
        n definition511Class,
      Σ placement : Definition537PhysicalErrorTailPlacementFiber subset,
        Definition510Equation517PhysicalErrorDiscardedComplementFiber
          placement.1.1

/-! ## The exact lower bound carried by every tail subset -/

/-- Every regular admissible tail subset certifies the lower bound
`|M|_p - s <= n` which becomes the lower limit in equation (5.38). -/
theorem definition537_regularDefinition511_nonroot_le_ambientTail
    {parameters : Definition57Parameters} {ell s n : ℕ}
    {definition511Class : Definition511F parameters ell s}
    (subset : Definition537PhysicalRegularAdmissibleTailSubset
      n definition511Class) :
    definition537Definition511FParticleCount definition511Class - s ≤ n := by
  calc
    definition537Definition511FParticleCount definition511Class - s =
        subset.1.card :=
      ((definition537_mem_nonrootPowersetCard_iff subset.1).mp subset.2).symm
    _ ≤ Fintype.card (Fin n) := subset.1.card_le_univ
    _ = n := Fintype.card_fin n

/-- Every exact-error admissible tail subset carries the same paper lower
bound with the error-class particle count. -/
theorem definition537_errorDefinition511_nonroot_le_ambientTail
    {parameters : Definition57Parameters} {ell s n : ℕ}
    {definition511Class : Definition511FError parameters ell s}
    (subset : Definition537PhysicalErrorAdmissibleTailSubset
      n definition511Class) :
    definition537Definition511FErrorParticleCount definition511Class - s ≤ n := by
  calc
    definition537Definition511FErrorParticleCount definition511Class - s =
        subset.1.card :=
      ((definition537_mem_nonrootPowersetCard_iff subset.1).mp subset.2).symm
    _ ≤ Fintype.card (Fin n) := subset.1.card_le_univ
    _ = n := Fintype.card_fin n

/-! ## Canonical equivalences -/

/-- Exact decomposition of every strict regular pair class through all
index layers used before the finite subset normalization in equation (5.37). -/
def definition537PhysicalRegularPairTailFiberEquiv
    (n ell s : ℕ) (parameters : Definition57Parameters) :
    Definition510Equation526PhysicalRegularPairClass
        (s + n) ell s parameters ≃
      Definition537PhysicalRegularPairTailFiberIndex n ell s parameters where
  toFun pair := by
    let retained :=
      definition510Equation517PhysicalRegularPairToRetainedClass pair
    let definition511Class :=
      definition510Equation517PhysicalRegularRetainedClassToDefinition511F
        retained
    let definition511Fiber :
        Definition510Equation517PhysicalRegularRetainedDefinition511Fiber
          (N := s + n) definition511Class :=
      ⟨retained, rfl⟩
    let subset :=
      definition537PhysicalRegularDefinition511FiberToTailSubset
        definition511Fiber
    exact ⟨definition511Class, subset, ⟨definition511Fiber, rfl⟩, ⟨pair, rfl⟩⟩
  invFun indexed := indexed.2.2.2.1
  left_inv pair := rfl
  right_inv indexed := by
    rcases indexed with
      ⟨definition511Class, subset, ⟨definition511Fiber, subset_eq⟩,
        ⟨pair, retained_eq⟩⟩
    rcases definition511Fiber with ⟨retained, definition511_eq⟩
    change
      definition510Equation517PhysicalRegularPairToRetainedClass pair =
        retained at retained_eq
    subst retained
    subst definition511Class
    subst subset
    rfl

/-- Exact decomposition of every strict exact-error pair class through the
corresponding Definition-5.11 and physical-tail fibers. -/
def definition537PhysicalErrorPairTailFiberEquiv
    (n ell s : ℕ) (parameters : Definition57Parameters) :
    Definition510Equation526PhysicalErrorPairClass
        (s + n) ell s parameters ≃
      Definition537PhysicalErrorPairTailFiberIndex n ell s parameters where
  toFun pair := by
    let retained :=
      definition510Equation517PhysicalErrorPairToRetainedClass pair
    let definition511Class :=
      definition510Equation517PhysicalErrorRetainedClassToDefinition511FError
        retained
    let definition511Fiber :
        Definition510Equation517PhysicalErrorRetainedDefinition511Fiber
          (N := s + n) definition511Class :=
      ⟨retained, rfl⟩
    let subset :=
      definition537PhysicalErrorDefinition511FiberToTailSubset
        definition511Fiber
    exact ⟨definition511Class, subset, ⟨definition511Fiber, rfl⟩, ⟨pair, rfl⟩⟩
  invFun indexed := indexed.2.2.2.1
  left_inv pair := rfl
  right_inv indexed := by
    rcases indexed with
      ⟨definition511Class, subset, ⟨definition511Fiber, subset_eq⟩,
        ⟨pair, retained_eq⟩⟩
    rcases definition511Fiber with ⟨retained, definition511_eq⟩
    change
      definition510Equation517PhysicalErrorPairToRetainedClass pair =
        retained at retained_eq
    subst retained
    subst definition511Class
    subst subset
    rfl

/-! ## Exact convergent series reindexing -/

/-- A convergent strict regular pair sum is exactly the four-level iterated
sum over Definition-5.11 classes, admissible tail subsets, residual strict
placements, and genuine discarded-complement fibers. -/
theorem definition537_tsum_regularPhysicalPair_eq_tailFibers
    {n ell s : ℕ} {parameters : Definition57Parameters}
    (term : Definition510Equation526PhysicalRegularPairClass
      (s + n) ell s parameters → ℝ)
    (summable : Summable term) :
    (∑' pair, term pair) =
      ∑' definition511Class : Definition511F parameters ell s,
        ∑' subset : Definition537PhysicalRegularAdmissibleTailSubset
            n definition511Class,
          ∑' placement : Definition537PhysicalRegularTailPlacementFiber subset,
            ∑' complement :
                Definition510Equation517PhysicalRegularDiscardedComplementFiber
                  placement.1.1,
              term complement.1 := by
  let reindex := definition537PhysicalRegularPairTailFiberEquiv
    n ell s parameters
  have indexedSummable :
      Summable (fun indexed ↦ term (reindex.symm indexed)) :=
    reindex.symm.summable_iff.mpr summable
  calc
    (∑' pair, term pair) =
        ∑' indexed, term (reindex.symm indexed) :=
      (reindex.symm.tsum_eq term).symm
    _ = ∑' definition511Class,
          ∑' tailIndexed,
            term (reindex.symm ⟨definition511Class, tailIndexed⟩) :=
      indexedSummable.tsum_sigma
    _ = ∑' definition511Class,
          ∑' subset,
            ∑' placementAndComplement,
              term (reindex.symm
                ⟨definition511Class, subset, placementAndComplement⟩) := by
      apply tsum_congr
      intro definition511Class
      exact (indexedSummable.sigma_factor definition511Class).tsum_sigma
    _ = ∑' definition511Class,
          ∑' subset,
            ∑' placement,
              ∑' complement,
                term (reindex.symm
                  ⟨definition511Class, subset, placement, complement⟩) := by
      apply tsum_congr
      intro definition511Class
      apply tsum_congr
      intro subset
      exact ((indexedSummable.sigma_factor definition511Class).sigma_factor
        subset).tsum_sigma
    _ = ∑' definition511Class : Definition511F parameters ell s,
          ∑' subset : Definition537PhysicalRegularAdmissibleTailSubset
              n definition511Class,
            ∑' placement :
                Definition537PhysicalRegularTailPlacementFiber subset,
              ∑' complement :
                  Definition510Equation517PhysicalRegularDiscardedComplementFiber
                    placement.1.1,
                term complement.1 := by
      rfl

/-- The corresponding exact four-level reindexing for the strict error
pair sum. -/
theorem definition537_tsum_errorPhysicalPair_eq_tailFibers
    {n ell s : ℕ} {parameters : Definition57Parameters}
    (term : Definition510Equation526PhysicalErrorPairClass
      (s + n) ell s parameters → ℝ)
    (summable : Summable term) :
    (∑' pair, term pair) =
      ∑' definition511Class : Definition511FError parameters ell s,
        ∑' subset : Definition537PhysicalErrorAdmissibleTailSubset
            n definition511Class,
          ∑' placement : Definition537PhysicalErrorTailPlacementFiber subset,
            ∑' complement :
                Definition510Equation517PhysicalErrorDiscardedComplementFiber
                  placement.1.1,
              term complement.1 := by
  let reindex := definition537PhysicalErrorPairTailFiberEquiv
    n ell s parameters
  have indexedSummable :
      Summable (fun indexed ↦ term (reindex.symm indexed)) :=
    reindex.symm.summable_iff.mpr summable
  calc
    (∑' pair, term pair) =
        ∑' indexed, term (reindex.symm indexed) :=
      (reindex.symm.tsum_eq term).symm
    _ = ∑' definition511Class,
          ∑' tailIndexed,
            term (reindex.symm ⟨definition511Class, tailIndexed⟩) :=
      indexedSummable.tsum_sigma
    _ = ∑' definition511Class,
          ∑' subset,
            ∑' placementAndComplement,
              term (reindex.symm
                ⟨definition511Class, subset, placementAndComplement⟩) := by
      apply tsum_congr
      intro definition511Class
      exact (indexedSummable.sigma_factor definition511Class).tsum_sigma
    _ = ∑' definition511Class,
          ∑' subset,
            ∑' placement,
              ∑' complement,
                term (reindex.symm
                  ⟨definition511Class, subset, placement, complement⟩) := by
      apply tsum_congr
      intro definition511Class
      apply tsum_congr
      intro subset
      exact ((indexedSummable.sigma_factor definition511Class).sigma_factor
        subset).tsum_sigma
    _ = ∑' definition511Class : Definition511FError parameters ell s,
          ∑' subset : Definition537PhysicalErrorAdmissibleTailSubset
              n definition511Class,
            ∑' placement : Definition537PhysicalErrorTailPlacementFiber subset,
              ∑' complement :
                  Definition510Equation517PhysicalErrorDiscardedComplementFiber
                    placement.1.1,
                term complement.1 := by
      rfl

end

end Boltzmann.HardSphere

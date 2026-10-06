module

public import Boltzmann.HardSphere.Proposition512Equation537PhysicalTailSubsets
public import Boltzmann.HardSphere.Proposition512Equation537RetainedDefinition511Fibers

/-!
# Definition-5.11 fibers reindexed by physical tail subsets

The strict retained quotient remembers all physical labels, while Definition
5.11 forgets nonroot label placement.  The preceding modules construct the
honest fiber of this forgetful projection and the canonical retained nonroot
subset of the ambient tail carrier.

This file combines those constructions.  For each Definition-5.11 class, it
maps its strict retained fiber to the exact fixed-cardinality powerset used in
equation (5.37), and then decomposes that fiber as a sigma type over the
powerset and the actual residual fiber of this map.  Empty powerset fibers are
allowed.  Thus the construction is a genuine reindexing, not a claim that
every subset is realized uniquely.

The final `tsum` theorems retain the residual fiber.  Collapsing it requires
the still-missing physical relabeling/orbit analysis and term invariance.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

noncomputable section

/-! ## Particle count on Definition-5.11 classes -/

/-- The intrinsic particle-line count of a regular Definition-5.11 class. -/
def definition537Definition511FParticleCount
    {parameters : Definition57Parameters} {ell s : ℕ}
    (definition511Class : Definition511F parameters ell s) : ℕ :=
  Quotient.liftOn definition511Class
    (fun representative ↦
      representative.1.data.incidence.particleLineNumber)
    (by
      intro first second equivalent
      rcases equivalent with ⟨iso⟩
      exact iso.dataIso.particleLineNumber_eq.symm)

/-- The intrinsic particle-line count of an exact-error Definition-5.11
class. -/
def definition537Definition511FErrorParticleCount
    {parameters : Definition57Parameters} {ell s : ℕ}
    (definition511Class : Definition511FError parameters ell s) : ℕ :=
  Quotient.liftOn definition511Class
    (fun representative ↦
      representative.1.data.incidence.particleLineNumber)
    (by
      intro first second equivalent
      rcases equivalent with ⟨iso⟩
      exact iso.dataIso.particleLineNumber_eq.symm)

@[simp]
theorem definition537Definition511FParticleCount_mk
    {parameters : Definition57Parameters} {ell s : ℕ}
    (representative : Definition57ExactF parameters ell s) :
    definition537Definition511FParticleCount
        (definition511FClass parameters ell s representative) =
      representative.1.data.incidence.particleLineNumber :=
  rfl

@[simp]
theorem definition537Definition511FErrorParticleCount_mk
    {parameters : Definition57Parameters} {ell s : ℕ}
    (representative : Definition57ExactFError parameters ell s) :
    definition537Definition511FErrorParticleCount
        (definition511FErrorClass parameters ell s representative) =
      representative.1.data.incidence.particleLineNumber :=
  rfl

/-- The regular strict-retained projection preserves the intrinsic particle
count. -/
theorem
    definition537_physicalRegularRetainedParticleCount_eq_definition511
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRegularRetainedClass
      N ell s parameters) :
    definition537PhysicalRetainedParticleCount retained.1 =
      definition537Definition511FParticleCount
        (definition510Equation517PhysicalRegularRetainedClassToDefinition511F
          retained) := by
  let branchEquiv :=
    definition510Equation517PhysicalRegularRetainedClassRepresentativeEquiv
      N ell s parameters
  have representative_identity : ∀ quotientRepresentative,
      definition537PhysicalRetainedParticleCount
          (branchEquiv.symm quotientRepresentative).1 =
        definition537Definition511FParticleCount
          (definition510Equation517PhysicalRegularRetainedClassToDefinition511F
            (branchEquiv.symm quotientRepresentative)) := by
    intro quotientRepresentative
    refine Quotient.inductionOn quotientRepresentative ?_
    intro representative
    rfl
  simpa [branchEquiv] using representative_identity (branchEquiv retained)

/-- The exact-error strict-retained projection preserves the intrinsic
particle count. -/
theorem
    definition537_physicalErrorRetainedParticleCount_eq_definition511
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalErrorRetainedClass
      N ell s parameters) :
    definition537PhysicalRetainedParticleCount retained.1 =
      definition537Definition511FErrorParticleCount
        (definition510Equation517PhysicalErrorRetainedClassToDefinition511FError
          retained) := by
  let branchEquiv :=
    definition510Equation517PhysicalErrorRetainedClassRepresentativeEquiv
      N ell s parameters
  have representative_identity : ∀ quotientRepresentative,
      definition537PhysicalRetainedParticleCount
          (branchEquiv.symm quotientRepresentative).1 =
        definition537Definition511FErrorParticleCount
          (definition510Equation517PhysicalErrorRetainedClassToDefinition511FError
            (branchEquiv.symm quotientRepresentative)) := by
    intro quotientRepresentative
    refine Quotient.inductionOn quotientRepresentative ?_
    intro representative
    rfl
  simpa [branchEquiv] using representative_identity (branchEquiv retained)

/-! ## Regular Definition-5.11 fibers over tail subsets -/

/-- The exact fixed-cardinality tail-subset family associated with one
regular Definition-5.11 class in an ambient sector `s + n`. -/
abbrev Definition537PhysicalRegularAdmissibleTailSubset
    {parameters : Definition57Parameters} {ell s : ℕ} (n : ℕ)
    (definition511Class : Definition511F parameters ell s) :=
  {subset : Finset (Fin n) //
    subset ∈ Finset.powersetCard
      (definition537Definition511FParticleCount definition511Class - s)
      (Finset.univ : Finset (Fin n))}

/-- The tail subset carried by one point of a regular strict-retained fiber
over Definition 5.11. -/
def definition537PhysicalRegularDefinition511FiberToTailSubset
    {parameters : Definition57Parameters} {ell s n : ℕ}
    {definition511Class : Definition511F parameters ell s}
    (fiber :
      Definition510Equation517PhysicalRegularRetainedDefinition511Fiber
        (N := s + n) definition511Class) :
    Definition537PhysicalRegularAdmissibleTailSubset n definition511Class :=
  ⟨definition537PhysicalNonrootTailSubset fiber.1.1, by
    rw [definition537_mem_nonrootPowersetCard_iff,
      definition537PhysicalNonrootTailSubset_card,
      definition537_physicalRegularRetainedParticleCount_eq_definition511,
      fiber.2]⟩

/-- The actual residual regular fiber over one admissible physical tail
subset.  It retains all strict information not determined by that subset. -/
abbrev Definition537PhysicalRegularTailPlacementFiber
    {parameters : Definition57Parameters} {ell s n : ℕ}
    {definition511Class : Definition511F parameters ell s}
    (subset :
      Definition537PhysicalRegularAdmissibleTailSubset n definition511Class) :=
  {fiber :
      Definition510Equation517PhysicalRegularRetainedDefinition511Fiber
        (N := s + n) definition511Class //
    definition537PhysicalRegularDefinition511FiberToTailSubset fiber = subset}

/-- A regular strict-retained Definition-5.11 fiber is canonically a tail
subset together with a point of its honest residual placement fiber. -/
def definition537PhysicalRegularDefinition511TailFiberEquiv
    {parameters : Definition57Parameters} {ell s : ℕ} (n : ℕ)
    (definition511Class : Definition511F parameters ell s) :
    Definition510Equation517PhysicalRegularRetainedDefinition511Fiber
        (N := s + n) definition511Class ≃
      Σ subset :
          Definition537PhysicalRegularAdmissibleTailSubset n definition511Class,
        Definition537PhysicalRegularTailPlacementFiber subset where
  toFun fiber :=
    ⟨definition537PhysicalRegularDefinition511FiberToTailSubset fiber,
      ⟨fiber, rfl⟩⟩
  invFun indexed := indexed.2.1
  left_inv fiber := rfl
  right_inv indexed := by
    rcases indexed with ⟨subset, ⟨fiber, projected⟩⟩
    subst subset
    rfl

/-- Exact convergent reindexing of a regular Definition-5.11 fiber sum over
physical tail subsets and their unresolved residual placement fibers. -/
theorem definition537_tsum_regularDefinition511Fiber_eq_tailSigma
    {parameters : Definition57Parameters} {ell s n : ℕ}
    (definition511Class : Definition511F parameters ell s)
    (term :
      Definition510Equation517PhysicalRegularRetainedDefinition511Fiber
        (N := s + n) definition511Class → ℝ)
    (summable : Summable term) :
    (∑' fiber, term fiber) =
      ∑' subset :
          Definition537PhysicalRegularAdmissibleTailSubset n definition511Class,
        ∑' residual : Definition537PhysicalRegularTailPlacementFiber subset,
          term residual.1 := by
  let reindex := definition537PhysicalRegularDefinition511TailFiberEquiv
    n definition511Class
  have sigmaSummable : Summable (fun indexed ↦ term (reindex.symm indexed)) :=
    reindex.symm.summable_iff.mpr summable
  calc
    (∑' fiber, term fiber) =
        ∑' indexed, term (reindex.symm indexed) :=
      (reindex.symm.tsum_eq term).symm
    _ = ∑' subset, ∑' residual,
          term (reindex.symm ⟨subset, residual⟩) :=
      sigmaSummable.tsum_sigma
    _ = ∑' subset :
          Definition537PhysicalRegularAdmissibleTailSubset n definition511Class,
        ∑' residual : Definition537PhysicalRegularTailPlacementFiber subset,
          term residual.1 := by
      rfl

/-! ## Exact-error Definition-5.11 fibers over tail subsets -/

/-- The exact fixed-cardinality tail-subset family associated with one
Definition-5.11 exact-error class. -/
abbrev Definition537PhysicalErrorAdmissibleTailSubset
    {parameters : Definition57Parameters} {ell s : ℕ} (n : ℕ)
    (definition511Class : Definition511FError parameters ell s) :=
  {subset : Finset (Fin n) //
    subset ∈ Finset.powersetCard
      (definition537Definition511FErrorParticleCount definition511Class - s)
      (Finset.univ : Finset (Fin n))}

/-- The tail subset carried by one point of an exact-error strict-retained
fiber over Definition 5.11. -/
def definition537PhysicalErrorDefinition511FiberToTailSubset
    {parameters : Definition57Parameters} {ell s n : ℕ}
    {definition511Class : Definition511FError parameters ell s}
    (fiber :
      Definition510Equation517PhysicalErrorRetainedDefinition511Fiber
        (N := s + n) definition511Class) :
    Definition537PhysicalErrorAdmissibleTailSubset n definition511Class :=
  ⟨definition537PhysicalNonrootTailSubset fiber.1.1, by
    rw [definition537_mem_nonrootPowersetCard_iff,
      definition537PhysicalNonrootTailSubset_card,
      definition537_physicalErrorRetainedParticleCount_eq_definition511,
      fiber.2]⟩

/-- The unresolved residual exact-error fiber over one admissible physical
tail subset. -/
abbrev Definition537PhysicalErrorTailPlacementFiber
    {parameters : Definition57Parameters} {ell s n : ℕ}
    {definition511Class : Definition511FError parameters ell s}
    (subset :
      Definition537PhysicalErrorAdmissibleTailSubset n definition511Class) :=
  {fiber :
      Definition510Equation517PhysicalErrorRetainedDefinition511Fiber
        (N := s + n) definition511Class //
    definition537PhysicalErrorDefinition511FiberToTailSubset fiber = subset}

/-- An exact-error strict-retained Definition-5.11 fiber is canonically a
tail subset together with its honest residual placement fiber. -/
def definition537PhysicalErrorDefinition511TailFiberEquiv
    {parameters : Definition57Parameters} {ell s : ℕ} (n : ℕ)
    (definition511Class : Definition511FError parameters ell s) :
    Definition510Equation517PhysicalErrorRetainedDefinition511Fiber
        (N := s + n) definition511Class ≃
      Σ subset :
          Definition537PhysicalErrorAdmissibleTailSubset n definition511Class,
        Definition537PhysicalErrorTailPlacementFiber subset where
  toFun fiber :=
    ⟨definition537PhysicalErrorDefinition511FiberToTailSubset fiber,
      ⟨fiber, rfl⟩⟩
  invFun indexed := indexed.2.1
  left_inv fiber := rfl
  right_inv indexed := by
    rcases indexed with ⟨subset, ⟨fiber, projected⟩⟩
    subst subset
    rfl

/-- Exact convergent reindexing of an exact-error Definition-5.11 fiber sum
over physical tail subsets and their residual placement fibers. -/
theorem definition537_tsum_errorDefinition511Fiber_eq_tailSigma
    {parameters : Definition57Parameters} {ell s n : ℕ}
    (definition511Class : Definition511FError parameters ell s)
    (term :
      Definition510Equation517PhysicalErrorRetainedDefinition511Fiber
        (N := s + n) definition511Class → ℝ)
    (summable : Summable term) :
    (∑' fiber, term fiber) =
      ∑' subset :
          Definition537PhysicalErrorAdmissibleTailSubset n definition511Class,
        ∑' residual : Definition537PhysicalErrorTailPlacementFiber subset,
          term residual.1 := by
  let reindex := definition537PhysicalErrorDefinition511TailFiberEquiv
    n definition511Class
  have sigmaSummable : Summable (fun indexed ↦ term (reindex.symm indexed)) :=
    reindex.symm.summable_iff.mpr summable
  calc
    (∑' fiber, term fiber) =
        ∑' indexed, term (reindex.symm indexed) :=
      (reindex.symm.tsum_eq term).symm
    _ = ∑' subset, ∑' residual,
          term (reindex.symm ⟨subset, residual⟩) :=
      sigmaSummable.tsum_sigma
    _ = ∑' subset :
          Definition537PhysicalErrorAdmissibleTailSubset n definition511Class,
        ∑' residual : Definition537PhysicalErrorTailPlacementFiber subset,
          term residual.1 := by
      rfl

end

end Boltzmann.HardSphere

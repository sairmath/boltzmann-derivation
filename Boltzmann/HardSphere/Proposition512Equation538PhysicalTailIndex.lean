module

public import Boltzmann.HardSphere.Proposition512Equation537PhysicalPairTailFibers
public import Boltzmann.HardSphere.Proposition512Equation538TailShift

/-!
# Physical tail subsets on the lower-bounded index in equation (5.38)

For a fixed Definition-5.11 class, an admissible tail subset already proves
that the ambient tail size `n` is at least the retained nonroot count
`|M|_p - s`.  This file turns that fact into exact equivalences of dependent
index types.  It first records the paper's lower-bounded ambient index and
then applies the zero-based shift from equation (5.38).

Unlike a scalar support convention, these equivalences retain the actual
fixed-cardinality subset in every fiber.  They therefore cannot introduce a
term below the paper lower bound, and they make no label-invariance or
subset-collapse assumption.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open scoped BigOperators

noncomputable section

/-! ## Regular branch -/

/-- All ambient tail sizes together with an admissible subset for one regular
Definition-5.11 class. -/
abbrev Definition538PhysicalRegularAmbientTailSubsetIndex
    {parameters : Definition57Parameters} {ell s : ℕ}
    (definition511Class : Definition511F parameters ell s) :=
  Σ n : ℕ,
    Definition537PhysicalRegularAdmissibleTailSubset n definition511Class

/-- The same regular index with the paper lower bound carried explicitly. -/
abbrev Definition538PhysicalRegularLowerBoundedTailSubsetIndex
    {parameters : Definition57Parameters} {ell s : ℕ}
    (definition511Class : Definition511F parameters ell s) :=
  Σ n : {n : ℕ //
      definition537Definition511FParticleCount definition511Class - s ≤ n},
    Definition537PhysicalRegularAdmissibleTailSubset n.1 definition511Class

/-- An admissible regular subset turns the unrestricted ambient sigma index
into exactly the lower-bounded sigma index in equation (5.38). -/
def definition538PhysicalRegularAmbientTailSubsetEquivLowerBounded
    {parameters : Definition57Parameters} {ell s : ℕ}
    (definition511Class : Definition511F parameters ell s) :
    Definition538PhysicalRegularAmbientTailSubsetIndex definition511Class ≃
      Definition538PhysicalRegularLowerBoundedTailSubsetIndex
        definition511Class where
  toFun indexed :=
    ⟨⟨indexed.1,
      definition537_regularDefinition511_nonroot_le_ambientTail indexed.2⟩,
      indexed.2⟩
  invFun indexed := ⟨indexed.1.1, indexed.2⟩
  left_inv indexed := by
    rcases indexed with ⟨n, subset⟩
    rfl
  right_inv indexed := by
    rcases indexed with ⟨⟨n, lowerBound⟩, subset⟩
    rfl

/-- The complete regular ambient/subset index is equivalently indexed by the
zero-based number of complementary particles. -/
def definition538PhysicalRegularAmbientTailSubsetEquivShifted
    {parameters : Definition57Parameters} {ell s : ℕ}
    (definition511Class : Definition511F parameters ell s) :
    Definition538PhysicalRegularAmbientTailSubsetIndex definition511Class ≃
      Σ k : ℕ,
        Definition537PhysicalRegularAdmissibleTailSubset
          (definition537Definition511FParticleCount definition511Class - s + k)
          definition511Class :=
  (definition538PhysicalRegularAmbientTailSubsetEquivLowerBounded
      definition511Class).trans
    (Equiv.sigmaCongrLeft
      (definition538TailIndexEquiv
        (definition537Definition511FParticleCount definition511Class - s))).symm

/-- Exact convergent reindexing of a regular ambient/subset series by the
zero-based complementary-particle count. -/
theorem definition538_tsum_regularAmbientTailSubsets_eq_shifted
    {parameters : Definition57Parameters} {ell s : ℕ}
    (definition511Class : Definition511F parameters ell s)
    (term : ∀ n : ℕ,
      Definition537PhysicalRegularAdmissibleTailSubset n definition511Class →
        ℝ)
    (summable : Summable fun indexed :
      Definition538PhysicalRegularAmbientTailSubsetIndex definition511Class ↦
        term indexed.1 indexed.2) :
    (∑' indexed :
        Definition538PhysicalRegularAmbientTailSubsetIndex definition511Class,
      term indexed.1 indexed.2) =
      ∑' k : ℕ,
        ∑' subset : Definition537PhysicalRegularAdmissibleTailSubset
            (definition537Definition511FParticleCount definition511Class - s + k)
            definition511Class,
          term
            (definition537Definition511FParticleCount definition511Class - s + k)
            subset := by
  let reindex := definition538PhysicalRegularAmbientTailSubsetEquivShifted
    definition511Class
  have shiftedSummable : Summable (fun shifted ↦
      term (reindex.symm shifted).1 (reindex.symm shifted).2) :=
    reindex.symm.summable_iff.mpr summable
  calc
    (∑' indexed :
        Definition538PhysicalRegularAmbientTailSubsetIndex definition511Class,
      term indexed.1 indexed.2) =
        ∑' shifted, term (reindex.symm shifted).1
          (reindex.symm shifted).2 :=
      (reindex.symm.tsum_eq
        (fun indexed :
          Definition538PhysicalRegularAmbientTailSubsetIndex definition511Class ↦
            term indexed.1 indexed.2)).symm
    _ = ∑' k, ∑' subset,
          term (reindex.symm ⟨k, subset⟩).1
            (reindex.symm ⟨k, subset⟩).2 :=
      shiftedSummable.tsum_sigma
    _ = ∑' k : ℕ,
          ∑' subset : Definition537PhysicalRegularAdmissibleTailSubset
              (definition537Definition511FParticleCount definition511Class - s + k)
              definition511Class,
            term
              (definition537Definition511FParticleCount definition511Class - s + k)
              subset := by
      rfl

/-! ## Exact-error branch -/

/-- All ambient tail sizes together with an admissible subset for one
Definition-5.11 exact-error class. -/
abbrev Definition538PhysicalErrorAmbientTailSubsetIndex
    {parameters : Definition57Parameters} {ell s : ℕ}
    (definition511Class : Definition511FError parameters ell s) :=
  Σ n : ℕ,
    Definition537PhysicalErrorAdmissibleTailSubset n definition511Class

/-- The corresponding explicitly lower-bounded exact-error index. -/
abbrev Definition538PhysicalErrorLowerBoundedTailSubsetIndex
    {parameters : Definition57Parameters} {ell s : ℕ}
    (definition511Class : Definition511FError parameters ell s) :=
  Σ n : {n : ℕ //
      definition537Definition511FErrorParticleCount definition511Class - s ≤ n},
    Definition537PhysicalErrorAdmissibleTailSubset n.1 definition511Class

/-- Exact lower-bound refinement for the exact-error branch. -/
def definition538PhysicalErrorAmbientTailSubsetEquivLowerBounded
    {parameters : Definition57Parameters} {ell s : ℕ}
    (definition511Class : Definition511FError parameters ell s) :
    Definition538PhysicalErrorAmbientTailSubsetIndex definition511Class ≃
      Definition538PhysicalErrorLowerBoundedTailSubsetIndex
        definition511Class where
  toFun indexed :=
    ⟨⟨indexed.1,
      definition537_errorDefinition511_nonroot_le_ambientTail indexed.2⟩,
      indexed.2⟩
  invFun indexed := ⟨indexed.1.1, indexed.2⟩
  left_inv indexed := by
    rcases indexed with ⟨n, subset⟩
    rfl
  right_inv indexed := by
    rcases indexed with ⟨⟨n, lowerBound⟩, subset⟩
    rfl

/-- The complete exact-error ambient/subset index shifted to a zero-based
complementary count. -/
def definition538PhysicalErrorAmbientTailSubsetEquivShifted
    {parameters : Definition57Parameters} {ell s : ℕ}
    (definition511Class : Definition511FError parameters ell s) :
    Definition538PhysicalErrorAmbientTailSubsetIndex definition511Class ≃
      Σ k : ℕ,
        Definition537PhysicalErrorAdmissibleTailSubset
          (definition537Definition511FErrorParticleCount definition511Class - s + k)
          definition511Class :=
  (definition538PhysicalErrorAmbientTailSubsetEquivLowerBounded
      definition511Class).trans
    (Equiv.sigmaCongrLeft
      (definition538TailIndexEquiv
        (definition537Definition511FErrorParticleCount definition511Class - s))).symm

/-- Exact convergent shifted reindexing for the error ambient/subset series. -/
theorem definition538_tsum_errorAmbientTailSubsets_eq_shifted
    {parameters : Definition57Parameters} {ell s : ℕ}
    (definition511Class : Definition511FError parameters ell s)
    (term : ∀ n : ℕ,
      Definition537PhysicalErrorAdmissibleTailSubset n definition511Class → ℝ)
    (summable : Summable fun indexed :
      Definition538PhysicalErrorAmbientTailSubsetIndex definition511Class ↦
        term indexed.1 indexed.2) :
    (∑' indexed :
        Definition538PhysicalErrorAmbientTailSubsetIndex definition511Class,
      term indexed.1 indexed.2) =
      ∑' k : ℕ,
        ∑' subset : Definition537PhysicalErrorAdmissibleTailSubset
            (definition537Definition511FErrorParticleCount definition511Class - s + k)
            definition511Class,
          term
            (definition537Definition511FErrorParticleCount definition511Class - s + k)
            subset := by
  let reindex := definition538PhysicalErrorAmbientTailSubsetEquivShifted
    definition511Class
  have shiftedSummable : Summable (fun shifted ↦
      term (reindex.symm shifted).1 (reindex.symm shifted).2) :=
    reindex.symm.summable_iff.mpr summable
  calc
    (∑' indexed :
        Definition538PhysicalErrorAmbientTailSubsetIndex definition511Class,
      term indexed.1 indexed.2) =
        ∑' shifted, term (reindex.symm shifted).1
          (reindex.symm shifted).2 :=
      (reindex.symm.tsum_eq
        (fun indexed :
          Definition538PhysicalErrorAmbientTailSubsetIndex definition511Class ↦
            term indexed.1 indexed.2)).symm
    _ = ∑' k, ∑' subset,
          term (reindex.symm ⟨k, subset⟩).1
            (reindex.symm ⟨k, subset⟩).2 :=
      shiftedSummable.tsum_sigma
    _ = ∑' k : ℕ,
          ∑' subset : Definition537PhysicalErrorAdmissibleTailSubset
              (definition537Definition511FErrorParticleCount definition511Class - s + k)
              definition511Class,
            term
              (definition537Definition511FErrorParticleCount definition511Class - s + k)
              subset := by
      rfl

end

end Boltzmann.HardSphere

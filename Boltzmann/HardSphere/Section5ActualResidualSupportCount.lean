module

public import Boltzmann.HardSphere.Proposition512Equation537PhysicalIntegratedSubsetNormalization
public import Boltzmann.HardSphere.Proposition512Equation537Definition511TailResidualNormalization
public import Boltzmann.HardSphere.Definition57ExactRegularParticleBound
public import Boltzmann.HardSphere.Remark513Equation532UpperDefinition57ParticleCountBound
public import Boltzmann.HardSphere.Section5ResidualClassRawBounds

/-!
# Counting the actual residual support without initial links

The original regular and error residuals first test for a physical placement
anchor. Such an anchor has no initial links, even at the first layer. Choose
that actual representative and apply the existing Remark-5.13 normalization,
which preserves its data and its original Definition-5.11 class. Reading the
class back makes this choice injective into the bounded normalized zero-link
carrier.

The original particle cap and the sharp linear raw bounds supply every code
bound. This counts the anchor-supported classes, including their possible
nonfull zero branches. It does not count all Definition-5.11 classes, and it
does not yet replace a sum over all classes by its supported restriction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualResidualSupportCount

open Boltzmann.Molecule
open scoped BigOperators
noncomputable section

/-- Exactly the first support test in the actual regular residual. -/
abbrev ActualRegularResidualSupport
    (parameters : Definition57Parameters) (ell s : ℕ) :=
  {cls : Definition511F parameters ell s //
    Nonempty (Definition537PhysicalRegularTailPlacementAnchor cls
      (definition537PhysicalRegularNormalizedAdmissibleTailSubset
        (definition537Definition511FParticleCount cls - s) cls le_rfl))}

/-- Exactly the first support test in the actual error residual. No regular
qualification or previous-label restriction is imposed on this carrier. -/
abbrev ActualErrorResidualSupport
    (parameters : Definition57Parameters) (ell s : ℕ) :=
  {cls : Definition511FError parameters ell s //
    Nonempty (Definition537PhysicalErrorTailPlacementAnchor cls
      (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
        (definition537Definition511FErrorParticleCount cls - s) cls le_rfl))}

private def rawBudget (parameters : Definition57Parameters) (P : ℕ) : ℕ :=
  5 * (parameters.Gamma + 2) * (P + 1)

private theorem rawBudget_bounds (parameters : Definition57Parameters) (P : ℕ) :
    3 ≤ rawBudget parameters P ∧ P ≤ rawBudget parameters P := by
  have lower : 10 * (P + 1) ≤ rawBudget parameters P :=
    Nat.mul_le_mul_right (P + 1) (by omega)
  omega

private abbrev Code (B ell P : ℕ) :=
  Σ p : Fin (P + 1), BoundedSingleLayerNormalizedLabeledMolecule B B B B 0 ell p.1

private theorem code_finite (B ell P : ℕ) : Finite (Code B ell P) := by
  letI (p : Fin (P + 1)) : Finite
      (BoundedSingleLayerNormalizedLabeledMolecule B B B B 0 ell p.1) :=
    boundedSingleLayerNormalizedLabeledMolecule_finite B B B B 0 ell p.1
  exact inferInstance

private theorem code_card_le (B ell P : ℕ) (three : 3 ≤ B) (bounded : P ≤ B) :
    Nat.card (Code B ell P) ≤ (P + 1) * (B + 1) ^ (8 * B + 4) := by
  classical
  letI (p : Fin (P + 1)) : Finite
      (BoundedSingleLayerNormalizedLabeledMolecule B B B B 0 ell p.1) :=
    boundedSingleLayerNormalizedLabeledMolecule_finite B B B B 0 ell p.1
  rw [Code, Nat.card_sigma]
  calc
    _ ≤ ∑ _p : Fin (P + 1), (B + 1) ^ (8 * B + 4) := by
      apply Finset.sum_le_sum
      intro p _
      exact boundedSingleLayerNormalizedLabeledMolecule_zeroLinks_card_le B ell p.1 three
        ((Nat.le_of_lt_succ p.2).trans bounded)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private def normalizedCode
    {parameters : Definition57Parameters} {ell s P : ℕ}
    (M : LabeledMolecule)
    (common : Definition57ExactCommonRepresentativeConditions parameters ell s M)
    (normalized : Remark513NormalizedLabelSet M)
    (noLinks : M.data.incidence.linkCount = 0)
    (particleBound : M.data.incidence.particleLineNumber ≤ P) :
    Code (rawBudget parameters P) ell P := by
  let p := M.data.incidence.particleLineNumber
  refine ⟨⟨p, Nat.lt_succ_of_le particleBound⟩, M, ?_, common.2.1, rfl, normalized⟩
  obtain ⟨atoms, edges, ports, lines, _⟩ :=
    definition57Exact_fixedParticle_linear_rawCountBounds parameters M p rfl
      common.2.2.2.2.1 common.2.2.2.2.2
  have largest : 4 * (p * (1 + parameters.Gamma) + p) + p ≤ rawBudget parameters P := by
    calc
      _ ≤ 4 * (P * (1 + parameters.Gamma) + P) + P :=
        Nat.add_le_add (Nat.mul_le_mul_left 4
          (Nat.add_le_add (Nat.mul_le_mul_right _ particleBound) particleBound)) particleBound
      _ ≤ _ := by unfold rawBudget; nlinarith [Nat.zero_le (P * parameters.Gamma)]
  exact ⟨by omega, edges.trans largest, by omega, by omega, by omega⟩

private theorem normalized_family_count
    {parameters : Definition57Parameters} {ell s P : ℕ} {α : Type*}
    (representative : α → LabeledMolecule)
    (injective : Function.Injective representative)
    (common : ∀ source, Definition57ExactCommonRepresentativeConditions
      parameters ell s (representative source))
    (normalized : ∀ source, Remark513NormalizedLabelSet (representative source))
    (noLinks : ∀ source, (representative source).data.incidence.linkCount = 0)
    (particleBound : ∀ source, (representative source).data.incidence.particleLineNumber ≤ P) :
    Finite α ∧ Nat.card α ≤
      (P + 1) * (rawBudget parameters P + 1) ^ (8 * rawBudget parameters P + 4) := by
  let encode : α → Code (rawBudget parameters P) ell P := fun source =>
    normalizedCode (representative source) (common source) (normalized source)
      (noLinks source) (particleBound source)
  have encoded : Function.Injective encode := by
    intro first second equal
    apply injective
    simpa only [encode, normalizedCode] using
      congrArg (fun code : Code (rawBudget parameters P) ell P => code.2.1) equal
  letI : Finite (Code (rawBudget parameters P) ell P) := code_finite _ _ _
  exact ⟨Finite.of_injective encode encoded,
    (Nat.card_le_card_of_injective encode encoded).trans
      (code_card_le _ _ _ (rawBudget_bounds parameters P).1 (rawBudget_bounds parameters P).2)⟩

section Regular
variable {parameters : Definition57Parameters} {ell s : ℕ}

private def regularRepresentative (source : ActualRegularResidualSupport parameters ell s) :
    Definition57ExactF parameters ell s :=
  let anchor := Classical.choice source.2
  definition57ExactFRemark513NormalizedRepresentative parameters ell s
    ⟨anchor.representative.1, anchor.regular.1⟩

private theorem regularRepresentative_class (source : ActualRegularResidualSupport parameters ell s) :
    definition511FClass parameters ell s (regularRepresentative source) = source.1 := by
  unfold regularRepresentative
  rw [definition511FClass_normalizedRepresentative]
  simpa only [definition510Equation517PhysicalRegularRetainedClassToDefinition511F_mk] using
    (Classical.choice source.2).definition511_eq

private theorem regularRepresentative_injective : Function.Injective
    (fun source : ActualRegularResidualSupport parameters ell s => (regularRepresentative source).1) := by
  intro first second equal
  apply Subtype.ext
  exact (regularRepresentative_class first).symm.trans
    ((congrArg (definition511FClass parameters ell s) (Subtype.ext equal)).trans
      (regularRepresentative_class second))

private theorem regularRepresentative_noLinks (source : ActualRegularResidualSupport parameters ell s) :
    (regularRepresentative source).1.data.incidence.linkCount = 0 :=
  (Classical.choice source.2).regular.2

private theorem regularRepresentative_normalized (source : ActualRegularResidualSupport parameters ell s) :
    Remark513NormalizedLabelSet (regularRepresentative source).1 :=
  definition57ExactFRemark513NormalizedRepresentative_isNormalized parameters ell s _

private theorem regularRepresentative_particle_le (A : ℕ) (rootBound : s ≤ A)
    (source : ActualRegularResidualSupport parameters ell s) :
    (regularRepresentative source).1.data.incidence.particleLineNumber ≤ parameters.Lambda ^ 2 * A := by
  have original := definition57ExactFAtRoot_particleLineNumber_le
    ((definition57ExactFAtRootIccEquiv parameters ell s).symm (regularRepresentative source))
  have strict : (regularRepresentative source).1.data.incidence.particleLineNumber ≤
      s * (parameters.Lambda - 1) * parameters.Lambda := by simpa [definition57ExactFAtRootIccEquiv] using original
  calc
    _ ≤ s * (parameters.Lambda - 1) * parameters.Lambda := strict
    _ ≤ A * parameters.Lambda * parameters.Lambda :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul rootBound (Nat.sub_le _ _))
    _ = _ := by ring

/-- Genuine finiteness and an explicit count of the original anchor-supported
regular classes, using the original particle cap and zero-link code. -/
theorem actualRegularResidualSupport_card_le (A : ℕ) (rootBound : s ≤ A) :
    let P := parameters.Lambda ^ 2 * A
    let B := 5 * (parameters.Gamma + 2) * (P + 1)
    Finite (ActualRegularResidualSupport parameters ell s) ∧
      Nat.card (ActualRegularResidualSupport parameters ell s) ≤
        (P + 1) * (B + 1) ^ (8 * B + 4) := by
  exact normalized_family_count
    (fun source : ActualRegularResidualSupport parameters ell s => (regularRepresentative source).1)
    regularRepresentative_injective (fun source => (regularRepresentative source).2.1)
    regularRepresentative_normalized regularRepresentative_noLinks
    (regularRepresentative_particle_le A rootBound)

end Regular

section Error
variable {parameters : Definition57Parameters} {ell s : ℕ}

private def errorRepresentative (source : ActualErrorResidualSupport parameters ell s) :
    Definition57ExactFError parameters ell s :=
  let anchor := Classical.choice source.2
  definition57ExactFErrorRemark513NormalizedRepresentative parameters ell s
    ⟨anchor.representative.1, anchor.error.1⟩

private theorem errorRepresentative_class (source : ActualErrorResidualSupport parameters ell s) :
    definition511FErrorClass parameters ell s (errorRepresentative source) = source.1 := by
  unfold errorRepresentative
  rw [definition511FErrorClass_normalizedRepresentative]
  simpa only [definition510Equation517PhysicalErrorRetainedClassToDefinition511FError_mk] using
    (Classical.choice source.2).definition511_eq

private theorem errorRepresentative_injective : Function.Injective
    (fun source : ActualErrorResidualSupport parameters ell s => (errorRepresentative source).1) := by
  intro first second equal
  apply Subtype.ext
  exact (errorRepresentative_class first).symm.trans
    ((congrArg (definition511FErrorClass parameters ell s) (Subtype.ext equal)).trans
      (errorRepresentative_class second))

private theorem errorRepresentative_noLinks (source : ActualErrorResidualSupport parameters ell s) :
    (errorRepresentative source).1.data.incidence.linkCount = 0 :=
  (Classical.choice source.2).error.2

private theorem errorRepresentative_normalized (source : ActualErrorResidualSupport parameters ell s) :
    Remark513NormalizedLabelSet (errorRepresentative source).1 :=
  definition57ExactFErrorRemark513NormalizedRepresentative_isNormalized parameters ell s _

private theorem errorRepresentative_particle_le (A : ℕ) (rootBound : s ≤ A)
    (source : ActualErrorResidualSupport parameters ell s) :
    (errorRepresentative source).1.data.incidence.particleLineNumber ≤ parameters.Lambda ^ 2 * A := by
  have original := definition537Definition511FErrorParticleCount_le
    (definition511FErrorClass parameters ell s (errorRepresentative source))
  change (errorRepresentative source).1.data.incidence.particleLineNumber ≤
    s * parameters.Lambda * parameters.Lambda at original
  calc
    _ ≤ s * parameters.Lambda * parameters.Lambda := original
    _ ≤ A * parameters.Lambda * parameters.Lambda :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ rootBound)
    _ = _ := by ring

/-- The same bound for the actual error support. Its representative remains
in the full original error carrier throughout normalization and encoding. -/
theorem actualErrorResidualSupport_card_le (A : ℕ) (rootBound : s ≤ A) :
    let P := parameters.Lambda ^ 2 * A
    let B := 5 * (parameters.Gamma + 2) * (P + 1)
    Finite (ActualErrorResidualSupport parameters ell s) ∧
      Nat.card (ActualErrorResidualSupport parameters ell s) ≤
        (P + 1) * (B + 1) ^ (8 * B + 4) := by
  exact normalized_family_count
    (fun source : ActualErrorResidualSupport parameters ell s => (errorRepresentative source).1)
    errorRepresentative_injective (fun source => (errorRepresentative source).2.1)
    errorRepresentative_normalized errorRepresentative_noLinks
    (errorRepresentative_particle_le A rootBound)

end Error
end

end Boltzmann.HardSphere.Section5ActualResidualSupportCount

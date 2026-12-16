module

public import Boltzmann.HardSphere.Section5PhysicalSourceClusterProductReadback

/-!
# Equation-(5.25) paper fibers on the original base-component product

The proved physical product identity transfers the literal PAPER source
readback and bound to the EXISTING original base C-component product. The
forest sign, original AL(F) multiplier, original physical carrier and exact
paper indexing are unchanged. No flow comparison premise is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical MeasureTheory Boltzmann.Molecule
open Section5OriginalUnsignedOperatorNaturality
open scoped NNReal BigOperators
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}

/-- The proved original PAPER source readback, now on the EXISTING original base-component product map. -/
theorem ae_definition510PhysicalEquation525BaseSource_originalUnsigned
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau.1 parameters.Lambda parameters.Gamma rule)
    (two : 2 ≤ parameters.Lambda)
    (source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N)
    (allowed : Definition510Equation525PhysicalSourceAllowedBoundary truncated source) :
    let target := definition510Equation525PhysicalForget source
    let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
    let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
    let chart := definition510PhysicalCreatedCanonicalInputEquiv target d
    let indexing := definition510PhysicalCreatedPaperOAtomIndexing two target
    let indicator := fun initial =>
      definition57ExactTotalPaperIndicatorProduct truncated M boundary.toExactBoundary initial indexing
    let multiplier := definition510Equation525PhysicalSourceAllowedNoninteractionMultiplier
      truncated two source allowed
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        (-1 : ℝ) ^ source.2.1.1.card *
          (∑' initial : {initial // definition56ComponentPartialProductFlowMap truncated
              allowed.interaction.components tau.1 initial = output},
            indicator initial.1 * (multiplier initial.1 * density initial.1)) =
        overlapAtomSign target.1.data *
          originalUnsignedOperator boundary.clusters.globalDeletion Identity.equivFin hd positive tau
            (fun initial => indicator (chart.symm initial) *
              (multiplier (chart.symm initial) * density (chart.symm initial))) (chart output) := by
  have maps : definition56ComponentPartialProductFlowMap truncated allowed.interaction.components tau.1 =
      definition51AmbientComposedPartialFlowMap truncated.partialDynamics
        (definition57PhysicalClusterSubsets
          (definition510Equation525PhysicalCreatedTargetOneLayerMolecule
            (definition510Equation525PhysicalForget source))
          (definition510PhysicalCreatedCanonicalCarrierBoundary
            (definition510Equation525PhysicalForget source)).toExactBoundary) tau.1 := by
    funext initial
    exact definition510PhysicalSource_componentProduct_eq_createdClusterProduct
      truncated source allowed tau.1 initial
  dsimp only
  rw [maps]
  exact ae_definition510PhysicalEquation525PaperSource_originalUnsigned hd positive tau truncated two source allowed

/-- The proved original PAPER source readback, now on the EXISTING original base-component product map. -/
theorem ae_definition510PhysicalEquation525BaseSource_originalUnsigned_bound
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau.1 parameters.Lambda parameters.Gamma rule)
    (two : 2 ≤ parameters.Lambda)
    (source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N)
    (allowed : Definition510Equation525PhysicalSourceAllowedBoundary truncated source) :
    let target := definition510Equation525PhysicalForget source
    let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
    let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
    let chart := definition510PhysicalCreatedCanonicalInputEquiv target d
    let indexing := definition510PhysicalCreatedPaperOAtomIndexing two target
    let indicator := fun initial =>
      definition57ExactTotalPaperIndicatorProduct truncated M boundary.toExactBoundary initial indexing
    let multiplier := definition510Equation525PhysicalSourceAllowedNoninteractionMultiplier
      truncated two source allowed
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        |(-1 : ℝ) ^ source.2.1.1.card *
          (∑' initial : {initial // definition56ComponentPartialProductFlowMap truncated
              allowed.interaction.components tau.1 initial = output},
            indicator initial.1 * (multiplier initial.1 * density initial.1))| ≤
        originalUnsignedOperator boundary.clusters.globalDeletion Identity.equivFin hd positive tau
          (fun initial => |density (chart.symm initial)|) (chart output) := by
  have maps : definition56ComponentPartialProductFlowMap truncated allowed.interaction.components tau.1 =
      definition51AmbientComposedPartialFlowMap truncated.partialDynamics
        (definition57PhysicalClusterSubsets
          (definition510Equation525PhysicalCreatedTargetOneLayerMolecule
            (definition510Equation525PhysicalForget source))
          (definition510PhysicalCreatedCanonicalCarrierBoundary
            (definition510Equation525PhysicalForget source)).toExactBoundary) tau.1 := by
    funext initial
    exact definition510PhysicalSource_componentProduct_eq_createdClusterProduct
      truncated source allowed tau.1 initial
  dsimp only
  rw [maps]
  exact ae_definition510PhysicalEquation525PaperSource_originalUnsigned_bound hd positive tau truncated two source allowed

end
end Boltzmann.HardSphere

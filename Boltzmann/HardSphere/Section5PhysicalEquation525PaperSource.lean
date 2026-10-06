module

public import Boltzmann.HardSphere.Section5PhysicalCreatedPaperUnsignedBound
public import Boltzmann.HardSphere.RootedPenroseCreationClassification

/-!
# The actual paper source with its original forest sign and AL(F) multiplier

The actual creation trace proves the created cluster graph is a forest, so
it constructs the existing paper O-atom indexing. The original physical
source's actual AL(F) noninteraction multiplier is kept before the SAME
cluster-product transport, together with the original forest sign. The
proved paper fiber theorem reads this source term as the original unsigned
operator with the original overlap-atom sign. The AL(F) factors are zero-one,
so the complete signed source has the corresponding original unsigned bound.

This is a raw physical source-term theorem. It does not construct a legacy
all-input total prescribed-flow realization or reindex the source class sum.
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

private theorem created_forest
    (two : 2 ≤ parameters.Lambda)
    (target : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N) :
    Definition57ExactClusterGraphIsForest target.1 := by
  obtain ⟨base, forest, schedule, ⟨trace⟩⟩ := target.2
  exact trace.targetExactClusterGraphIsForest_of_selectionForest
    s_le_N parameters.Lambda two forest rfl

/-- The actual created target's original O-atom indexing, constructed from
its creation trace and genuine selected forest, with no indexing premise. -/
theorem definition510PhysicalCreatedPaperOAtomIndexing
    (two : 2 ≤ parameters.Lambda)
    (target : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N) :
    Definition57ExactPaperOAtomIndexing
      (definition510Equation525PhysicalCreatedTargetOneLayerMolecule target) :=
  definition57ExactPaperOAtomIndexing_of_forest _ (created_forest two target)

/-- The EXISTING original AL(F) multiplier is between zero and one,
including its original neutral off-component-support convention. -/
theorem definition510PhysicalSourceAllowedNoninteractionMultiplier_mem_Icc
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (two : 2 ≤ parameters.Lambda)
    (source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N)
    (allowed : Definition510Equation525PhysicalSourceAllowedBoundary truncated source)
    (initial : Definition51FullConfiguration d N) :
    definition510Equation525PhysicalSourceAllowedNoninteractionMultiplier
      truncated two source allowed initial ∈ Set.Icc (0 : ℝ) 1 := by
  have factor (overlap : Definition510PossibleOverlap
      (definition510Equation525PhysicalUnderlyingBase source.1)) :
      allowed.interaction.noninteractionFactor overlap initial ∈ Set.Icc (0 : ℝ) 1 := by
    simp only [Definition510Equation527InteractionBoundary.noninteractionFactor,
      definition53EdgeNoninteractionIndicator]
    split_ifs <;> norm_num
  constructor
  · apply Finset.prod_nonneg
    intro overlap _
    exact (factor overlap).1
  · apply Finset.prod_le_one₀
    · intro overlap _
      exact (factor overlap).1
    · intro overlap _
      exact (factor overlap).2

/-- The actual raw PAPER source term retains the original forest sign
and literal AL(F) input multiplier, and reads as the original signed
unsigned-operator expression on one output AE set for ALL real densities. -/
theorem ae_definition510PhysicalEquation525PaperSource_originalUnsigned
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
          (∑' initial : {initial // definition51AmbientComposedPartialFlowMap truncated.partialDynamics
              (definition57PhysicalClusterSubsets M boundary.toExactBoundary) tau.1 initial = output},
            indicator initial.1 * (multiplier initial.1 * density initial.1)) =
        overlapAtomSign target.1.data *
          originalUnsignedOperator boundary.clusters.globalDeletion Identity.equivFin hd positive tau
            (fun initial => indicator (chart.symm initial) *
              (multiplier (chart.symm initial) * density (chart.symm initial))) (chart output) := by
  dsimp only
  filter_upwards [ae_definition510PhysicalCreatedPaper_originalUnsigned_fibers
    hd positive tau truncated (definition510Equation525PhysicalForget source)
      (definition510PhysicalCreatedPaperOAtomIndexing two (definition510Equation525PhysicalForget source))]
    with output equality
  intro density
  rw [definition510Equation525PhysicalSourceTarget_overlapAtomSign_eq_forestSign]
  exact congrArg (fun value : ℝ => (-1 : ℝ) ^ source.2.1.1.card * value)
    (equality (fun initial => definition510Equation525PhysicalSourceAllowedNoninteractionMultiplier
      truncated two source allowed initial * density initial))

/-- The complete raw signed paper source term, with its original AL(F)
factor still before transport, is bounded by the ORIGINAL unsigned mixed
operator on the absolute density. -/
theorem ae_definition510PhysicalEquation525PaperSource_originalUnsigned_bound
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
          (∑' initial : {initial // definition51AmbientComposedPartialFlowMap truncated.partialDynamics
              (definition57PhysicalClusterSubsets M boundary.toExactBoundary) tau.1 initial = output},
            indicator initial.1 * (multiplier initial.1 * density initial.1))| ≤
        originalUnsignedOperator boundary.clusters.globalDeletion Identity.equivFin hd positive tau
          (fun initial => |density (chart.symm initial)|) (chart output) := by
  have bounded (initial : Definition51FullConfiguration d N) :
      |definition510Equation525PhysicalSourceAllowedNoninteractionMultiplier
        truncated two source allowed initial| ≤ 1 := by
    have bounds := definition510PhysicalSourceAllowedNoninteractionMultiplier_mem_Icc
      truncated two source allowed initial
    rw [abs_of_nonneg bounds.1]
    exact bounds.2
  have result := ae_definition510PhysicalCreatedPaper_originalUnsigned_bound_of_multiplier
    hd positive tau truncated (definition510Equation525PhysicalForget source)
      (definition510PhysicalCreatedPaperOAtomIndexing two (definition510Equation525PhysicalForget source))
      (definition510Equation525PhysicalSourceAllowedNoninteractionMultiplier truncated two source allowed) bounded
  simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using result

end
end Boltzmann.HardSphere

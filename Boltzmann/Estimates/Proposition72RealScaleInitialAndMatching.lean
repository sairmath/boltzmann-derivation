module

public import Boltzmann.Estimates.Proposition72RealScaleLayerMatchings
public import Boltzmann.HardSphere.Equation571CanonicalInitialForest
public import Boltzmann.HardSphere.Equation571InitialForestChoiceCount
public import Boltzmann.Molecule.Section10.InitialLinkRho

/-!
# Actual initial forest and its joint budget with layer matchings

Source: Proposition 7.2, proof parts 3--4, printed p.63. The initial forest
is read from all original initial links by the existing canonical forest
constructor. Its exact support and every label pair are retained. Counting
choices in the larger set of ALL original particle labels is a proved
upper bound, and does not alter the initial set or the actual forest.

The joint count charges the initial support and the actual crossings only
once to the original Definition-7.1 rho, on the paper's REAL regular-F
source. Decorated layer graphs, root labelings and the other three source
families are separate; this module does not assert complete P7.2.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10

open Boltzmann.HardSphere
noncomputable section

/-- Read the literal initial set and its complete canonical forest from
the original real regular-F source; no forest or realization is assumed. -/
def proposition72ActualInitialForestChoice
    {scales : RealScaleSequence} {Gamma : ℕ}
    {ell : PositiveCumulantLayerIndex scales.layers} {M : LabeledMolecule}
    (source : RealScaleRegularFClauses scales Gamma ell M) :
    Equation571InitialForestChoice M.labels.labelSet M.initialLinkParticleNumber :=
  ⟨⟨initialLinkLabelSet M, Finset.mem_powersetCard.mpr
    ⟨initialLinkLabelSet_subset_labelSet M,
      initialLinkLabelSet_card_eq_initialLinkParticleNumber M⟩⟩,
    equation571CanonicalInitialForest M source.lowest source.forests.2⟩

/-- The selected forest has exactly all the original unordered label pairs;
the counting carrier does not forget or substitute any initial link. -/
theorem proposition72ActualInitialForestChoice_realizes
    {scales : RealScaleSequence} {Gamma : ℕ}
    {ell : PositiveCumulantLayerIndex scales.layers} {M : LabeledMolecule}
    (source : RealScaleRegularFClauses scales Gamma ell M) :
    (proposition72ActualInitialForestChoice source).2.Realizes M :=
  equation571CanonicalInitialForest_realizes M source.lowest source.forests.2

/-- The complete initial-set/forest choice has its own logarithmic cost
proportional to the ACTUAL initial support, including the empty case. -/
theorem proposition72InitialForestChoice_card_le_log_pow
    (scales : RealScaleSequence) (dimension : 1 ≤ scales.dimension)
    (Gamma : ℕ) (small : (Gamma : ℝ) + 2 ≤ |Real.log scales.epsilon|)
    (ell : PositiveCumulantLayerIndex scales.layers) (M : LabeledMolecule)
    (source : RealScaleRegularFClauses scales Gamma ell M) :
    (Nat.card (Equation571InitialForestChoice
      M.labels.labelSet M.initialLinkParticleNumber) : ℝ) ≤
      |Real.log scales.epsilon| ^ (2 * scales.sizeExponent * M.initialLinkParticleNumber) := by
  have size := realScaleRegularF_lineCount_cast_le_log_pow scales dimension Gamma small ell M source
  have labels : (M.labels.labelSet.card : ℝ) ≤
      |Real.log scales.epsilon| ^ scales.sizeExponent := by
    simpa only [LineLabeling.card_labelSet, RawIncidence.particleLineNumber,
      RawIncidence.card_lineFinset] using size
  have initial : (M.initialLinkParticleNumber : ℝ) ≤
      |Real.log scales.epsilon| ^ scales.sizeExponent :=
    (Nat.cast_le.mpr M.initialLinkParticleNumber_le_lineCount).trans size
  have count :
      (Nat.card (Equation571InitialForestChoice
        M.labels.labelSet M.initialLinkParticleNumber) : ℝ) ≤
      ((M.labels.labelSet.card : ℝ) * M.initialLinkParticleNumber) ^
        M.initialLinkParticleNumber := by
    exact_mod_cast equation571InitialForestChoice_card_le_mul_pow
      M.labels.labelSet M.initialLinkParticleNumber
  calc
    _ ≤ _ := count
    _ ≤ (|Real.log scales.epsilon| ^ scales.sizeExponent *
          |Real.log scales.epsilon| ^ scales.sizeExponent) ^ M.initialLinkParticleNumber :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul labels initial (by positivity) (by positivity)) _
    _ = _ := by rw [← pow_add, ← pow_mul]; congr 1; ring

/-- The complete initial forest AND every alternative interface matching
share one rho budget; the exact same source molecule supplies both factors. -/
theorem proposition72InitialAndMatchingChoices_card_le_log_pow_rho
    (scales : RealScaleSequence) (dimension : 1 ≤ scales.dimension)
    (Gamma : ℕ) (small : (Gamma : ℝ) + 2 ≤ |Real.log scales.epsilon|)
    (ell : PositiveCumulantLayerIndex scales.layers) (M : LabeledMolecule)
    (source : RealScaleRegularFClauses scales Gamma ell M)
    (interfaces : Finset (AtomLayer M.data.layers.bounds))
    (next : interfaces → AtomLayer M.data.layers.bounds) :
    (Nat.card (Equation571InitialForestChoice M.labels.labelSet M.initialLinkParticleNumber ×
      (∀ previous : interfaces, Proposition72AdjacentLayerMatchingChoice M.data
        previous.1 (next previous) (M.layerCrossingNumber previous.1))) : ℝ) ≤
      |Real.log scales.epsilon| ^ (2 * scales.sizeExponent * M.definition71Rho) := by
  classical
  have large : 1 ≤ |Real.log scales.epsilon| := by
    have := Nat.cast_nonneg (α := ℝ) Gamma
    linarith
  have budget : M.initialLinkParticleNumber +
      (∑ previous : interfaces, M.layerCrossingNumber previous.1) ≤ M.definition71Rho := by
    have subset : (∑ previous ∈ interfaces, M.layerCrossingNumber previous) ≤
        ∑ previous : AtomLayer M.data.layers.bounds, M.layerCrossingNumber previous :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ interfaces)
    rw [Finset.sum_coe_sort]
    unfold LabeledMolecule.definition71Rho
    omega
  rw [Nat.card_prod, Nat.card_pi, Nat.cast_mul, Nat.cast_prod]
  calc
    _ ≤ |Real.log scales.epsilon| ^ (2 * scales.sizeExponent * M.initialLinkParticleNumber) *
        ∏ previous : interfaces, |Real.log scales.epsilon| ^
          (2 * scales.sizeExponent * M.layerCrossingNumber previous.1) := by
      apply mul_le_mul
      · exact proposition72InitialForestChoice_card_le_log_pow
          scales dimension Gamma small ell M source
      · apply Finset.prod_le_prod₀
        · intro previous _; positivity
        · intro previous _
          exact proposition72AdjacentLayerMatchingChoice_card_le_log_pow
            scales dimension Gamma small ell M source previous.1 (next previous) _
      · positivity
      · positivity
    _ = |Real.log scales.epsilon| ^ (2 * scales.sizeExponent *
        (M.initialLinkParticleNumber + ∑ previous : interfaces, M.layerCrossingNumber previous.1)) := by
      rw [Finset.prod_pow_eq_pow_sum, ← pow_add, ← Finset.mul_sum, ← Nat.mul_add]
    _ ≤ _ := pow_le_pow_right₀ large (Nat.mul_le_mul_left _ budget)

end
end Boltzmann.Molecule.Section10

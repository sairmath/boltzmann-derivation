module

public import Boltzmann.HardSphere.Proposition72ActualAdjacentLayerMatching
public import Boltzmann.HardSphere.Proposition72NaturalCapCountingScope
public import Boltzmann.Estimates.Section10RealScaleSize

/-!
# Adjacent-layer matching costs on the original real scales

Source: Proposition 7.2, proof part 3, printed p.63. This consumes the
proved count of both subsets and their complete matching, and the existing
size estimate from the literal REAL equation-(1.32) recurrence. Only the
already proved one-way ceiling inclusion is used internally by that size
estimate. Membership and the real source scales are unchanged.

The product over any subset of actual layer interfaces costs at most a
logarithmic power proportional to the ORIGINAL Definition-7.1 rho. The
exponent depends only on dimension and the total layer count. This is one
factor of Proposition 7.2; full decorated layer-graph encoding remains
separate, as do the other three molecule families in its final sentence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10

open Boltzmann.HardSphere
noncomputable section

private theorem occurring_card_le_lineCount (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) :
    (data.layers.linesOccurringAt layer).card ≤ data.incidence.lineCount := by
  simpa only [LayerData.linesOccurringAt, RawIncidence.card_lineFinset] using
    Finset.card_filter_le data.incidence.lineFinset
      (fun line => data.layers.LineOccursAt line layer)

/-- Each complete matching factor has its genuine logarithmic cost on
the original real regular-F source, without a counting premise. -/
theorem proposition72AdjacentLayerMatchingChoice_card_le_log_pow
    (scales : RealScaleSequence) (dimension : 1 ≤ scales.dimension)
    (Gamma : ℕ) (small : (Gamma : ℝ) + 2 ≤ |Real.log scales.epsilon|)
    (ell : PositiveCumulantLayerIndex scales.layers) (M : LabeledMolecule)
    (source : RealScaleRegularFClauses scales Gamma ell M)
    (previous current : AtomLayer M.data.layers.bounds) (s : ℕ) :
    (Nat.card (Proposition72AdjacentLayerMatchingChoice M.data previous current s) : ℝ) ≤
      |Real.log scales.epsilon| ^ (2 * scales.sizeExponent * s) := by
  have size := realScaleRegularF_lineCount_cast_le_log_pow scales dimension Gamma small ell M source
  have left : ((M.data.layers.linesOccurringAt previous).card : ℝ) ≤
      |Real.log scales.epsilon| ^ scales.sizeExponent := by
    exact (Nat.cast_le.mpr (occurring_card_le_lineCount M.data previous)).trans size
  have right : ((M.data.layers.linesOccurringAt current).card : ℝ) ≤
      |Real.log scales.epsilon| ^ scales.sizeExponent := by
    exact (Nat.cast_le.mpr (occurring_card_le_lineCount M.data current)).trans size
  have count :
      (Nat.card (Proposition72AdjacentLayerMatchingChoice M.data previous current s) : ℝ) ≤
        (((M.data.layers.linesOccurringAt previous).card : ℝ) *
          (M.data.layers.linesOccurringAt current).card) ^ s := by
    exact_mod_cast proposition72AdjacentLayerMatchingChoice_card_le M.data previous current s
  calc
    _ ≤ _ := count
    _ ≤ (|Real.log scales.epsilon| ^ scales.sizeExponent *
          |Real.log scales.epsilon| ^ scales.sizeExponent) ^ s :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul left right (by positivity) (by positivity)) _
    _ = _ := by rw [← pow_add, ← pow_mul]; congr 1; ring

/-- Read a coherent collection of consecutive interfaces from the same
molecule. Every coordinate is the proved actual crossing-line matching. -/
def proposition72ActualLayerMatchingFamily (M : LabeledMolecule)
    (interfaces : Finset (AtomLayer M.data.layers.bounds))
    (next : interfaces → AtomLayer M.data.layers.bounds)
    (adjacent : ∀ previous : interfaces, previous.1.1 + 1 = (next previous).1) :
    ∀ previous : interfaces, Proposition72AdjacentLayerMatchingChoice M.data
      previous.1 (next previous) (M.layerCrossingNumber previous.1) :=
  fun previous => proposition72ActualAdjacentLayerMatching M.data
    previous.1 (next previous) (adjacent previous)

/-- All alternative interface matchings, including all factorial
multiplicities, fit the original rho budget on the real source family. -/
theorem proposition72LayerMatchingFamily_card_le_log_pow_rho
    (scales : RealScaleSequence) (dimension : 1 ≤ scales.dimension)
    (Gamma : ℕ) (small : (Gamma : ℝ) + 2 ≤ |Real.log scales.epsilon|)
    (ell : PositiveCumulantLayerIndex scales.layers) (M : LabeledMolecule)
    (source : RealScaleRegularFClauses scales Gamma ell M)
    (interfaces : Finset (AtomLayer M.data.layers.bounds))
    (next : interfaces → AtomLayer M.data.layers.bounds) :
    (Nat.card (∀ previous : interfaces, Proposition72AdjacentLayerMatchingChoice M.data
      previous.1 (next previous) (M.layerCrossingNumber previous.1)) : ℝ) ≤
        |Real.log scales.epsilon| ^ (2 * scales.sizeExponent * M.definition71Rho) := by
  classical
  have large : 1 ≤ |Real.log scales.epsilon| := by
    have := Nat.cast_nonneg (α := ℝ) Gamma
    linarith
  have crossings : (∑ previous : interfaces, M.layerCrossingNumber previous.1) ≤
      M.definition71Rho := by
    have subset : (∑ previous ∈ interfaces, M.layerCrossingNumber previous) ≤
        ∑ previous : AtomLayer M.data.layers.bounds, M.layerCrossingNumber previous :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ interfaces)
    have same : (∑ previous : interfaces, M.layerCrossingNumber previous.1) =
        ∑ previous ∈ interfaces, M.layerCrossingNumber previous := by
      exact Finset.sum_coe_sort interfaces _
    rw [same]
    exact subset.trans (by unfold LabeledMolecule.definition71Rho; omega)
  rw [Nat.card_pi, Nat.cast_prod]
  calc
    _ ≤ ∏ previous : interfaces,
        |Real.log scales.epsilon| ^
          (2 * scales.sizeExponent * M.layerCrossingNumber previous.1) := by
      apply Finset.prod_le_prod₀
      · intro previous _; positivity
      · intro previous _
        exact proposition72AdjacentLayerMatchingChoice_card_le_log_pow
          scales dimension Gamma small ell M source previous.1 (next previous) _
    _ = |Real.log scales.epsilon| ^
        (2 * scales.sizeExponent * ∑ previous : interfaces, M.layerCrossingNumber previous.1) := by
      rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
    _ ≤ _ := pow_le_pow_right₀ large (Nat.mul_le_mul_left _ crossings)

end
end Boltzmann.Molecule.Section10

module

public import Boltzmann.HardSphere.Section5RetainedOutputContraction
public import Boltzmann.HardSphere.Section5ActualTruncatedMarginal
public import Boltzmann.HardSphere.Section5FullSubsetTailCovariance

/-!
# Original marginal and complete placement-sum L1 bounds

The original volume-preserving tail chart and Fubini turn full-output L1
contraction into marginal contraction. Summing the finite honest placement
fiber costs exactly its cardinality; no orbit term is assumed constant.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open scoped NNReal BigOperators
noncomputable section

/-- Integrating out the original tail contracts the full signed L1 norm. -/
theorem integral_abs_actualTailAppend_le {d s n : ℕ}
    (term : Definition51FullConfiguration d (s + n) → ℝ) (inputL1 : Integrable term volume) :
    (∫ head : Configuration d s, |∫ tail : Configuration d n, term (actualTailAppend head tail)|) ≤
      ∫ output, |term output| := by
  haveI : SigmaFinite (volume : Measure (Configuration d s)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (Configuration d n)) := Measure.pi.sigmaFinite _
  have chart (point : Configuration d s × Configuration d n) :
      actualTailCoordinates point = actualTailAppend point.1 point.2 := by
    rcases point with ⟨head, tail⟩
    exact actualTailCoordinates_apply head tail
  have joint : Integrable (fun point : Configuration d s × Configuration d n =>
      term (actualTailAppend point.1 point.2)) (volume.prod volume) := by
    simpa only [Function.comp_def, chart] using
      actualTailCoordinates_measurePreserving.integrable_comp_of_integrable inputL1
  have bound :
      (∫ head : Configuration d s, |∫ tail : Configuration d n, term (actualTailAppend head tail)|) ≤
        ∫ head : Configuration d s, ∫ tail : Configuration d n, |term (actualTailAppend head tail)| := by
    apply integral_mono joint.integral_prod_left.abs joint.abs.integral_prod_left
    intro head
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (fun tail : Configuration d n => term (actualTailAppend head tail)))
  apply bound.trans_eq
  rw [integral_integral joint.abs]
  have same := actualTailCoordinates_measurePreserving.integral_comp
    (actualTailCoordinates (d := d) (s := s) (n := n)).measurableEmbedding (fun output => |term output|)
  simpa only [chart] using same

variable {d ell s n : ℕ} {parameters : Definition57Parameters} {fits : s ≤ s + n}
  (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

/-- Every original regular placement term is L1 and contracts input L1. -/
theorem fullRegularPlacementTerm_L1_bound {cls : Definition511F parameters ell s}
    {subset : Definition537PhysicalRegularAdmissibleTailSubset n cls}
    (placement : Definition537PhysicalRegularTailPlacementFiber subset)
    (density : Definition51FullConfiguration d (s + n) → ℝ) (inputL1 : Integrable density volume) :
    Integrable (fullRegularPlacementTerm (s_le_N := fits) two hd positive tau placement density) volume ∧
    (∫ output, |fullRegularPlacementTerm (s_le_N := fits) two hd positive tau placement density output|) ≤
      ∫ initial, |density initial| := by
  change Integrable (fun output => fullRegularPlacementTerm (s_le_N := fits) two hd positive tau placement density output) volume ∧ _
  by_cases full : retainedClassIsFull placement.1.1.1
  · simp only [fullRegularPlacementTerm, dite_eq_left full]
    exact ⟨integrable_fullRegularRetainedComplementTerm hd positive tau two _ density inputL1,
      integral_abs_fullRegularRetainedComplementTerm_le hd positive two tau _ density inputL1⟩
  · simp only [fullRegularPlacementTerm, dite_eq_right full, abs_zero, integral_zero]
    exact ⟨integrable_zero _ _ _, integral_nonneg (fun _ => abs_nonneg _)⟩

include two in
/-- Every original error placement majorant is L1 and contracts input L1. -/
theorem fullErrorPlacementTerm_L1_bound {cls : Definition511FError parameters ell s}
    {subset : Definition537PhysicalErrorAdmissibleTailSubset n cls}
    (placement : Definition537PhysicalErrorTailPlacementFiber subset)
    (density : Definition51FullConfiguration d (s + n) → ℝ) (inputL1 : Integrable density volume) :
    Integrable (fullErrorPlacementTerm hd positive tau placement density) volume ∧
    (∫ output, |fullErrorPlacementTerm hd positive tau placement density output|) ≤
      ∫ initial, |density initial| := by
  change Integrable (fun output => fullErrorPlacementTerm hd positive tau placement density output) volume ∧ _
  by_cases full : retainedClassIsFull placement.1.1.1
  · simp only [fullErrorPlacementTerm, dite_eq_left full]
    refine ⟨integrable_fullErrorRetainedComplementMajorant _ hd positive (by omega : 1 ≤ parameters.Lambda)
      tau density inputL1, ?_⟩
    have bound := integral_fullErrorRetainedComplementMajorant_le
      ⟨placement.1.1.1, placement.1.1.2, full⟩ hd positive (by omega : 1 ≤ parameters.Lambda) tau density inputL1
    simpa only [abs_of_nonneg (fullErrorRetainedComplementMajorant_nonneg _ hd positive tau density _)] using bound
  · simp only [fullErrorPlacementTerm, dite_eq_right full, abs_zero, integral_zero]
    exact ⟨integrable_zero _ _ _, integral_nonneg (fun _ => abs_nonneg _)⟩

private theorem finite_marginal_bound {I : Type*} [Finite I]
    (terms : I → Definition51FullConfiguration d (s + n) → ℝ) (bound : ℝ)
    (termL1 : ∀ i, Integrable (terms i) volume)
    (termBound : ∀ i, (∫ output, |terms i output|) ≤ bound) :
    Integrable (fun head : Configuration d s =>
      ∑' i, ∫ tail : Configuration d n, terms i (actualTailAppend head tail)) volume ∧
    (∫ head : Configuration d s, |∑' i, ∫ tail : Configuration d n, terms i (actualTailAppend head tail)|) ≤
      (Nat.card I : ℝ) * bound := by
  letI := Fintype.ofFinite I
  have marginalL1 (i : I) := (integrable_actualTailAppend (terms i) (termL1 i)).2
  have sumL1 := integrable_finsetSum Finset.univ (fun i _ => marginalL1 i)
  simp only [tsum_fintype]
  refine ⟨sumL1, ?_⟩
  calc
    _ ≤ ∫ head : Configuration d s,
        ∑ i : I, |∫ tail : Configuration d n, terms i (actualTailAppend head tail)| := by
      apply integral_mono sumL1.abs (integrable_finsetSum Finset.univ (fun i _ => (marginalL1 i).abs))
      intro head
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : I, ∫ head : Configuration d s,
        |∫ tail : Configuration d n, terms i (actualTailAppend head tail)| :=
      integral_finsetSum _ (fun i _ => (marginalL1 i).abs)
    _ ≤ ∑ _i : I, bound := Finset.sum_le_sum (fun i _ =>
      (integral_abs_actualTailAppend_le (terms i) (termL1 i)).trans (termBound i))
    _ = (Nat.card I : ℝ) * bound := by simp [Nat.card_eq_fintype_card]

/-- The complete honest regular subset marginal costs its actual finite
placement multiplicity, directly from original density L1. -/
theorem fullRegularSubsetTailIntegral_L1_bound {cls : Definition511F parameters ell s}
    (subset : Definition537PhysicalRegularAdmissibleTailSubset n cls)
    (density : Definition51FullConfiguration d (s + n) → ℝ) (inputL1 : Integrable density volume) :
    Integrable (fullRegularSubsetTailIntegral (s_le_N := fits) two hd positive tau subset density) volume ∧
    (∫ head, |fullRegularSubsetTailIntegral (s_le_N := fits) two hd positive tau subset density head|) ≤
      (Nat.card (Definition537PhysicalRegularTailPlacementFiber subset) : ℝ) * ∫ initial, |density initial| := by
  letI := definition537PhysicalRegularTailPlacementFiber_finite subset
  exact finite_marginal_bound _ _
    (fun placement => (fullRegularPlacementTerm_L1_bound two hd positive tau placement density inputL1).1)
    (fun placement => (fullRegularPlacementTerm_L1_bound two hd positive tau placement density inputL1).2)

include two in
/-- The same original finite-multiplicity bound holds for the full error
subset majorant, without restricting to actual-image retained classes. -/
theorem fullErrorSubsetTailIntegral_L1_bound {cls : Definition511FError parameters ell s}
    (subset : Definition537PhysicalErrorAdmissibleTailSubset n cls)
    (density : Definition51FullConfiguration d (s + n) → ℝ) (inputL1 : Integrable density volume) :
    Integrable (fullErrorSubsetTailIntegral hd positive tau subset density) volume ∧
    (∫ head, |fullErrorSubsetTailIntegral hd positive tau subset density head|) ≤
      (Nat.card (Definition537PhysicalErrorTailPlacementFiber subset) : ℝ) * ∫ initial, |density initial| := by
  letI := definition537PhysicalErrorTailPlacementFiber_finite subset
  exact finite_marginal_bound _ _
    (fun placement => (fullErrorPlacementTerm_L1_bound two hd positive tau placement density inputL1).1)
    (fun placement => (fullErrorPlacementTerm_L1_bound two hd positive tau placement density inputL1).2)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological

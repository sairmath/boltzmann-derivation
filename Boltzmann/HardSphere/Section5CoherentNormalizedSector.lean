module

public import Boltzmann.HardSphere.Section5CoherentFullPlacementFamily
public import Boltzmann.HardSphere.Section5ActualSectorNormalization

/-!
# Original normalized sector terms on the coherent complete permutation family

The already proved placement faithfulness identifies the entire original
residual sum with the unchanged permutation family. Each full branch is the
coherent full class in that containing sector; a nonfull anchor contributes
zero. Both original factorials remain, with no constancy assumption.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open scoped NNReal BigOperators
noncomputable section

/-- The original normalized regular sector is exactly the complete
coherent permutation sum, or its existing zero branch when ends are nonfull. -/
theorem normalizedFullRegularSectorTerm_coherent
    {d ell s oldN : ℕ} {parameters : Definition57Parameters} (cls : Definition511F parameters ell s)
    (oldFits : definition537Definition511FParticleCount cls - s ≤ oldN)
    (anchor : Definition537PhysicalRegularTailPlacementAnchor cls
      (definition537PhysicalRegularNormalizedAdmissibleTailSubset oldN cls oldFits))
    (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (k : ℕ) (density : Definition51FullConfiguration d (s + ((definition537Definition511FParticleCount cls - s) + k)) → ℝ)
    (head : Configuration d s) :
    let q := definition537Definition511FParticleCount cls - s
    normalizedFullRegularSectorTerm (fits := Nat.le_add_right s (q + k)) two hd positive tau cls density head =
      if full : anchor.representative.1.data.IsFull then
        (definition48InverseFactorialReal q * definition48InverseFactorialReal k) *
          ∑ permutation : NonrootLinePermutation anchor.representative.1,
            ∫ tail : Configuration d (q + k), fullRegularRetainedComplementTerm (s_le_N := Nat.le_add_right s (q + k))
              two hd positive tau (regularAnchorFullSectorClass cls oldFits anchor full permutation (q + k) (Nat.le_add_right q k))
              density (actualTailAppend head tail)
      else 0 := by
  let q := definition537Definition511FParticleCount cls - s
  let placed := regularNormalizedAnchor_inSector cls oldFits anchor (q + k) (Nat.le_add_right q k)
  have termRead (permutation : NonrootLinePermutation anchor.representative.1) (point : Definition51FullConfiguration d (s + (q + k))) :
      fullRegularPlacementTerm (s_le_N := Nat.le_add_right s (q + k)) two hd positive tau
        (placed.permutationToFiber permutation) density point =
      if full : anchor.representative.1.data.IsFull then
        fullRegularRetainedComplementTerm (s_le_N := Nat.le_add_right s (q + k)) two hd positive tau
          (regularAnchorFullSectorClass cls oldFits anchor full permutation (q + k) (Nat.le_add_right q k)) density point
      else 0 := by
    by_cases full : anchor.representative.1.data.IsFull
    · rw [dite_eq_left full]
      rw [fullRegularPlacementTerm, dite_eq_left (show retainedClassIsFull (placed.permutationToFiber permutation).1.1.1 from full)]
      rfl
    · rw [dite_eq_right full]
      exact dite_eq_right full
  change normalizedFullRegularSectorTerm (fits := Nat.le_add_right s (q + k)) two hd positive tau cls density head = _
  rw [normalizedFullRegularSectorTerm, dite_eq_left (Nat.le_add_right q k), Nat.add_sub_cancel_left]
  rw [fullRegularSubsetTailIntegral, regular_placement_tsum_eq_permutationSum placed]
  unfold Definition537PhysicalRegularTailPlacementAnchor.permutationSum
  simp_rw [termRead]
  by_cases full : anchor.representative.1.data.IsFull
  · simp only [dite_eq_left full]
    rfl
  · simp only [dite_eq_right full, integral_zero, Finset.sum_const_zero, mul_zero]

/-- The original broad normalized error sector retains its entire
coherent permutation family and its original absolute full majorants. -/
theorem normalizedFullErrorSectorTerm_coherent
    {d ell s oldN : ℕ} {parameters : Definition57Parameters} (cls : Definition511FError parameters ell s)
    (oldFits : definition537Definition511FErrorParticleCount cls - s ≤ oldN)
    (anchor : Definition537PhysicalErrorTailPlacementAnchor cls
      (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset oldN cls oldFits))
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (k : ℕ) (density : Definition51FullConfiguration d (s + ((definition537Definition511FErrorParticleCount cls - s) + k)) → ℝ)
    (head : Configuration d s) :
    let q := definition537Definition511FErrorParticleCount cls - s
    normalizedFullErrorSectorTerm hd positive tau cls density head =
      if full : anchor.representative.1.data.IsFull then
        (definition48InverseFactorialReal q * definition48InverseFactorialReal k) *
          ∑ permutation : NonrootLinePermutation anchor.representative.1,
            ∫ tail : Configuration d (q + k), fullErrorRetainedComplementMajorant
              (errorAnchorFullSectorClass cls oldFits anchor full permutation (q + k) (Nat.le_add_right q k)) hd positive tau
              density (actualTailAppend head tail)
      else 0 := by
  let q := definition537Definition511FErrorParticleCount cls - s
  let placed := errorNormalizedAnchor_inSector cls oldFits anchor (q + k) (Nat.le_add_right q k)
  have termRead (permutation : NonrootLinePermutation anchor.representative.1) (point : Definition51FullConfiguration d (s + (q + k))) :
      fullErrorPlacementTerm hd positive tau (placed.permutationToFiber permutation) density point =
      if full : anchor.representative.1.data.IsFull then
        fullErrorRetainedComplementMajorant
          (errorAnchorFullSectorClass cls oldFits anchor full permutation (q + k) (Nat.le_add_right q k)) hd positive tau density point
      else 0 := by
    by_cases full : anchor.representative.1.data.IsFull
    · rw [dite_eq_left full]
      rw [fullErrorPlacementTerm, dite_eq_left (show retainedClassIsFull (placed.permutationToFiber permutation).1.1.1 from full)]
      rfl
    · rw [dite_eq_right full]
      exact dite_eq_right full
  change normalizedFullErrorSectorTerm hd positive tau cls density head = _
  rw [normalizedFullErrorSectorTerm, dite_eq_left (Nat.le_add_right q k), Nat.add_sub_cancel_left]
  rw [fullErrorSubsetTailIntegral, placed.tsum_eq_permutationSum (anchor_faithful placed)]
  unfold Definition537PhysicalErrorTailPlacementAnchor.permutationSum
  simp_rw [termRead]
  by_cases full : anchor.representative.1.data.IsFull
  · simp only [dite_eq_left full]
    rfl
  · simp only [dite_eq_right full, integral_zero, Finset.sum_const_zero, mul_zero]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological

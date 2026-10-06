module

public import Boltzmann.HardSphere.Section5FullPlacementTailNormalization
public import Boltzmann.HardSphere.Proposition512Equation537PhysicalRegularPairTailFinite

/-!
# Complete actual integrated subset covariance

Use the existing finite honest placement fibers and their exact normalization
equivalences. Actual physical covariance and tail-volume invariance identify
the integrated terms; reindexing the complete fibers gives equality of the
whole subset aggregates. No individual permutation term is assumed constant.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open scoped NNReal BigOperators
noncomputable section

variable {d ell s n : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ s + n}
  (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

/-- The complete actual full regular marginal aggregate at a literal
admissible tail subset, retaining every honest placement. -/
def fullRegularSubsetTailIntegral {cls : Definition511F parameters ell s}
    (subset : Definition537PhysicalRegularAdmissibleTailSubset n cls)
    (density : Definition51FullConfiguration d (s + n) → ℝ) (head : Configuration d s) : ℝ :=
  ∑' placement : Definition537PhysicalRegularTailPlacementFiber subset,
    ∫ tail : Configuration d n,
      fullRegularPlacementTerm (s_le_N := s_le_N) two hd positive tau placement density (actualTailAppend head tail)

/-- The complete actual full error marginal majorant at the same original
subset/placement coordinates. -/
def fullErrorSubsetTailIntegral {cls : Definition511FError parameters ell s}
    (subset : Definition537PhysicalErrorAdmissibleTailSubset n cls)
    (density : Definition51FullConfiguration d (s + n) → ℝ) (head : Configuration d s) : ℝ :=
  ∑' placement : Definition537PhysicalErrorTailPlacementFiber subset,
    ∫ tail : Configuration d n,
      fullErrorPlacementTerm hd positive tau placement density (actualTailAppend head tail)

/-- The complete actual regular subset aggregates agree for symmetric
input on ONE root conull set before ALL signed densities. -/
theorem ae_fullRegularSubsetTailIntegral_eq {cls : Definition511F parameters ell s}
    (first second : Definition537PhysicalRegularAdmissibleTailSubset n cls) :
    let admissible := definition537TailSubsetNormalizationNatPermutation_admissible s first second
    ∀ᵐ head : Configuration d s ∂volume, ∀ density : Definition51FullConfiguration d (s + n) → ℝ,
      (∀ initial, density (fun label => initial (admissible.toParticleLabelPerm label)) = density initial) →
      fullRegularSubsetTailIntegral (s_le_N := s_le_N) two hd positive tau first density head =
        fullRegularSubsetTailIntegral (s_le_N := s_le_N) two hd positive tau second density head := by
  letI := definition537PhysicalRegularTailPlacementFiber_finite first
  have allPlacements := ae_all_iff.mpr
    (fun placement : Definition537PhysicalRegularTailPlacementFiber first =>
      ae_fullRegularPlacementTailIntegral_normalize (s_le_N := s_le_N) two hd positive tau first second placement)
  filter_upwards [allPlacements] with head transport
  intro density symmetric
  unfold fullRegularSubsetTailIntegral
  calc
    _ = ∑' placement : Definition537PhysicalRegularTailPlacementFiber first,
        ∫ tail : Configuration d n,
          fullRegularPlacementTerm (s_le_N := s_le_N) two hd positive tau
            (definition537PhysicalRegularTailPlacementFiberNormalize first second placement) density
            (actualTailAppend head tail) := by
      apply tsum_congr
      intro placement
      exact transport placement density symmetric
    _ = _ := (definition537PhysicalRegularTailPlacementFiberNormalizeEquiv first second).tsum_eq
      (fun placement => ∫ tail : Configuration d n,
        fullRegularPlacementTerm (s_le_N := s_le_N) two hd positive tau placement density (actualTailAppend head tail))

/-- The complete actual full error subset majorants have the same original
integrated covariance, with one root conull set before all signed densities. -/
theorem ae_fullErrorSubsetTailIntegral_eq {cls : Definition511FError parameters ell s}
    (first second : Definition537PhysicalErrorAdmissibleTailSubset n cls) :
    let admissible := definition537TailSubsetNormalizationNatPermutation_admissible s first second
    ∀ᵐ head : Configuration d s ∂volume, ∀ density : Definition51FullConfiguration d (s + n) → ℝ,
      (∀ initial, density (fun label => initial (admissible.toParticleLabelPerm label)) = density initial) →
      fullErrorSubsetTailIntegral hd positive tau first density head =
        fullErrorSubsetTailIntegral hd positive tau second density head := by
  letI := definition537PhysicalErrorTailPlacementFiber_finite first
  have allPlacements := ae_all_iff.mpr
    (fun placement : Definition537PhysicalErrorTailPlacementFiber first =>
      ae_fullErrorPlacementTailIntegral_normalize hd positive tau first second placement)
  filter_upwards [allPlacements] with head transport
  intro density symmetric
  unfold fullErrorSubsetTailIntegral
  calc
    _ = ∑' placement : Definition537PhysicalErrorTailPlacementFiber first,
        ∫ tail : Configuration d n,
          fullErrorPlacementTerm hd positive tau
            (definition537PhysicalErrorTailPlacementFiberNormalize first second placement) density
            (actualTailAppend head tail) := by
      apply tsum_congr
      intro placement
      exact transport placement density symmetric
    _ = _ := (definition537PhysicalErrorTailPlacementFiberNormalizeEquiv first second).tsum_eq
      (fun placement => ∫ tail : Configuration d n,
        fullErrorPlacementTerm hd positive tau placement density (actualTailAppend head tail))

end
end Boltzmann.HardSphere.Section5ActualAE.Topological

module

public import Boltzmann.HardSphere.Section5DiscardedActualFlow
public import Boltzmann.HardSphere.Section5ActualSubsetNullImages
public import Boltzmann.HardSphere.Section5ActualRealizedPairFactors

/-!
# The actual discarded factor is the proper-subset C BODY operator

Both sides use their original complete raw fibers. Actual null-image
control removes the input comparison exceptions at one output set before
all signed densities. No operator identity or summability is assumed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {d N ell : ℕ}

/-- Actual subset dynamics weighted by the complete original molecule BODY. -/
def actualSubsetBodyOperator (M : Definition53OneLayerCMolecule N ell)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ) (tau : PositiveLayerWidth)
    (density : Definition51FullConfiguration d N → ℝ) (output : Definition51FullConfiguration d N) : ℝ :=
  phaseFiberSumReal (actualSubsetExtendedFlow M.particleSet hd positive Lambda Gamma tau.1)
    (fun initial => if actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1 M initial then density initial else 0)
    output

variable {s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

/-- The original discarded operator equals the actual C BODY operator on
the literal complementary subset, for every signed density on one output
conull set. This holds in both the regular and error regimes. -/
theorem ae_sourceDiscardedOperator_eq_actualBody (capPositive : 1 ≤ parameters.Lambda) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        phaseFiberSumReal (sourceDiscardedGeometricFlow hd positive tau split.source tau.1)
            (fun initial => sourceDiscardedForestFactor hd positive tau split.source initial * density initial) output =
          actualSubsetBodyOperator
            (restrictedCBaseMolecule (retainedBaseOriginal split) (discardedBaseRegion split))
            hd positive parameters.Lambda parameters.Gamma tau density output := by
  let M := restrictedCBaseMolecule (retainedBaseOriginal split) (discardedBaseRegion split)
  let first := sourceDiscardedGeometricFlow hd positive tau split.source tau.1
  let second := actualSubsetExtendedFlow M.particleSet hd positive parameters.Lambda parameters.Gamma tau.1
  let support := {initial : Definition51FullConfiguration d N |
    actualTopologicalMoleculeEvent hd positive parameters.Lambda parameters.Gamma tau.1 M initial}
  have firstNull (bad : Set (Definition51FullConfiguration d N)) (null : volume bad = 0) :
      volume (first '' bad) = 0 := fold_null hd positive tau _ tau.1 _ bad null
  have secondNull (bad : Set (Definition51FullConfiguration d N)) (null : volume bad = 0) :
      volume (second '' bad) = 0 :=
    actualSubsetExtendedFlow_null_image M hd positive parameters.Lambda parameters.Gamma tau.1 bad null
  have good : ∀ᵐ initial ∂volume,
      (initial ∈ support ↔ initial ∈ support) ∧ (initial ∈ support → first initial = second initial) := by
    filter_upwards [ae_sourceDiscardedGeometricFlow_eq_actualSubset split hd positive tau capPositive]
      with initial comparison
    exact ⟨Iff.rfl, fun body => comparison body tau.1 le_rfl⟩
  have finiteFirst (output : Definition51FullConfiguration d N) :
      {initial | first initial = output ∧ initial ∈ support}.Finite :=
    ((sourceSplitGeometricFlow_finite_fibers hd positive tau split.source tau.1 output).2).subset
      (fun _ member => member.1)
  have badNull : volume {initial | sourceDiscardedForestFactor hd positive tau split.source initial ≠
      if initial ∈ support then 1 else 0} = 0 :=
    ae_iff.mp (ae_sourceDiscardedForestFactor_eq_body split hd positive tau)
  filter_upwards [Section5OriginalUnsignedOperatorNaturality.ae_raw_fibers_of_supported_null_images
    first second support support good
    (fun bad null => firstNull _ (measure_mono_null Set.inter_subset_left null))
    (fun bad null => secondNull _ (measure_mono_null Set.inter_subset_left null)) finiteFirst,
    measure_eq_zero_iff_ae_notMem.mp (firstNull _ badNull)] with output raw avoids
  intro density
  have weight : phaseFiberSumReal first
      (fun initial => sourceDiscardedForestFactor hd positive tau split.source initial * density initial) output =
      phaseFiberSumReal first (support.indicator density) output := by
    apply tsum_congr
    intro initial
    have same : sourceDiscardedForestFactor hd positive tau split.source initial.1 =
        if initial.1 ∈ support then 1 else 0 := by
      by_contra different
      exact avoids ⟨initial.1, different, initial.2⟩
    dsimp only
    rw [same]
    by_cases member : initial.1 ∈ support
    · rw [ite_eq_left member, one_mul, Set.indicator_of_mem member]
    · rw [ite_eq_right member, zero_mul, Set.indicator_of_notMem member]
  exact weight.trans (raw.1 density).2.2

/-- The coefficient-one realized-pair expansion now uses this actual
subset BODY operator for its discarded factor, before arbitrary densities. -/
theorem ae_actualRealizedPairDiscardedOperator_eq_actualBody (two : 2 ≤ parameters.Lambda) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ (pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two)
        (density : Definition51FullConfiguration d N → ℝ),
        actualRealizedPairDiscardedOperator two hd positive tau pair density output =
          actualSubsetBodyOperator
            (restrictedCBaseMolecule (retainedBaseOriginal (actualRealizedPairSplit two pair))
              (discardedBaseRegion (actualRealizedPairSplit two pair)))
            hd positive parameters.Lambda parameters.Gamma tau density output := by
  letI := definition510PhysicalCreatedClass_finite (N := N) (ell := ell) (s_le_N := s_le_N) two
  letI : Finite (ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two) :=
    Finite.of_surjective (fullCreatedPaperPairEquiv two) (fullCreatedPaperPairEquiv two).surjective
  exact ae_all_iff.mpr (fun pair => ae_sourceDiscardedOperator_eq_actualBody
    (actualRealizedPairSplit two pair) hd positive tau (by omega))

end
end Boltzmann.HardSphere.Section5ActualAE.Topological

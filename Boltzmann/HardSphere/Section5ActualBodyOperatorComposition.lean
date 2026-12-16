module

public import Boltzmann.HardSphere.Section5DiscardedCanonicalOperator
public import Boltzmann.HardSphere.Section5ActualSubsetClassOperator

/-!
# Actual C-body operators inside the retained operator

Actual forward null images make replacement of an inner operator valid
on every raw predecessor, simultaneously for all densities and outer
weights. The full subset C-class sum uses the same BODY operator.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

/-- An inner operator equality on one input set survives an actual outer
raw transfer on one output set before ALL weights and ALL signed densities. -/
theorem ae_phaseFiberSumReal_comp_congr_of_null_images
    {X : Type*} [MeasureSpace X] (flow : X → X)
    (nullImages : ∀ bad : Set X, volume bad = 0 → volume (flow '' bad) = 0)
    (first second : (X → ℝ) → X → ℝ)
    (same : ∀ᵐ initial ∂volume, ∀ density : X → ℝ, first density initial = second density initial) :
    ∀ᵐ output : X ∂volume, ∀ (weight density : X → ℝ),
      phaseFiberSumReal flow (fun initial => weight initial * first density initial) output =
        phaseFiberSumReal flow (fun initial => weight initial * second density initial) output := by
  have null : volume {initial | ¬ ∀ density : X → ℝ, first density initial = second density initial} = 0 :=
    ae_iff.mp same
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (nullImages _ null)] with output outside
  intro weight density
  apply tsum_congr
  intro initial
  have every : ∀ density : X → ℝ, first density initial.1 = second density initial.1 := by
    by_contra absent
    exact outside ⟨initial.1, absent, initial.2⟩
  exact congrArg (fun value => weight initial.1 * value) (every density)

variable {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

/-- Replace the discarded factor INSIDE the actual retained raw operator,
on one output set before every retained weight and every signed density. -/
theorem ae_retained_comp_discarded_eq_ownC :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ (weight density : Definition51FullConfiguration d N → ℝ),
        phaseFiberSumReal
            (canonicalGeometricUpdate (retainedCanonicalOneLayer split) (retainedCanonicalDeletion split)
              (retainedCanonical_labelBounds split) hd positive tau tau.1)
            (fun intermediate => weight intermediate *
              phaseFiberSumReal (sourceDiscardedGeometricFlow hd positive tau split.source tau.1)
                (fun initial => sourceDiscardedForestFactor hd positive tau split.source initial * density initial)
                intermediate) output =
          phaseFiberSumReal
            (canonicalGeometricUpdate (retainedCanonicalOneLayer split) (retainedCanonicalDeletion split)
              (retainedCanonical_labelBounds split) hd positive tau tau.1)
            (fun intermediate => weight intermediate * actualSubsetBodyOperator
              (discardedCanonicalCMolecule split) hd positive parameters.Lambda parameters.Gamma tau density intermediate)
            output :=
  ae_phaseFiberSumReal_comp_congr_of_null_images _
    (canonicalGeometricUpdate_null_image (retainedCanonicalOneLayer split) (retainedCanonicalDeletion split)
      (retainedCanonical_labelBounds split) hd positive tau tau.1) _ _
    (ae_sourceDiscardedOperator_eq_ownC split hd positive tau)

omit split in
/-- The full actual subset flow is the complete normalized physical C-class
sum of these SAME BODY operators. Signed and absolute sums are legitimate,
and the original ambient complement is frozen, including for the empty subset. -/
theorem ae_actualSubsetOperator_eq_bodyCClassSum
    (lambda : Definition51ParticleSubset N) (capPositive : 1 ≤ parameters.Lambda) (ellPositive : 1 ≤ ell) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        Summable (fun cls : NormalizedPhysicalCClass (actualSubsetParticleCount lambda) ell parameters.Lambda parameters.Gamma =>
          actualSubsetBodyOperator (actualSubsetClassMolecule lambda cls) hd positive parameters.Lambda parameters.Gamma tau
            (fun initial => |density initial|) output) ∧
        Summable (fun cls : NormalizedPhysicalCClass (actualSubsetParticleCount lambda) ell parameters.Lambda parameters.Gamma =>
          actualSubsetBodyOperator (actualSubsetClassMolecule lambda cls) hd positive parameters.Lambda parameters.Gamma tau density output) ∧
        phaseFiberSumReal (actualSubsetExtendedFlow lambda hd positive parameters.Lambda parameters.Gamma tau.1) density output =
          ∑' cls : NormalizedPhysicalCClass (actualSubsetParticleCount lambda) ell parameters.Lambda parameters.Gamma,
            actualSubsetBodyOperator (actualSubsetClassMolecule lambda cls) hd positive parameters.Lambda parameters.Gamma tau density output :=
  ae_actualSubsetOperator_eq_ambientCClassSum lambda hd positive tau capPositive ellPositive

end
end Boltzmann.HardSphere.Section5ActualAE.Topological

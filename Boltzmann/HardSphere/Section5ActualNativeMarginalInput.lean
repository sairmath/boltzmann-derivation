module

public import Boltzmann.HardSphere.Section5CanonicalMarginalSymmetry

/-!
# Original previous marginals inside complete native geometric operators

The exact selected-label injection proves the retained count fits. Original
AE density symmetry identifies its signed and absolute complementary input
marginals with the original standard tail. Genuine forward null images
propagate both identities through every raw predecessor, before all weights.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Section4ActualAE
open Definition317ActualGeometricDynamics
open scoped NNReal
noncomputable section
local instance nativeMarginalInputComplementFintype {N : ℕ} (lambda : Definition51ParticleSubset N) :
    Fintype (Definition51ComplementLabel lambda) := Subtype.fintype _

private theorem marginals_of_count
    {d N ell k : ℕ} (M : Definition57OneLayerMolecule ell)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (count : N = M.molecule.data.incidence.lineCount + k)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (caps : ℕ → ℕ) (Gamma : ℕ) (tau : ℝ≥0) (L : ℕ) (f0 : OneParticleProbabilityDensity d) :
    let chart := canonicalProductCoordinates M bounds d
    let density := actualPreviousLayerDensity hd positive caps Gamma tau L f0 N
    let sector := actualTruncatedInitialSector hd positive caps Gamma tau L f0
    ∀ᵐ head : Configuration d M.molecule.data.incidence.lineCount ∂volume,
      (∫ complement : Definition51ComplementConfiguration d
          (definition510Equation517LabeledMoleculeParticleSubset N M.molecule), density (chart.symm (head, complement))) =
        (∫ tail : Configuration d k, sector (M.molecule.data.incidence.lineCount + k) (appendConfiguration head tail)) ∧
      (∫ complement : Definition51ComplementConfiguration d
          (definition510Equation517LabeledMoleculeParticleSubset N M.molecule), |density (chart.symm (head, complement))|) =
        ∫ tail : Configuration d k, |sector (M.molecule.data.incidence.lineCount + k) (appendConfiguration head tail)| := by
  subst N
  have signed := ae_actualPreviousCanonicalMarginal_eq_standardTail M bounds hd positive caps Gamma tau L f0
  have absolute := ae_canonicalComplementMarginal_eq_standardTail M bounds
    (fun initial => |actualPreviousLayerDensity hd positive caps Gamma tau L f0 _ initial|)
    (fun permutation => (ae_actualPreviousLayerDensity_symmetric hd positive caps Gamma tau L f0 permutation).fun_comp abs)
  filter_upwards [signed, absolute] with head first second
  refine ⟨first, ?_⟩
  simpa only [actualPreviousLayerDensity, ← definition51FullConfigurationMeasurableEquiv_apply,
    MeasurableEquiv.apply_symm_apply] using second

/-- Both original previous input marginals may be replaced by their exact
standard tails inside the complete native geometric operator. One output
conull set works for every multiplier, including full signed Penrose and
chronological error weights. -/
theorem ae_actualNativeOperator_standardMarginal
    {d N ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (caps : ℕ → ℕ) (Gamma L : ℕ) (f0 : OneParticleProbabilityDensity d) :
    let m := M.molecule.data.incidence.lineCount
    let chart := canonicalProductCoordinates M bounds d
    let density := actualPreviousLayerDensity hd positive caps Gamma tau.1 L f0 N
    let sector := actualTruncatedInitialSector hd positive caps Gamma tau.1 L f0
    let flow := fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial tau.1
    ∀ᵐ output : Configuration d m ∂volume, ∀ weight : Configuration d m → ℝ,
      phaseFiberSumReal flow (fun initial => weight initial *
        ∫ complement : Definition51ComplementConfiguration d
          (definition510Equation517LabeledMoleculeParticleSubset N M.molecule), density (chart.symm (initial, complement))) output =
      phaseFiberSumReal flow (fun initial => weight initial *
        ∫ tail : Configuration d (N - m), sector (m + (N - m)) (appendConfiguration initial tail)) output ∧
      phaseFiberSumReal flow (fun initial => weight initial *
        ∫ complement : Definition51ComplementConfiguration d
          (definition510Equation517LabeledMoleculeParticleSubset N M.molecule), |density (chart.symm (initial, complement))|) output =
      phaseFiberSumReal flow (fun initial => weight initial *
        ∫ tail : Configuration d (N - m), |sector (m + (N - m)) (appendConfiguration initial tail)|) output := by
  let m := M.molecule.data.incidence.lineCount
  have fits : m ≤ N := by
    have bound := Fintype.card_le_of_injective (canonicalPhysicalInputEmbedding M bounds)
      (canonicalPhysicalInputEmbedding M bounds).injective
    simpa only [Fintype.card_fin] using bound
  have count : N = m + (N - m) := (Nat.add_sub_of_le fits).symm
  have same := marginals_of_count M bounds count hd positive caps Gamma tau.1 L f0
  let chart := canonicalProductCoordinates M bounds d
  let density := actualPreviousLayerDensity hd positive caps Gamma tau.1 L f0 N
  let sector := actualTruncatedInitialSector hd positive caps Gamma tau.1 L f0
  let flow := fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial tau.1
  let first := fun initial : Configuration d m => ∫ complement : Definition51ComplementConfiguration d
    (definition510Equation517LabeledMoleculeParticleSubset N M.molecule), density (chart.symm (initial, complement))
  let second := fun initial : Configuration d m => ∫ tail : Configuration d (N - m),
    sector (m + (N - m)) (appendConfiguration initial tail)
  let firstAbs := fun initial : Configuration d m => ∫ complement : Definition51ComplementConfiguration d
    (definition510Equation517LabeledMoleculeParticleSubset N M.molecule), |density (chart.symm (initial, complement))|
  let secondAbs := fun initial : Configuration d m => ∫ tail : Configuration d (N - m),
    |sector (m + (N - m)) (appendConfiguration initial tail)|
  have badNull : volume {initial | ¬ (first initial = second initial ∧ firstAbs initial = secondAbs initial)} = 0 := ae_iff.mp same
  have imageNull : volume (flow '' {initial | ¬ (first initial = second initial ∧ firstAbs initial = secondAbs initial)}) = 0 :=
    volume_image_alexanderModifiedFlow_of_null hd positive
      (allOGeometricGoverning deleted Identity.equivFin tau) tau.1 badNull
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp imageNull] with output outside
  intro weight
  have atInput (initial : {initial : Configuration d m // flow initial = output}) :
      first initial.1 = second initial.1 ∧ firstAbs initial.1 = secondAbs initial.1 := by
    by_contra different
    exact outside ⟨initial.1, different, initial.2⟩
  constructor
  · exact tsum_congr (fun initial => congrArg (fun value => weight initial.1 * value) (atInput initial).1)
  · exact tsum_congr (fun initial => congrArg (fun value => weight initial.1 * value) (atInput initial).2)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological

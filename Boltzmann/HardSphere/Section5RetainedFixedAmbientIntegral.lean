module

public import Boltzmann.HardSphere.Section5RetainedAmbientPenroseWeight
public import Boltzmann.HardSphere.Section5ActualRetainedComplementIntegral

/-!
# The complete retained marginal uses one fixed ambient presentation

After the actual complementary T is integrated out, replace the native
weight by its identical fixed-sector presentation. The genuine forward
null-image law removes every exceptional weight predecessor, so no
pointwise covariance assumption is used in the original raw operator.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open Definition317ActualGeometricDynamics
open scoped NNReal
noncomputable section
local instance fixedAmbientComplementFintype {N : ℕ} (lambda : Definition51ParticleSubset N) :
    Fintype (Definition51ComplementLabel lambda) := Subtype.fintype _

variable {d K N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) s_le_N).AllRootComponentsSmall
    parameters.Lambda split.source.2.1.1)
  (bounds : ∀ line, (retainedCanonicalOneLayer split).molecule.labels line ∈ Finset.Icc 1 K)

local notation "M" => retainedCanonicalOneLayer split
local notation "chart" => canonicalProductCoordinates M (retainedCanonical_labelBounds split) d
local notation "Complement" => Definition51ComplementConfiguration d
  (definition510Equation517LabeledMoleculeParticleSubset N
    (Definition57OneLayerMolecule.molecule (retainedCanonicalOneLayer split)))
local notation "nativeFlow" => fun initial => geometricTrajectory (retainedCanonicalDeletion split)
  Identity.equivFin hd positive tau initial (Subtype.val tau)

private theorem ae_native_operator_eq :
    ∀ᵐ output : Configuration d (M).molecule.data.incidence.lineCount ∂volume,
      ∀ density : Configuration d (M).molecule.data.incidence.lineCount → ℝ,
        phaseFiberSumReal nativeFlow
          (fun initial => retainedNativePenroseWeight hd positive tau split small initial * density initial) output =
        phaseFiberSumReal nativeFlow
          (fun initial => retainedNativeAmbientPenroseWeight hd positive tau split small bounds initial * density initial) output := by
  have same := ae_retainedNativePenroseWeight_ambient_eq hd positive tau split small bounds
  have badNull : volume {initial | retainedNativePenroseWeight hd positive tau split small initial ≠
      retainedNativeAmbientPenroseWeight hd positive tau split small bounds initial} = 0 := ae_iff.mp same
  have imageNull : volume (nativeFlow '' {initial | retainedNativePenroseWeight hd positive tau split small initial ≠
      retainedNativeAmbientPenroseWeight hd positive tau split small bounds initial}) = 0 :=
    volume_image_alexanderModifiedFlow_of_null hd positive
      (allOGeometricGoverning (retainedCanonicalDeletion split) Identity.equivFin tau) tau.1 badNull
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp imageNull] with output outside
  intro density
  apply tsum_congr
  intro initial
  have equal : retainedNativePenroseWeight hd positive tau split small initial.1 =
      retainedNativeAmbientPenroseWeight hd positive tau split small bounds initial.1 := by
    by_contra different
    exact outside ⟨initial.1, different, initial.2⟩
  exact congrArg (fun value => value * density initial.1) equal

/-- The original complete retained term, including actual complementary
T, integrates to the same fixed-presentation signed native operator on
the original density marginal. This is the sectorwise (5.38)--(5.39) step. -/
theorem ae_retainedComplementOperator_fixedAmbientIntegral
    (density : Definition51FullConfiguration d N → ℝ) (inputL1 : Integrable density volume) :
    ∀ᵐ output : Configuration d (M).molecule.data.incidence.lineCount ∂volume,
      (∫ complement : Complement,
        retainedActualPenroseOperator hd positive tau split small
          (phaseFiberSumReal (actualSubsetExtendedFlow
            (Finset.univ \ definition510Equation517LabeledMoleculeParticleSubset N (M).molecule)
            hd positive parameters.Lambda parameters.Gamma tau.1) density)
          ((chart).symm (output, complement))) =
      phaseFiberSumReal nativeFlow
        (fun initial => retainedNativeAmbientPenroseWeight hd positive tau split small bounds initial *
          ∫ complement : Complement, density ((chart).symm (initial, complement))) output := by
  filter_upwards [ae_retainedComplementOperator_integral hd positive tau split small density inputL1,
    ae_native_operator_eq hd positive tau split small bounds] with output integrate compare
  exact integrate.trans (compare _)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological

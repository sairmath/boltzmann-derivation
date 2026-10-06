module

public import Boltzmann.HardSphere.Section5CanonicalComplementMass
public import Boltzmann.HardSphere.Section5RetainedPenroseMarginal
public import Boltzmann.HardSphere.Section5FullRegularComplementNormalization

/-!
# Removing actual complementary T from the complete retained term

Combine exact complementary conditional mass with the retained Penrose
marginal theorem. Native geometric forward null images remove every bad
marginal predecessor. All original factors and raw fibers are retained.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open Definition317ActualGeometricDynamics
open scoped NNReal
noncomputable section
local instance actualRetainedIntegralComplementFintype {N : ℕ} (lambda : Definition51ParticleSubset N) :
    Fintype (Definition51ComplementLabel lambda) := Subtype.fintype _

variable {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) s_le_N).AllRootComponentsSmall
    parameters.Lambda split.source.2.1.1)

local notation "M" => retainedCanonicalOneLayer split
local notation "bounds" => retainedCanonical_labelBounds split
local notation "chart" => canonicalProductCoordinates M bounds d
local notation "Complement" => Definition51ComplementConfiguration d
  (definition510Equation517LabeledMoleculeParticleSubset N
    (Definition57OneLayerMolecule.molecule (retainedCanonicalOneLayer split)))

/-- Original complementary T disappears from the full signed retained
marginal, leaving precisely the native retained operator of the input marginal. -/
theorem ae_retainedComplementOperator_integral
    (density : Definition51FullConfiguration d N → ℝ) (inputL1 : Integrable density volume) :
    ∀ᵐ output : Configuration d (M).molecule.data.incidence.lineCount ∂volume,
      (∫ complement : Complement,
        retainedActualPenroseOperator hd positive tau split small
          (phaseFiberSumReal (actualSubsetExtendedFlow
            (Finset.univ \ definition510Equation517LabeledMoleculeParticleSubset N (M).molecule)
            hd positive parameters.Lambda parameters.Gamma tau.1) density)
          ((chart).symm (output, complement))) =
      phaseFiberSumReal
        (fun initial => geometricTrajectory (retainedCanonicalDeletion split) Identity.equivFin
          hd positive tau initial tau.1)
        (fun initial => retainedNativePenroseWeight hd positive tau split small initial *
          ∫ complement : Complement, density ((chart).symm (initial, complement))) output := by
  let complementSet := Finset.univ \ definition510Equation517LabeledMoleculeParticleSubset N (M).molecule
  let evolved := phaseFiberSumReal
    (actualSubsetExtendedFlow complementSet hd positive parameters.Lambda parameters.Gamma tau.1) density
  have capPositive : 1 ≤ parameters.Lambda := (by decide : 1 ≤ 2).trans split.two_le_Lambda
  have evolvedL1 := (integrable_integral_actualSubsetOperator complementSet hd positive
    parameters.Lambda parameters.Gamma capPositive tau.1 density inputL1).1
  let before := fun initial : Configuration d (M).molecule.data.incidence.lineCount =>
    ∫ complement : Complement, density ((chart).symm (initial, complement))
  let after := fun initial : Configuration d (M).molecule.data.incidence.lineCount =>
    ∫ complement : Complement, evolved ((chart).symm (initial, complement))
  have same : after =ᵐ[volume] before := ae_canonicalComplementOperator_integral M bounds
    hd positive parameters.Lambda parameters.Gamma tau.1 capPositive density inputL1
  have badNull : volume {initial | after initial ≠ before initial} = 0 := ae_iff.mp same
  let native := fun initial => geometricTrajectory (retainedCanonicalDeletion split) Identity.equivFin
    hd positive tau initial tau.1
  have imageNull : volume (native '' {initial | after initial ≠ before initial}) = 0 :=
    volume_image_alexanderModifiedFlow_of_null hd positive
      (allOGeometricGoverning (retainedCanonicalDeletion split) Identity.equivFin tau) tau.1 badNull
  filter_upwards [ae_retainedActualPenroseOperator_complementIntegral hd positive tau split small evolved evolvedL1,
    measure_eq_zero_iff_ae_notMem.mp imageNull] with output integrate outside
  refine integrate.trans ?_
  apply tsum_congr
  intro initial
  have equal : after initial.1 = before initial.1 := by
    by_contra different
    exact outside ⟨initial.1, different, initial.2⟩
  exact congrArg (fun value => retainedNativePenroseWeight hd positive tau split small initial.1 * value) equal

end
end Boltzmann.HardSphere.Section5ActualAE.Topological

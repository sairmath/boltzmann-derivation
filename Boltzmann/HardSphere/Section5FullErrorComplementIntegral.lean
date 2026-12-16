module

public import Boltzmann.HardSphere.Section5CanonicalComplementMass
public import Boltzmann.HardSphere.Section5CanonicalPaperMarginal
public import Boltzmann.HardSphere.Section5FullErrorRetainedOperator

/-!
# Complementary T disappears from every full original error majorant

Use each error molecule's own full chronological paper operator. The
absolute original density and whole error carrier remain unchanged.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open Definition317ActualGeometricDynamics
open scoped NNReal
noncomputable section
local instance fullErrorIntegralComplementFintype {N : ℕ} (lambda : Definition51ParticleSubset N) :
    Fintype (Definition51ComplementLabel lambda) := Subtype.fintype _

variable {d N ell s : ℕ} {parameters : Definition57Parameters}
  (retained : FullErrorRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters))
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

local notation "M" => fullErrorRetainedOneLayer retained
local notation "deleted" => fullErrorRetainedDeletion retained
local notation "bounds" => fullErrorRetained_labelBounds retained
local notation "chart" => canonicalProductCoordinates M bounds d
local notation "Complement" => Definition51ComplementConfiguration d
  (definition510Equation517LabeledMoleculeParticleSubset N
    (Definition57OneLayerMolecule.molecule (fullErrorRetainedOneLayer retained)))

/-- The entire broad original error majorant reduces to its own native
chronological operator of the original absolute-density marginal. -/
theorem ae_fullErrorRetainedMajorant_complementIntegral
    (capPositive : 1 ≤ parameters.Lambda)
    (density : Definition51FullConfiguration d N → ℝ) (inputL1 : Integrable density volume) :
    ∀ᵐ output : Configuration d (M).molecule.data.incidence.lineCount ∂volume,
      (∫ complement : Complement, fullErrorRetainedComplementMajorant retained hd positive tau density
        ((chart).symm (output, complement))) =
      phaseFiberSumReal (fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial tau.1)
        (fun initial => canonicalNativePaperWeight M deleted bounds hd positive parameters.Lambda parameters.Gamma
          tau (fullErrorRetainedIndex retained) initial *
          ∫ complement : Complement, |density ((chart).symm (initial, complement))|) output := by
  let evolved := phaseFiberSumReal
    (actualSubsetExtendedFlow (fullErrorComplementParticles retained) hd positive parameters.Lambda parameters.Gamma tau.1)
    (fun initial => |density initial|)
  have evolvedL1 := (integrable_integral_actualSubsetOperator (fullErrorComplementParticles retained) hd positive
    parameters.Lambda parameters.Gamma capPositive tau.1 _ inputL1.abs).1
  let before := fun initial : Configuration d (M).molecule.data.incidence.lineCount =>
    ∫ complement : Complement, |density ((chart).symm (initial, complement))|
  let after := fun initial : Configuration d (M).molecule.data.incidence.lineCount =>
    ∫ complement : Complement, evolved ((chart).symm (initial, complement))
  have same : after =ᵐ[volume] before := ae_canonicalComplementOperator_integral M bounds
    hd positive parameters.Lambda parameters.Gamma tau.1 capPositive _ inputL1.abs
  have badNull : volume {initial | after initial ≠ before initial} = 0 := ae_iff.mp same
  let native := fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial tau.1
  have imageNull : volume (native '' {initial | after initial ≠ before initial}) = 0 :=
    volume_image_alexanderModifiedFlow_of_null hd positive
      (allOGeometricGoverning deleted Identity.equivFin tau) tau.1 badNull
  filter_upwards [ae_canonicalPaperOperator_complementIntegral M deleted bounds hd positive
    parameters.Lambda parameters.Gamma tau (fullErrorRetainedIndex retained) capPositive evolved evolvedL1,
    measure_eq_zero_iff_ae_notMem.mp imageNull] with output integrate outside
  refine integrate.trans ?_
  apply tsum_congr
  intro initial
  have equal : after initial.1 = before initial.1 := by
    by_contra different
    exact outside ⟨initial.1, different, initial.2⟩
  exact congrArg (fun value => canonicalNativePaperWeight M deleted bounds hd positive
    parameters.Lambda parameters.Gamma tau (fullErrorRetainedIndex retained) initial.1 * value) equal

end
end Boltzmann.HardSphere.Section5ActualAE.Topological

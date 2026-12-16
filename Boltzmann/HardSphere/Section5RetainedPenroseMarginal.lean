module

public import Boltzmann.HardSphere.Section5CanonicalFiberMarginal
public import Boltzmann.HardSphere.Section5RetainedWeightInputLocality
public import Boltzmann.HardSphere.Section5ActualPenroseInputIntegrability

/-!
# The complete retained Penrose operator outside complementary integration

Use its genuine local complete weight and its own native geometric flow.
The original raw operator is retained on the left. Actual null images and
joint L1 justify the AE fiber and Fubini steps; no output-integrability or
commutation boundary is assumed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open Definition317ActualGeometricDynamics
open scoped NNReal
noncomputable section
local instance penroseMarginalComplementFintype {N : ℕ} (lambda : Definition51ParticleSubset N) :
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

/-- The complete actual retained multiplier as a function of its own
particle coordinates, independent of complementary input. -/
def retainedNativePenroseWeight (initial : Configuration d (M).molecule.data.incidence.lineCount) : ℝ :=
  retainedLocalSignedWeight hd positive tau split small ((chart).symm (initial, 0))

/-- Every complementary value gives this same complete multiplier. -/
theorem retainedLocalSignedWeight_product
    (initial : Configuration d (M).molecule.data.incidence.lineCount) (frozen : Complement) :
    retainedLocalSignedWeight hd positive tau split small ((chart).symm (initial, frozen)) =
      retainedNativePenroseWeight hd positive tau split small initial := by
  apply retainedLocalSignedWeight_input_congr hd positive tau split small
  intro label member
  obtain ⟨line, equal⟩ := ((M).molecule.labels.mem_labelSet _).mp member
  have labelEq : (⟨(M).molecule.labels line, bounds line⟩ : Definition46ParticleLabel N) = label := Subtype.ext equal
  have read (rest : Complement) : canonicalPhysicalInput M bounds ((chart).symm (initial, rest)) = initial :=
    (canonicalProductCoordinates_fst M bounds ((chart).symm (initial, rest))).symm.trans
      (congrArg Prod.fst ((chart).apply_symm_apply (initial, rest)))
  rw [← labelEq,
    ← canonicalPhysicalInput_line M bounds ((chart).symm (initial, frozen)) line,
    ← canonicalPhysicalInput_line M bounds ((chart).symm (initial, 0)) line,
    read frozen, read 0]

/-- The original retained Penrose operator passes outside complementary
integration, retaining its own full signed multiplier and native raw fibers. -/
theorem ae_retainedActualPenroseOperator_complementIntegral
    (density : Definition51FullConfiguration d N → ℝ) (inputL1 : Integrable density volume) :
    ∀ᵐ output : Configuration d (M).molecule.data.incidence.lineCount ∂volume,
      (∫ frozen : Complement,
        retainedActualPenroseOperator hd positive tau split small density ((chart).symm (output, frozen))) =
      phaseFiberSumReal
        (fun initial => geometricTrajectory (retainedCanonicalDeletion split) Identity.equivFin
          hd positive tau initial tau.1)
        (fun initial => retainedNativePenroseWeight hd positive tau split small initial *
          ∫ frozen : Complement, density ((chart).symm (initial, frozen))) output := by
  haveI : SigmaFinite (volume : Measure Complement) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (Configuration d (M).molecule.data.incidence.lineCount)) := Measure.pi.sigmaFinite _
  let flow := canonicalGeometricUpdate M (retainedCanonicalDeletion split) bounds hd positive tau tau.1
  let localDensity := fun initial => retainedLocalSignedWeight hd positive tau split small initial * density initial
  have weights := ae_retainedCanonicalSignedWeight_eq_local hd positive tau split small
  have same : (fun initial => retainedCanonicalSignedWeight hd positive tau split initial * density initial) =ᵐ[volume]
      localDensity := by
    filter_upwards [weights] with initial equal
    exact congrArg (fun weight => weight * density initial) equal
  have localL1 := (integrable_retainedCanonicalSignedWeight_mul split hd positive tau density inputL1).congr same
  have badNull : volume {initial | retainedCanonicalSignedWeight hd positive tau split initial * density initial ≠
      localDensity initial} = 0 := ae_iff.mp same
  have imageNull := canonicalGeometricUpdate_null_image M (retainedCanonicalDeletion split) bounds hd positive tau tau.1 _ badNull
  have operators : retainedActualPenroseOperator hd positive tau split small density =ᵐ[volume]
      phaseFiberSumReal flow localDensity := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp imageNull] with output outside
    unfold retainedActualPenroseOperator
    apply tsum_congr
    intro initial
    change retainedActualPenroseWeight hd positive tau split small initial.1 * density initial.1 = localDensity initial.1
    rw [retainedActualPenroseWeight_eq_canonical hd positive tau split small initial.1]
    by_contra different
    exact outside ⟨initial.1, different, initial.2⟩
  have joint := ((canonicalProductCoordinates_measurePreserving M bounds d).symm chart).quasiMeasurePreserving.ae operators
  have sliced := Measure.ae_ae_of_ae_prod joint
  filter_upwards [sliced, ae_canonicalOperator_complementIntegral M (retainedCanonicalDeletion split)
    bounds hd positive tau tau.1 localDensity localL1] with output sameSlice integrate
  refine (integral_congr_ae sameSlice).trans (integrate.trans ?_)
  apply tsum_congr
  intro initial
  change (∫ frozen : Complement, retainedLocalSignedWeight hd positive tau split small
      ((chart).symm (initial.1, frozen)) * density ((chart).symm (initial.1, frozen))) = _
  simp_rw [retainedLocalSignedWeight_product hd positive tau split small]
  exact integral_const_mul _ _

end
end Boltzmann.HardSphere.Section5ActualAE.Topological

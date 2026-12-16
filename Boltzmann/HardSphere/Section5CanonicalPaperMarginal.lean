module

public import Boltzmann.HardSphere.Section5CanonicalFiberMarginal
public import Boltzmann.HardSphere.Section5PaperWeightInputLocality
public import Boltzmann.HardSphere.Section5ActualPaperWeightIntegrability

/-!
# Complete chronological paper operator outside complementary integration

The unsigned paper factor has the same original BODY and ordered-contact
local representative. Joint L1 and the genuine geometric null-image law
preserve the original raw operator while taking its complementary marginal.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open Definition317ActualGeometricDynamics
open scoped NNReal
noncomputable section
local instance paperMarginalComplementFintype {N : ℕ} (lambda : Definition51ParticleSubset N) :
    Fintype (Definition51ComplementLabel lambda) := Subtype.fintype _

variable {d N ell : ℕ} (M : Definition57OneLayerMolecule ell)
  (deleted : AllODeletedCMolecule M.molecule.data)
  (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)
  (tau : PositiveLayerWidth) (index : Definition57ExactPaperOAtomIndexing M)

local notation "boundary" => definition57ExactCanonicalCarrierBoundary_of_labels
  M deleted bounds (LineLabeling.injective (LabeledMolecule.labels (Definition57OneLayerMolecule.molecule M)))
local notation "chart" => canonicalProductCoordinates M bounds d
local notation "Complement" => Definition51ComplementConfiguration d
  (definition510Equation517LabeledMoleculeParticleSubset N (Definition57OneLayerMolecule.molecule M))

private def localPaper (initial : Definition51FullConfiguration d N) : ℝ :=
  clusterSupportIndicator M boundary hd positive Lambda Gamma tau.1 initial *
    definition57PropositionIndicator (paperOrderedContactEvent M boundary hd positive Lambda Gamma tau.1 index initial)

/-- The complete original chronological paper weight on native retained
coordinates, with every original O clock and order retained. -/
def canonicalNativePaperWeight (initial : Configuration d M.molecule.data.incidence.lineCount) : ℝ :=
  localPaper M deleted bounds hd positive Lambda Gamma tau index ((chart).symm (initial, 0))

private theorem localPaper_product
    (initial : Configuration d M.molecule.data.incidence.lineCount) (frozen : Complement) :
    localPaper M deleted bounds hd positive Lambda Gamma tau index ((chart).symm (initial, frozen)) =
      canonicalNativePaperWeight M deleted bounds hd positive Lambda Gamma tau index initial := by
  apply body_orderedContact_input_congr M boundary hd positive Lambda Gamma tau.1
  intro label member
  obtain ⟨line, equal⟩ := (M.molecule.labels.mem_labelSet _).mp member
  have labelEq : (⟨M.molecule.labels line, bounds line⟩ : Definition46ParticleLabel N) = label := Subtype.ext equal
  have read (rest : Complement) : canonicalPhysicalInput M bounds ((chart).symm (initial, rest)) = initial :=
    (canonicalProductCoordinates_fst M bounds ((chart).symm (initial, rest))).symm.trans
      (congrArg Prod.fst ((chart).apply_symm_apply (initial, rest)))
  rw [← labelEq,
    ← canonicalPhysicalInput_line M bounds ((chart).symm (initial, frozen)) line,
    ← canonicalPhysicalInput_line M bounds ((chart).symm (initial, 0)) line,
    read frozen, read 0]

/-- The same original full chronological raw operator commutes with the
complementary integral from original input L1 and the actual capacity bound. -/
theorem ae_canonicalPaperOperator_complementIntegral
    (capPositive : 1 ≤ Lambda)
    (density : Definition51FullConfiguration d N → ℝ) (inputL1 : Integrable density volume) :
    ∀ᵐ output : Configuration d M.molecule.data.incidence.lineCount ∂volume,
      (∫ frozen : Complement,
        phaseFiberSumReal (canonicalGeometricUpdate M deleted bounds hd positive tau tau.1)
          (fun initial => paperWeight M boundary hd positive Lambda Gamma tau.1 initial index * density initial)
          ((chart).symm (output, frozen))) =
      phaseFiberSumReal (fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial tau.1)
        (fun initial => canonicalNativePaperWeight M deleted bounds hd positive Lambda Gamma tau index initial *
          ∫ frozen : Complement, density ((chart).symm (initial, frozen))) output := by
  haveI : SigmaFinite (volume : Measure Complement) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (Configuration d M.molecule.data.incidence.lineCount)) := Measure.pi.sigmaFinite _
  let flow := canonicalGeometricUpdate M deleted bounds hd positive tau tau.1
  let localDensity := fun initial => localPaper M deleted bounds hd positive Lambda Gamma tau index initial * density initial
  have weights := ae_paperWeight_eq_body_mul_orderedContact M boundary hd positive Lambda Gamma tau.1 index
  have same : (fun initial => paperWeight M boundary hd positive Lambda Gamma tau.1 initial index * density initial) =ᵐ[volume]
      localDensity := by
    filter_upwards [weights] with initial equal
    exact congrArg (fun weight => weight * density initial) equal
  have localL1 := (integrable_actualPaperWeight_mul M boundary hd positive Lambda Gamma capPositive tau
    index density inputL1).congr same
  have badNull : volume {initial | paperWeight M boundary hd positive Lambda Gamma tau.1 initial index * density initial ≠
      localDensity initial} = 0 := ae_iff.mp same
  have imageNull := canonicalGeometricUpdate_null_image M deleted bounds hd positive tau tau.1 _ badNull
  have operators : phaseFiberSumReal flow
      (fun initial => paperWeight M boundary hd positive Lambda Gamma tau.1 initial index * density initial) =ᵐ[volume]
      phaseFiberSumReal flow localDensity := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp imageNull] with output outside
    apply tsum_congr
    intro initial
    by_contra different
    exact outside ⟨initial.1, different, initial.2⟩
  have joint := ((canonicalProductCoordinates_measurePreserving M bounds d).symm chart).quasiMeasurePreserving.ae operators
  filter_upwards [Measure.ae_ae_of_ae_prod joint,
    ae_canonicalOperator_complementIntegral M deleted bounds hd positive tau tau.1 localDensity localL1]
    with output sameSlice integrate
  refine (integral_congr_ae sameSlice).trans (integrate.trans ?_)
  apply tsum_congr
  intro initial
  change (∫ frozen : Complement, localPaper M deleted bounds hd positive Lambda Gamma tau index
      ((chart).symm (initial.1, frozen)) * density ((chart).symm (initial.1, frozen))) = _
  simp_rw [localPaper_product M deleted bounds hd positive Lambda Gamma tau index]
  exact integral_const_mul _ _

end
end Boltzmann.HardSphere.Section5ActualAE.Topological

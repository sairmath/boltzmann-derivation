module

public import Boltzmann.HardSphere.Section5ActualRootMarginalCoordinates
public import Boltzmann.HardSphere.Section5FullRegularComplementIntegral
public import Boltzmann.HardSphere.Section5FullErrorComplementIntegral
public import Boltzmann.HardSphere.Section5RetainedOutputIntegrability
public import Boltzmann.HardSphere.Section5FullErrorOutputIntegrability

/-!
# Original full retained terms through the actual root marginal

The original full-output L1 laws supply Fubini. The exact physical root
marginal identity and actual complementary-T elimination then yield the
complete native regular/error operators integrated over nonroot variables,
at the original paper root point, with no analytic or coordinate oracle.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Definition317ActualGeometricDynamics
open scoped NNReal BigOperators
noncomputable section
local instance fullRootComplementFintype {N : ℕ} (lambda : Definition51ParticleSubset N) :
    Fintype (Definition51ComplementLabel lambda) := Subtype.fintype _

private theorem paper_root_preserving {d s : ℕ} (M : LabeledMolecule)
    (roots : M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s) :
    MeasurePreserving (fun head : Configuration d s => remark513PaperConfigurationToMoleculeRoot M s roots
      ((paperConfigurationMeasurableEquiv d s).symm head)) volume volume := by
  let index := (remark513RootLineEquivPaperParticleLabel M s roots).trans (paperParticleLabelEquivFin s)
  let chart := MeasurableEquiv.piCongrLeft (fun _ : RootLine M.data.layers => PhasePoint d) index.symm
  have read : (fun head : Configuration d s => chart head) =
      (fun head => remark513PaperConfigurationToMoleculeRoot M s roots ((paperConfigurationMeasurableEquiv d s).symm head)) := by
    funext head line
    have lineRead := MeasurableEquiv.piCongrLeft_apply_apply index.symm
      (β := fun _ : RootLine M.data.layers => PhasePoint d) head (index line)
    rw [Equiv.symm_apply_apply] at lineRead
    rw [lineRead, remark513PaperConfigurationToMoleculeRoot_apply, paperConfigurationMeasurableEquiv_symm_apply]
    rfl
  rw [← read]
  exact volume_measurePreserving_piCongrLeft (fun _ : RootLine M.data.layers => PhasePoint d) index.symm

/-- Native AE equality passes through the original nonroot marginal at
the literal paper root point. -/
theorem ae_actualPaperNonrootIntegral_congr {d s : ℕ} (M : LabeledMolecule)
    (roots : M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s)
    (F G : Configuration d M.data.incidence.lineCount → ℝ) (same : F =ᵐ[volume] G) :
    ∀ᵐ head : Configuration d s ∂volume,
      (∫ nonroot : MoleculeNonrootConfiguration d M.data, F (assembleMoleculeConfiguration Identity.equivFin
        (remark513PaperConfigurationToMoleculeRoot M s roots ((paperConfigurationMeasurableEquiv d s).symm head), nonroot))) =
      ∫ nonroot : MoleculeNonrootConfiguration d M.data, G (assembleMoleculeConfiguration Identity.equivFin
        (remark513PaperConfigurationToMoleculeRoot M s roots ((paperConfigurationMeasurableEquiv d s).symm head), nonroot)) := by
  haveI : SigmaFinite (volume : Measure (MoleculeRootConfiguration d M.data)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d M.data)) := Measure.pi.sigmaFinite _
  let chart := moleculeConfigurationSplitMeasurableEquiv d M.data Identity.equivFin
  have joint := ((measurePreserving_moleculeConfigurationSplitMeasurableEquiv d M.data Identity.equivFin).symm chart).quasiMeasurePreserving.ae same
  filter_upwards [(paper_root_preserving M roots).quasiMeasurePreserving.ae (Measure.ae_ae_of_ae_prod joint)] with head equal
  apply integral_congr_ae
  filter_upwards [equal] with nonroot law
  simpa only [chart, moleculeConfigurationSplitMeasurableEquiv_symm_apply] using law

private theorem regular_roots {N ell s : ℕ} {parameters : Definition57Parameters} {fits : s ≤ N}
    (two : 2 ≤ parameters.Lambda)
    (retained : FullRegularRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters)) :
    (retainedCanonicalOneLayer (actualRealizedPairSplit two (fullRegularRetainedPair (s_le_N := fits) two retained))).molecule.labels.rootLabelSet
      (retainedCanonicalOneLayer (actualRealizedPairSplit two (fullRegularRetainedPair (s_le_N := fits) two retained))).molecule.data.layers = Finset.Icc 1 s :=
  (actualRealizedPairRetainedPhysicalIso two (fullRegularRetainedPair (s_le_N := fits) two retained)).rootLabelSet_eq.symm.trans
    (actualRealizedPairSplit two (fullRegularRetainedPair (s_le_N := fits) two retained)).realization.retainedWithExternalRoots_rootLabelsAreInitialSegment

/-- The original complete regular full-tail term is exactly the complete
native retained operator's nonroot integral of the original density marginal. -/
theorem ae_fullRegularRetainedTerm_rootMarginal
    {d ell s n : ℕ} {parameters : Definition57Parameters} {fits : s ≤ s + n}
    (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (retained : FullRegularRetainedClass (N := s + n) (ell := ell) (s := s) (parameters := parameters))
    (density : Definition51FullConfiguration d (s + n) → ℝ) (inputL1 : Integrable density volume) :
    let pair := fullRegularRetainedPair (s_le_N := fits) two retained
    let split := actualRealizedPairSplit two pair
    let M := retainedCanonicalOneLayer split
    let chart := canonicalProductCoordinates M (retainedCanonical_labelBounds split) d
    let rootLabels := regular_roots (fits := fits) two retained
    ∀ᵐ head : Configuration d s ∂volume,
      (∫ tail : Configuration d n, fullRegularRetainedComplementTerm (s_le_N := fits) two hd positive tau retained density
        (actualTailAppend head tail)) =
      ∫ nonroot : MoleculeNonrootConfiguration d M.molecule.data,
        phaseFiberSumReal (fun initial => geometricTrajectory (retainedCanonicalDeletion split)
          Identity.equivFin hd positive tau initial tau.1)
          (fun initial => retainedNativePenroseWeight hd positive tau split (fullRegularRetainedPair_regular two retained) initial *
            ∫ complement : Definition51ComplementConfiguration d
              (definition510Equation517LabeledMoleculeParticleSubset (s + n) M.molecule), density (chart.symm (initial, complement)))
          (assembleMoleculeConfiguration Identity.equivFin
            (remark513PaperConfigurationToMoleculeRoot M.molecule s rootLabels
              ((paperConfigurationMeasurableEquiv d s).symm head), nonroot)) := by
  let split := actualRealizedPairSplit two (fullRegularRetainedPair (s_le_N := fits) two retained)
  let M := retainedCanonicalOneLayer split
  have fullL1 := integrable_fullRegularRetainedComplementTerm (s_le_N := fits) hd positive tau two retained density inputL1
  have coordinates := ae_actualTailIntegral_eq_nativeNonrootComplement M (retainedCanonical_labelBounds split)
    (regular_roots (fits := fits) two retained) _ fullL1
  have native := ae_actualPaperNonrootIntegral_congr M.molecule (regular_roots (fits := fits) two retained) _ _
    (ae_fullRegularRetainedTerm_complementIntegral (fits := fits) two hd positive tau retained density inputL1)
  filter_upwards [coordinates, native] with head coordinate nativeEq
  exact coordinate.trans nativeEq

/-- The entire broad original full error majorant has the same root
marginal identity, preserving the absolute original density and all clocks. -/
theorem ae_fullErrorRetainedMajorant_rootMarginal
    {d ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : FullErrorRetainedClass (N := s + n) (ell := ell) (s := s) (parameters := parameters))
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (capPositive : 1 ≤ parameters.Lambda) (tau : PositiveLayerWidth)
    (density : Definition51FullConfiguration d (s + n) → ℝ) (inputL1 : Integrable density volume) :
    let M := fullErrorRetainedOneLayer retained
    let chart := canonicalProductCoordinates M (fullErrorRetained_labelBounds retained) d
    let rootLabels := (fullErrorRetainedRepresentative_conditions retained).1.1.1.2.2.1
    ∀ᵐ head : Configuration d s ∂volume,
      (∫ tail : Configuration d n, fullErrorRetainedComplementMajorant retained hd positive tau density (actualTailAppend head tail)) =
      ∫ nonroot : MoleculeNonrootConfiguration d M.molecule.data,
        phaseFiberSumReal (fun initial => geometricTrajectory (fullErrorRetainedDeletion retained)
          Identity.equivFin hd positive tau initial tau.1)
          (fun initial => canonicalNativePaperWeight M (fullErrorRetainedDeletion retained) (fullErrorRetained_labelBounds retained)
            hd positive parameters.Lambda parameters.Gamma tau (fullErrorRetainedIndex retained) initial *
              ∫ complement : Definition51ComplementConfiguration d
                (definition510Equation517LabeledMoleculeParticleSubset (s + n) M.molecule), |density (chart.symm (initial, complement))|)
          (assembleMoleculeConfiguration Identity.equivFin
            (remark513PaperConfigurationToMoleculeRoot M.molecule s rootLabels
              ((paperConfigurationMeasurableEquiv d s).symm head), nonroot)) := by
  let M := fullErrorRetainedOneLayer retained
  have roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s :=
    (fullErrorRetainedRepresentative_conditions retained).1.1.1.2.2.1
  have fullL1 := integrable_fullErrorRetainedComplementMajorant retained hd positive capPositive tau density inputL1
  have coordinates := ae_actualTailIntegral_eq_nativeNonrootComplement M (fullErrorRetained_labelBounds retained) roots _ fullL1
  have native := ae_actualPaperNonrootIntegral_congr M.molecule roots _ _
    (ae_fullErrorRetainedMajorant_complementIntegral retained hd positive tau capPositive density inputL1)
  filter_upwards [coordinates, native] with head coordinate nativeEq
  exact coordinate.trans nativeEq

end
end Boltzmann.HardSphere.Section5ActualAE.Topological

module

public import Boltzmann.HardSphere.Section5FullErrorMarkedHistory

/-!
# Exceptional marked history at the original molecule root

The actual native history result is disintegrated over the original root
and nonroot volume. The complete signed paper kernel integrates its lower
history legally, then its nonnegative input is bounded by the SAME geometric
operator in the joint positive integral. The upper integral may be infinite.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Definition317ActualGeometricDynamics Section5GeometricCSourceWeight
open Definition322323GeometricDynamicsIntegral
open scoped NNReal BigOperators ENNReal
noncomputable section

/-- The actual full error terminal has a legal joint nonroot/history
integral at almost every original root, bounded by its original geometric
positive integral. Joint output L1 is derived from factor/prior L1; no
regular casting, terminal root descent or finite upper integral is assumed. -/
theorem ae_fullErrorMarkedHistory_integral_majorant
    {R : Type*} [MeasureSpace R] [SigmaFinite (volume : Measure R)]
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : FullErrorRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters))
    (H : Finset ℕ) (included : H ⊆ (fullErrorRetainedOneLayer retained).molecule.labels.labelSet)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (capPositive : 1 ≤ parameters.Lambda)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (factor : PhasePoint d → ℝ) (factorL1 : Integrable factor) (factorNonnegative : ∀ point, 0 ≤ factor point)
    (prior : LabelConfiguration d H × R → ℝ) (priorL1 : Integrable prior)
    (priorNonnegative : ∀ input, 0 ≤ prior input) :
    let M := (fullErrorRetainedOneLayer retained).molecule
    let flow := fun initial => geometricTrajectory (fullErrorRetainedDeletion retained)
      Identity.equivFin hd positive tau initial tau.1
    let weight := canonicalNativePaperWeight (fullErrorRetainedOneLayer retained)
      (fullErrorRetainedDeletion retained) (fullErrorRetained_labelBounds retained)
      hd positive parameters.Lambda parameters.Gamma tau (fullErrorRetainedIndex retained)
    ∀ᵐ root : MoleculeRootConfiguration d M.data ∂volume,
      let joint := fun paired : MoleculeNonrootConfiguration d M.data × R =>
        associatedIntegralEpsilonFactor d M.data epsilon * phaseFiberSumReal flow
          (fun initial => weight initial * sourceInput M H included factor
            (fun previous => prior (previous, paired.2)) initial)
          (assembleMoleculeConfiguration Identity.equivFin (root, paired.1))
      Integrable joint ∧
      associatedIntegralEpsilonFactor d M.data epsilon *
        (∫ nonroot : MoleculeNonrootConfiguration d M.data, phaseFiberSumReal flow
          (fun initial => weight initial * sourceInput M H included factor
            (fun previous => ∫ history : R, prior (previous, history)) initial)
          (assembleMoleculeConfiguration Identity.equivFin (root, nonroot))) =
          (∫ paired, joint paired) ∧
      ENNReal.ofReal (∫ paired, joint paired) ≤
        ∫⁻ paired : MoleculeNonrootConfiguration d M.data × R,
          ENNReal.ofReal (associatedIntegralEpsilonFactor d M.data epsilon *
            geometricUnsignedOperator (fullErrorRetainedDeletion retained) Identity.equivFin hd positive tau
              (sourceInput M H included factor (fun previous => prior (previous, paired.2)))
              (assembleMoleculeConfiguration Identity.equivFin (root, paired.1))) := by
  dsimp only
  let M := (fullErrorRetainedOneLayer retained).molecule
  let flow := fun initial => geometricTrajectory (fullErrorRetainedDeletion retained)
    Identity.equivFin hd positive tau initial tau.1
  let weight := canonicalNativePaperWeight (fullErrorRetainedOneLayer retained)
    (fullErrorRetainedDeletion retained) (fullErrorRetained_labelBounds retained)
    hd positive parameters.Lambda parameters.Gamma tau (fullErrorRetainedIndex retained)
  let kernel := fun output : Configuration d M.data.incidence.lineCount × R =>
    phaseFiberSumReal flow (fun initial => weight initial *
      sourceInput M H included factor (fun previous => prior (previous, output.2)) initial) output.1
  have native := fullErrorMarkedHistory_L1_and_ae_integral retained H included hd positive tau
    capPositive f0 finite factor factorL1 prior priorL1
  haveI : SigmaFinite (volume : Measure (MoleculeRootConfiguration d M.data)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d M.data)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (Configuration d M.data.incidence.lineCount)) := Measure.pi.sigmaFinite _
  let split := moleculeConfigurationSplitMeasurableEquiv d M.data Identity.equivFin
  have splitMP := measurePreserving_moleculeConfigurationSplitMeasurableEquiv d M.data Identity.equivFin
  let chart : Configuration d M.data.incidence.lineCount × R ≃ᵐ
      MoleculeRootConfiguration d M.data × (MoleculeNonrootConfiguration d M.data × R) :=
    (split.prodCongr (MeasurableEquiv.refl R)).trans MeasurableEquiv.prodAssoc
  have chartMP : MeasurePreserving chart
      ((volume : Measure (Configuration d M.data.incidence.lineCount)).prod (volume : Measure R))
      ((volume : Measure (MoleculeRootConfiguration d M.data)).prod
        ((volume : Measure (MoleculeNonrootConfiguration d M.data)).prod (volume : Measure R))) :=
    volume_preserving_prodAssoc.comp (splitMP.prod (MeasurePreserving.id (volume : Measure R)))
  have jointL1 := ((chartMP.symm chart).integrable_comp_of_integrable native.1).const_mul
    (associatedIntegralEpsilonFactor d M.data epsilon)
  have sections := Measure.ae_ae_of_ae_prod ((splitMP.symm split).quasiMeasurePreserving.ae native.2)
  have geometry := ae_canonicalNativePaperOperator_geometric_bounds
    (fullErrorRetainedOneLayer retained) (fullErrorRetainedDeletion retained)
    (fullErrorRetained_labelBounds retained)
    (fullErrorRetainedRepresentative_conditions retained).1.1.1.2.2.2.2.1
    hd positive tau (fullErrorRetainedIndex retained)
  have bounds := Measure.ae_ae_of_ae_prod ((splitMP.symm split).quasiMeasurePreserving.ae geometry)
  filter_upwards [jointL1.prod_right_ae, sections, bounds] with root integrableJoint sectionEq bound
  let joint := fun paired : MoleculeNonrootConfiguration d M.data × R =>
    associatedIntegralEpsilonFactor d M.data epsilon * kernel
      (assembleMoleculeConfiguration Identity.equivFin (root, paired.1), paired.2)
  have jointIntegrable : Integrable joint := integrableJoint
  refine ⟨jointIntegrable, ?_, ?_⟩
  · rw [← integral_const_mul]
    calc
      _ = ∫ nonroot, ∫ history : R, joint (nonroot, history) := by
        apply integral_congr_ae
        filter_upwards [sectionEq] with nonroot equal
        change associatedIntegralEpsilonFactor d M.data epsilon * _ = _
        exact (congrArg (fun value => associatedIntegralEpsilonFactor d M.data epsilon * value)
          equal.2).trans (integral_const_mul _ _).symm
      _ = _ := integral_integral jointIntegrable
  · have compared : ∀ᵐ paired : MoleculeNonrootConfiguration d M.data × R ∂volume,
        0 ≤ joint paired ∧ joint paired ≤
          associatedIntegralEpsilonFactor d M.data epsilon *
            geometricUnsignedOperator (fullErrorRetainedDeletion retained) Identity.equivFin hd positive tau
              (sourceInput M H included factor (fun previous => prior (previous, paired.2)))
              (assembleMoleculeConfiguration Identity.equivFin (root, paired.1)) := by
      have lifted := (Measure.quasiMeasurePreserving_fst
        (μ := (volume : Measure (MoleculeNonrootConfiguration d M.data)))
        (ν := (volume : Measure R))).ae bound
      filter_upwards [lifted] with paired bounded
      have inputNonnegative (initial : Configuration d M.data.incidence.lineCount) :
          0 ≤ sourceInput M H included factor (fun previous => prior (previous, paired.2)) initial := by
        apply mul_nonneg _ (priorNonnegative _)
        apply Finset.prod_nonneg
        intro line _
        split_ifs
        · exact zero_le_one
        · exact factorNonnegative _
      have law := bounded _ inputNonnegative
      have prefactor := (associatedIntegralEpsilonFactor_pos (data := M.data) (d := d) positive).le
      exact ⟨mul_nonneg prefactor law.1, mul_le_mul_of_nonneg_left law.2 prefactor⟩
    rw [ofReal_integral_eq_lintegral_ofReal jointIntegrable (compared.mono (fun _ law => law.1))]
    exact lintegral_mono_ae (compared.mono (fun _ law => ENNReal.ofReal_le_ofReal law.2))

end
end Boltzmann.HardSphere.Section5ActualAE.Topological

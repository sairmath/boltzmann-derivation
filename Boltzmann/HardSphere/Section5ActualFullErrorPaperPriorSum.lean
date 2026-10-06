module

public import Boltzmann.HardSphere.Section5FullErrorSourceJointGeometric
public import Boltzmann.HardSphere.Section5ActualBodyOperatorComposition
public import Boltzmann.HardSphere.Section5ActualRegularFiberCollapse

/-!
# Finite lower PAPER priors at the actual exceptional endpoint

The molecule is the original FullErrorRetainedClass, with its own bounds,
indexing and deletion. The actual previous-label reader transports an AE
lower estimate through the existing forward-null-image theorem. Finite
fibers and genuine input L1 then give the original root integral inequality,
before any replacement by a geometric operator.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualFullErrorPaperPriorSum
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Section5FullErrorSourceJointGeometric Section5GeometricCSourceWeight
open Definition317ActualGeometricDynamics
open scoped NNReal BigOperators
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {N s d : ℕ}
  (retained : FullErrorRetainedClass (N := N) (ell := ell.1) (s := s)
    (parameters := parameters.definition57ParametersAt ell))
  (H : Finset ℕ)
  (included : H ⊆ (fullErrorRetainedOneLayer retained).molecule.labels.labelSet)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

private abbrev M := (fullErrorRetainedOneLayer retained).molecule
private abbrev flow := fun initial => geometricTrajectory (fullErrorRetainedDeletion retained)
  Identity.equivFin hd positive tau initial tau.1
private abbrev weight := canonicalNativePaperWeight (fullErrorRetainedOneLayer retained)
  (fullErrorRetainedDeletion retained) (fullErrorRetained_labelBounds retained)
  hd positive (parameters.definition57ParametersAt ell).Lambda
  (parameters.definition57ParametersAt ell).Gamma tau (fullErrorRetainedIndex retained)

private def native (factor : PhasePoint d → ℝ) (prior : LabelConfiguration d H → ℝ) :=
  phaseFiberSumReal (flow retained hd positive tau)
    (fun initial => weight retained hd positive tau initial * sourceInput (M retained) H included factor prior initial)

/-- The original epsilon-weighted PAPER endpoint integral. The root,
nonroot, previous-H and complete native weight are those of the error class. -/
def fullErrorPaperPriorIntegral (factor : PhasePoint d → ℝ) (prior : LabelConfiguration d H → ℝ)
    (root : MoleculeRootConfiguration d (M retained).data) : ℝ :=
  associatedIntegralEpsilonFactor d (M retained).data epsilon *
    ∫ nonroot : MoleculeNonrootConfiguration d (M retained).data,
      native retained H included hd positive tau factor prior
        (assembleMoleculeConfiguration Identity.equivFin (root, nonroot))

private theorem weight_nonnegative
    (initial : Configuration d (M retained).data.incidence.lineCount) :
    0 ≤ weight retained hd positive tau initial := by
  change 0 ≤ _ * _
  apply mul_nonneg
  · unfold clusterSupportIndicator
    apply Finset.prod_nonneg
    intro cluster _
    split_ifs <;> norm_num
  · unfold definition57PropositionIndicator
    split_ifs <;> norm_num

private theorem native_L1
    (capPositive : 1 ≤ (parameters.definition57ParametersAt ell).Lambda)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (factor : PhasePoint d → ℝ) (factorL1 : Integrable factor)
    (prior : LabelConfiguration d H → ℝ) (priorL1 : Integrable prior) :
    Integrable (native retained H included hd positive tau factor prior) := by
  haveI : IsProbabilityMeasure (volume : Measure PUnit.{1}) := by
    change IsProbabilityMeasure (Measure.dirac (PUnit.unit : PUnit.{1}))
    infer_instance
  haveI : SigmaFinite (volume : Measure PUnit.{1}) := by
    change SigmaFinite (Measure.dirac (PUnit.unit : PUnit.{1}))
    exact Measure.dirac.instSigmaFinite
  haveI : SigmaFinite (volume : Measure (Configuration d (M retained).data.incidence.lineCount)) :=
    Measure.pi.sigmaFinite _
  have joint := (fullErrorMarkedHistory_L1_and_ae_integral (R := PUnit.{1})
    retained H included hd positive tau capPositive f0 finite factor factorL1
    (fun paired => prior paired.1) (priorL1.comp_fst (volume : Measure PUnit.{1}))).1
  exact joint.of_comp_fst (show (volume : Measure PUnit.{1}) ≠ 0 from Measure.dirac_ne_zero)

private theorem ae_native_prior_congr
    (factor : PhasePoint d → ℝ) (first second : LabelConfiguration d H → ℝ)
    (same : first =ᵐ[volume] second) :
    native retained H included hd positive tau factor first =ᵐ[volume]
      native retained H included hd positive tau factor second := by
  have pulled := (fullErrorSourcePreviousRead_quasiMeasurePreserving (d := d) retained H included).ae same
  let firstInput : (Configuration d (M retained).data.incidence.lineCount → ℝ) →
      Configuration d (M retained).data.incidence.lineCount → ℝ :=
    fun _ => sourceInput (M retained) H included factor first
  let secondInput : (Configuration d (M retained).data.incidence.lineCount → ℝ) →
      Configuration d (M retained).data.incidence.lineCount → ℝ :=
    fun _ => sourceInput (M retained) H included factor second
  have inputSame : ∀ᵐ initial : Configuration d (M retained).data.incidence.lineCount ∂volume,
      ∀ density : Configuration d (M retained).data.incidence.lineCount → ℝ,
        firstInput density initial = secondInput density initial := by
    filter_upwards [pulled] with initial equal
    intro density
    change _ * first _ = _ * second _
    exact congrArg (fun value =>
      (∏ line : (M retained).data.incidence.Line,
        if (M retained).labels line ∈ H then 1 else factor (initial line.val)) * value) equal
  have transported := ae_phaseFiberSumReal_comp_congr_of_null_images
    (flow retained hd positive tau)
    (fun bad null => volume_image_alexanderModifiedFlow_of_null hd positive
      (allOGeometricGoverning (fullErrorRetainedDeletion retained) Identity.equivFin tau) tau.1 null)
    firstInput secondInput inputSame
  filter_upwards [transported] with output equal
  exact equal (weight retained hd positive tau) (fun _ => 0)

variable (factor : PhasePoint d → ℝ) (factorNonnegative : ∀ point, 0 ≤ factor point)

include factorNonnegative in
private theorem native_nonnegative
    (prior : LabelConfiguration d H → ℝ) (priorNonnegative : ∀ previous, 0 ≤ prior previous)
    (output : Configuration d (M retained).data.incidence.lineCount) :
    0 ≤ native retained H included hd positive tau factor prior output := by
  apply tsum_nonneg
  intro initial
  apply mul_nonneg (weight_nonnegative retained hd positive tau initial.1)
  apply mul_nonneg _ (priorNonnegative _)
  apply Finset.prod_nonneg
  intro line _
  split_ifs
  · exact zero_le_one
  · exact factorNonnegative _

include factorNonnegative in
private theorem native_mono
    (first second : LabelConfiguration d H → ℝ) (bounded : ∀ previous, first previous ≤ second previous)
    (output : Configuration d (M retained).data.incidence.lineCount) :
    native retained H included hd positive tau factor first output ≤
      native retained H included hd positive tau factor second output := by
  letI : Fintype {initial // flow retained hd positive tau initial = output} :=
    (finite_fiber_alexanderModifiedFlow hd positive
      (allOGeometricGoverning (fullErrorRetainedDeletion retained) Identity.equivFin tau) tau.1 output).fintype
  change (∑' initial : {initial // flow retained hd positive tau initial = output}, _) ≤
    ∑' initial : {initial // flow retained hd positive tau initial = output}, _
  simp only [tsum_fintype]
  apply Finset.sum_le_sum
  intro initial _
  apply mul_le_mul_of_nonneg_left _ (weight_nonnegative retained hd positive tau initial.1)
  apply mul_le_mul_of_nonneg_left (bounded _)
  apply Finset.prod_nonneg
  intro line _
  split_ifs
  · exact zero_le_one
  · exact factorNonnegative _

private theorem native_sum {I : Type*} [Fintype I]
    (family : I → LabelConfiguration d H → ℝ)
    (output : Configuration d (M retained).data.incidence.lineCount) :
    native retained H included hd positive tau factor (fun previous => ∑ i, family i previous) output =
      ∑ i, native retained H included hd positive tau factor (family i) output := by
  have law := phaseFiberSumReal_finite_weighted_sum (flow retained hd positive tau)
    (finite_fiber_alexanderModifiedFlow hd positive
      (allOGeometricGoverning (fullErrorRetainedDeletion retained) Identity.equivFin tau) tau.1)
    (weight retained hd positive tau)
    (fun i => sourceInput (M retained) H included factor (family i)) output
  simpa only [tsum_fintype, sourceInput, ← Finset.mul_sum, native] using law.symm

include factorNonnegative in
/-- At the original exceptional roots, an AE bound by a finite family of
genuine L1 lower priors passes through the SAME PAPER endpoint. No regular
qualification or geometric measurability/integrability is assumed. -/
theorem ae_fullErrorPaperPriorIntegral_le_finiteSum {I : Type*} [Fintype I]
    (capPositive : 1 ≤ (parameters.definition57ParametersAt ell).Lambda)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (factorL1 : Integrable factor)
    (prior : LabelConfiguration d H → ℝ) (priorNonnegative : ∀ previous, 0 ≤ prior previous)
    (family : I → LabelConfiguration d H → ℝ)
    (eachL1 : ∀ i, Integrable (family i))
    (eachNonnegative : ∀ i previous, 0 ≤ family i previous)
    (bounded : ∀ᵐ previous : LabelConfiguration d H ∂volume, prior previous ≤ ∑ i, family i previous) :
    ∀ᵐ root : MoleculeRootConfiguration d (M retained).data ∂volume,
      fullErrorPaperPriorIntegral retained H included hd positive tau factor prior root ≤
        ∑ i, fullErrorPaperPriorIntegral retained H included hd positive tau factor (family i) root := by
  haveI : SigmaFinite (volume : Measure (MoleculeRootConfiguration d (M retained).data)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d (M retained).data)) := Measure.pi.sigmaFinite _
  let total := fun previous => ∑ i, family i previous
  let clipped := fun previous => min (prior previous) (total previous)
  have same : prior =ᵐ[volume] clipped := bounded.mono (fun _ bound => (min_eq_left bound).symm)
  have congruent := ae_native_prior_congr retained H included hd positive tau factor prior clipped same
  let split := moleculeConfigurationSplitMeasurableEquiv d (M retained).data Identity.equivFin
  have inverse : MeasurePreserving split.symm
      ((volume : Measure (MoleculeRootConfiguration d (M retained).data)).prod
        (volume : Measure (MoleculeNonrootConfiguration d (M retained).data)))
      (volume : Measure (Configuration d (M retained).data.incidence.lineCount)) :=
    (measurePreserving_moleculeConfigurationSplitMeasurableEquiv d (M retained).data Identity.equivFin).symm
  have sections := ae_all_iff.mpr (fun i =>
    (inverse.integrable_comp_of_integrable
      (native_L1 retained H included hd positive tau capPositive f0 finite factor factorL1 (family i) (eachL1 i))).prod_right_ae)
  have equal := Measure.ae_ae_of_ae_prod (inverse.quasiMeasurePreserving.ae congruent)
  filter_upwards [equal, sections] with root sameRoot eachSection
  simp only [Function.comp_apply, split, moleculeConfigurationSplitMeasurableEquiv_symm_apply]
    at sameRoot eachSection
  let output := fun nonroot : MoleculeNonrootConfiguration d (M retained).data =>
    assembleMoleculeConfiguration Identity.equivFin (root, nonroot)
  have sumL1 : Integrable (fun nonroot => ∑ i,
      native retained H included hd positive tau factor (family i) (output nonroot)) :=
    integrable_finsetSum Finset.univ (fun i _ => eachSection i)
  have comparison : (∫ nonroot, native retained H included hd positive tau factor clipped (output nonroot)) ≤
      ∫ nonroot, ∑ i, native retained H included hd positive tau factor (family i) (output nonroot) := by
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall (fun nonroot => native_nonnegative retained H included hd positive tau
        factor factorNonnegative clipped (fun previous => le_min (priorNonnegative previous)
          (Finset.sum_nonneg (fun i _ => eachNonnegative i previous))) (output nonroot))
    · exact sumL1
    · exact Filter.Eventually.of_forall (fun nonroot =>
        (native_mono retained H included hd positive tau factor factorNonnegative clipped total
          (fun previous => min_le_right _ _) (output nonroot)).trans_eq
          (native_sum retained H included hd positive tau factor family (output nonroot)))
  have integrated : (∫ nonroot, native retained H included hd positive tau factor prior (output nonroot)) ≤
      ∑ i, ∫ nonroot, native retained H included hd positive tau factor (family i) (output nonroot) := by
    rw [integral_congr_ae sameRoot]
    exact comparison.trans_eq (integral_finsetSum Finset.univ (fun i _ => eachSection i))
  have scaled := mul_le_mul_of_nonneg_left integrated
    (associatedIntegralEpsilonFactor_pos (data := (M retained).data) (d := d) positive).le
  simpa only [fullErrorPaperPriorIntegral, Finset.mul_sum] using scaled

/-- Equality of the same literal previous-H priors almost everywhere
passes to the original exceptional root integral, without an L1 premise. -/
theorem ae_fullErrorPaperPriorIntegral_congr
    (first second : LabelConfiguration d H → ℝ) (same : first =ᵐ[volume] second) :
    fullErrorPaperPriorIntegral retained H included hd positive tau factor first =ᵐ[volume]
      fullErrorPaperPriorIntegral retained H included hd positive tau factor second := by
  haveI : SigmaFinite (volume : Measure (MoleculeRootConfiguration d (M retained).data)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d (M retained).data)) := Measure.pi.sigmaFinite _
  have nativeEq := ae_native_prior_congr retained H included hd positive tau factor first second same
  let split := moleculeConfigurationSplitMeasurableEquiv d (M retained).data Identity.equivFin
  have inverse : MeasurePreserving split.symm
      ((volume : Measure (MoleculeRootConfiguration d (M retained).data)).prod
        (volume : Measure (MoleculeNonrootConfiguration d (M retained).data)))
      (volume : Measure (Configuration d (M retained).data.incidence.lineCount)) :=
    (measurePreserving_moleculeConfigurationSplitMeasurableEquiv d (M retained).data Identity.equivFin).symm
  have sections := Measure.ae_ae_of_ae_prod (inverse.quasiMeasurePreserving.ae nativeEq)
  filter_upwards [sections] with root equal
  simp only [split, moleculeConfigurationSplitMeasurableEquiv_symm_apply] at equal
  exact congrArg (fun value => associatedIntegralEpsilonFactor d (M retained).data epsilon * value)
    (integral_congr_ae equal)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualFullErrorPaperPriorSum

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualFullErrorPaperPriorSum
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
noncomputable section

/-- Genuine input L1 gives L1 and positivity of the SAME exceptional
PAPER root integral, before comparison with a geometric majorant. -/
theorem fullErrorPaperPriorIntegral_L1_nonnegative
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {N s d : ℕ}
    (retained : FullErrorRetainedClass (N := N) (ell := ell.1) (s := s)
      (parameters := parameters.definition57ParametersAt ell))
    (H : Finset ℕ)
    (included : H ⊆ (fullErrorRetainedOneLayer retained).molecule.labels.labelSet)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (capPositive : 1 ≤ (parameters.definition57ParametersAt ell).Lambda)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (factor : PhasePoint d → ℝ) (factorL1 : Integrable factor)
    (factorNonnegative : ∀ point, 0 ≤ factor point)
    (prior : LabelConfiguration d H → ℝ) (priorL1 : Integrable prior)
    (priorNonnegative : ∀ root, 0 ≤ prior root) :
    Integrable (fullErrorPaperPriorIntegral retained H included hd positive tau factor prior) ∧
      ∀ root, 0 ≤ fullErrorPaperPriorIntegral retained H included hd positive tau factor prior root := by
  let M := (fullErrorRetainedOneLayer retained).molecule
  haveI : SigmaFinite (volume : Measure (MoleculeRootConfiguration d M.data)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d M.data)) := Measure.pi.sigmaFinite _
  let split := moleculeConfigurationSplitMeasurableEquiv d M.data Identity.equivFin
  have inverse : MeasurePreserving split.symm
      ((volume : Measure (MoleculeRootConfiguration d M.data)).prod
        (volume : Measure (MoleculeNonrootConfiguration d M.data)))
      (volume : Measure (Configuration d M.data.incidence.lineCount)) :=
    (measurePreserving_moleculeConfigurationSplitMeasurableEquiv d M.data Identity.equivFin).symm
  have joint := inverse.integrable_comp_of_integrable
    (native_L1 retained H included hd positive tau capPositive f0 finite factor factorL1 prior priorL1)
  constructor
  · change Integrable (fun root : MoleculeRootConfiguration d M.data =>
      associatedIntegralEpsilonFactor d M.data epsilon *
        ∫ nonroot : MoleculeNonrootConfiguration d M.data,
          native retained H included hd positive tau factor prior
            (assembleMoleculeConfiguration Identity.equivFin (root, nonroot)))
    simpa only [Function.comp_apply, split, moleculeConfigurationSplitMeasurableEquiv_symm_apply] using
      joint.integral_prod_left.const_mul (associatedIntegralEpsilonFactor d M.data epsilon)
  · intro root
    apply mul_nonneg (associatedIntegralEpsilonFactor_pos (data := M.data) (d := d) positive).le
    apply integral_nonneg
    intro nonroot
    exact native_nonnegative retained H included hd positive tau factor factorNonnegative prior priorNonnegative _

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualFullErrorPaperPriorSum

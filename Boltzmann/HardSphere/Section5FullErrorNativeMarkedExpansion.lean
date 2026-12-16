module

public import Boltzmann.HardSphere.Section5FullErrorMarkedHistoryIntegral
public import Boltzmann.HardSphere.Section5ActualRegularFiberCollapse

/-!
# Split the actual native error input before geometric majorization

The original previous-layer expansion is transported through the actual
complete paper fibers. Each marked paper kernel has L1 output from the
proved marked history theorem at PUnit; the unchanged residual has L1
output from the same native paper-history theorem. Thus the finite marked
sum is integrated in the actual native operator before each term is
bounded by its own geometric positive integral.

The geometric positive integrals may be infinite. No geometric integral
is split, and no geometric measurability or L1 is assumed. The residual
remains its original complete native paper term, so its outer permutation
average remains independent of the coherent marked row. Residual input L1
is the previous-layer input condition; when the previous correlation and
marked inputs are L1 it also follows from their original AE expansion by
subtraction. No current output L1 or target recurrence is a premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Section4ActualAE
open Definition317ActualGeometricDynamics Definition322323GeometricDynamicsIntegral
open Section5GeometricCSourceWeight
open scoped NNReal BigOperators ENNReal
noncomputable section

variable {d N ell s : ℕ} {parameters : Definition57Parameters}
  (retained : FullErrorRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters))

private abbrev molecule := (fullErrorRetainedOneLayer retained).molecule
private abbrev Marks := {H : Finset ℕ // H ∈ (molecule retained).labels.labelSet.powerset}

private def markedInput (factor : PhasePoint d → ℝ)
    (previous : ∀ H : Finset ℕ, LabelConfiguration d H → ℝ) (H : Marks retained) :=
  sourceInput (molecule retained) H.1 (Finset.mem_powerset.mp H.2)
    (fun point => |factor point|) (fun root => |previous H.1 root|)

private theorem markedInput_abs (factor : PhasePoint d → ℝ)
    (previous : ∀ H : Finset ℕ, LabelConfiguration d H → ℝ) (H : Marks retained)
    (initial : Configuration d (molecule retained).data.incidence.lineCount) :
    |sourceInput (molecule retained) H.1 (Finset.mem_powerset.mp H.2)
      factor (previous H.1) initial| = markedInput retained factor previous H initial := by
  unfold markedInput sourceInput
  rw [abs_mul, Finset.abs_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro line _
  split_ifs <;> simp only [abs_one]

private theorem markedInput_nonnegative (factor : PhasePoint d → ℝ)
    (previous : ∀ H : Finset ℕ, LabelConfiguration d H → ℝ) (H : Marks retained)
    (initial : Configuration d (molecule retained).data.incidence.lineCount) :
    0 ≤ markedInput retained factor previous H initial := by
  rw [← markedInput_abs retained factor previous H initial]
  exact abs_nonneg _

variable (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

private abbrev nativeFlow := fun initial => geometricTrajectory (fullErrorRetainedDeletion retained)
  Identity.equivFin hd positive tau initial tau.1

private abbrev nativeWeight := canonicalNativePaperWeight (fullErrorRetainedOneLayer retained)
  (fullErrorRetainedDeletion retained) (fullErrorRetained_labelBounds retained)
  hd positive parameters.Lambda parameters.Gamma tau (fullErrorRetainedIndex retained)

private def native (input : Configuration d (molecule retained).data.incidence.lineCount → ℝ) :=
  phaseFiberSumReal (nativeFlow retained hd positive tau)
    (fun initial => nativeWeight retained hd positive tau initial * input initial)

private theorem native_L1 (capPositive : 1 ≤ parameters.Lambda)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (input : Configuration d (molecule retained).data.incidence.lineCount → ℝ)
    (inputL1 : Integrable input) : Integrable (native retained hd positive tau input) := by
  haveI : IsProbabilityMeasure (volume : Measure PUnit.{1}) := by
    change IsProbabilityMeasure (Measure.dirac (PUnit.unit : PUnit.{1}))
    infer_instance
  haveI : SigmaFinite (volume : Measure PUnit.{1}) := by
    change SigmaFinite (Measure.dirac (PUnit.unit : PUnit.{1}))
    exact Measure.dirac.instSigmaFinite
  haveI : SigmaFinite (volume : Measure (Configuration d (molecule retained).data.incidence.lineCount)) :=
    Measure.pi.sigmaFinite _
  have joint := integrable_canonicalNativePaperHistoryKernel (R := PUnit.{1})
    (fullErrorRetainedOneLayer retained) (fullErrorRetainedDeletion retained)
    (fullErrorRetained_labelBounds retained)
    (fullErrorRetainedRepresentative_conditions retained).1.1.1.2.2.2.2.1
    hd positive capPositive tau (fullErrorRetainedIndex retained) f0 finite
    (fun paired => input paired.1) (inputL1.comp_fst (volume : Measure PUnit.{1}))
  exact joint.of_comp_fst (show (volume : Measure PUnit.{1}) ≠ 0 from Measure.dirac_ne_zero)

private theorem marked_native_L1 (capPositive : 1 ≤ parameters.Lambda)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (factor : PhasePoint d → ℝ) (factorL1 : Integrable factor)
    (previous : ∀ H : Finset ℕ, LabelConfiguration d H → ℝ)
    (previousL1 : ∀ H : Marks retained, Integrable (previous H.1)) (H : Marks retained) :
    Integrable (native retained hd positive tau (markedInput retained factor previous H)) := by
  haveI : IsProbabilityMeasure (volume : Measure PUnit.{1}) := by
    change IsProbabilityMeasure (Measure.dirac (PUnit.unit : PUnit.{1}))
    infer_instance
  haveI : SigmaFinite (volume : Measure PUnit.{1}) := by
    change SigmaFinite (Measure.dirac (PUnit.unit : PUnit.{1}))
    exact Measure.dirac.instSigmaFinite
  haveI : SigmaFinite (volume : Measure (Configuration d (molecule retained).data.incidence.lineCount)) :=
    Measure.pi.sigmaFinite _
  have joint := (fullErrorMarkedHistory_L1_and_ae_integral (R := PUnit.{1})
    retained H.1 (Finset.mem_powerset.mp H.2) hd positive tau capPositive f0 finite
    (fun point => |factor point|) factorL1.abs
    (fun paired => |previous H.1 paired.1|)
    ((previousL1 H).abs.comp_fst (volume : Measure PUnit.{1}))).1
  exact joint.of_comp_fst (show (volume : Measure PUnit.{1}) ≠ 0 from Measure.dirac_ne_zero)

private theorem native_finite_sum (factor : PhasePoint d → ℝ)
    (previous : ∀ H : Finset ℕ, LabelConfiguration d H → ℝ)
    (residual : Configuration d (molecule retained).data.incidence.lineCount → ℝ)
    (output : Configuration d (molecule retained).data.incidence.lineCount) :
    native retained hd positive tau
        (fun initial => (∑ H : Marks retained, markedInput retained factor previous H initial) + |residual initial|) output =
      (∑ H : Marks retained, native retained hd positive tau (markedInput retained factor previous H) output) +
        native retained hd positive tau (fun initial => |residual initial|) output := by
  let family : Option (Marks retained) → Configuration d (molecule retained).data.incidence.lineCount → ℝ
    | none => fun initial => |residual initial|
    | some H => markedInput retained factor previous H
  have law := phaseFiberSumReal_finite_weighted_sum (nativeFlow retained hd positive tau)
    (finite_fiber_alexanderModifiedFlow hd positive
      (allOGeometricGoverning (fullErrorRetainedDeletion retained) Identity.equivFin tau) tau.1)
    (nativeWeight retained hd positive tau) family output
  simpa only [tsum_fintype, Fintype.sum_option, family, native, add_comm] using law.symm

private theorem ae_native_expansion_bound (factor : PhasePoint d → ℝ)
    (previous : ∀ H : Finset ℕ, LabelConfiguration d H → ℝ)
    (residual input : Configuration d (molecule retained).data.incidence.lineCount → ℝ)
    (expansion : ∀ᵐ initial ∂volume, input initial =
      (∑ H : Marks retained, sourceInput (molecule retained) H.1 (Finset.mem_powerset.mp H.2)
        factor (previous H.1) initial) + residual initial) :
    ∀ᵐ output ∂volume,
      0 ≤ native retained hd positive tau (fun initial => |input initial|) output ∧
      native retained hd positive tau (fun initial => |input initial|) output ≤
        (∑ H : Marks retained, native retained hd positive tau (markedInput retained factor previous H) output) +
          native retained hd positive tau (fun initial => |residual initial|) output := by
  let flow := nativeFlow retained hd positive tau
  let weight := nativeWeight retained hd positive tau
  let good := fun initial => input initial =
      (∑ H : Marks retained, sourceInput (molecule retained) H.1 (Finset.mem_powerset.mp H.2)
        factor (previous H.1) initial) + residual initial ∧ 0 ≤ weight initial
  have goodAE : ∀ᵐ initial ∂volume, good initial := by
    filter_upwards [expansion, ae_canonicalNativePaperWeight_geometric_support
      (fullErrorRetainedOneLayer retained) (fullErrorRetainedDeletion retained)
      (fullErrorRetained_labelBounds retained)
      (fullErrorRetainedRepresentative_conditions retained).1.1.1.2.2.2.2.1
      hd positive tau (fullErrorRetainedIndex retained)] with initial equal supported
    exact ⟨equal, supported.1.1⟩
  have imageNull : volume (flow '' {initial | ¬ good initial}) = 0 :=
    volume_image_alexanderModifiedFlow_of_null hd positive
      (allOGeometricGoverning (fullErrorRetainedDeletion retained) Identity.equivFin tau)
      tau.1 (ae_iff.mp goodAE)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp imageNull] with output outside
  have valid (initial : {initial // flow initial = output}) : good initial.1 := by
    by_contra absent
    exact outside ⟨initial.1, absent, initial.2⟩
  refine ⟨tsum_nonneg (fun initial => mul_nonneg (valid initial).2 (abs_nonneg _)), ?_⟩
  rw [← native_finite_sum retained hd positive tau factor previous residual output]
  letI : Fintype {initial // flow initial = output} :=
    (finite_fiber_alexanderModifiedFlow hd positive
      (allOGeometricGoverning (fullErrorRetainedDeletion retained) Identity.equivFin tau) tau.1 output).fintype
  change (∑' initial : {initial // flow initial = output}, weight initial.1 * |input initial.1|) ≤
    ∑' initial : {initial // flow initial = output}, weight initial.1 *
      ((∑ H : Marks retained, markedInput retained factor previous H initial.1) + |residual initial.1|)
  simp_rw [tsum_fintype]
  apply Finset.sum_le_sum
  intro initial _
  apply mul_le_mul_of_nonneg_left _ (valid initial).2
  rw [(valid initial).1]
  apply (abs_add_le _ _).trans
  apply add_le_add _ le_rfl
  have bound := Finset.abs_sum_le_sum_abs
    (fun H : Marks retained => sourceInput (molecule retained) H.1 (Finset.mem_powerset.mp H.2)
      factor (previous H.1) initial.1) Finset.univ
  simpa only [markedInput_abs] using bound

/-- The original full error correlation term is bounded by the sum of its
individual geometric positive marked integrals and its unchanged native
absolute residual term. The finite sum is integrated only after actual
native L1 is derived from input L1. No geometric L1 or measurability,
terminal regular qualification, or residual symmetry is assumed. -/
theorem ae_fullErrorNativeCorrelation_markedExpansion_majorant
    (capPositive : 1 ≤ parameters.Lambda)
    (caps : ℕ → ℕ) (L : ℕ) (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (factor : PhasePoint d → ℝ) (factorL1 : Integrable factor)
    (previous : ∀ H : Finset ℕ, LabelConfiguration d H → ℝ)
    (previousL1 : ∀ H : Marks retained, Integrable (previous H.1))
    (residual : Configuration d (molecule retained).data.incidence.lineCount → ℝ)
    (residualL1 : Integrable residual)
    (expansion : ∀ᵐ initial : Configuration d (molecule retained).data.incidence.lineCount ∂volume,
      actualSignedCorrelation epsilon
        (actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0)
        (molecule retained).data.incidence.lineCount initial =
      (∑ H : Marks retained, sourceInput (molecule retained) H.1 (Finset.mem_powerset.mp H.2)
        factor (previous H.1) initial) + residual initial) :
    let M := (fullErrorRetainedOneLayer retained).molecule
    let flow := fun initial => geometricTrajectory (fullErrorRetainedDeletion retained)
      Identity.equivFin hd positive tau initial tau.1
    let weight := canonicalNativePaperWeight (fullErrorRetainedOneLayer retained)
      (fullErrorRetainedDeletion retained) (fullErrorRetained_labelBounds retained)
      hd positive parameters.Lambda parameters.Gamma tau (fullErrorRetainedIndex retained)
    ∀ᵐ root : MoleculeRootConfiguration d M.data ∂volume,
      ENNReal.ofReal (associatedIntegralEpsilonFactor d M.data epsilon *
        ∫ nonroot : MoleculeNonrootConfiguration d M.data, phaseFiberSumReal flow
          (fun initial => weight initial * |actualSignedCorrelation epsilon
            (actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0)
            M.data.incidence.lineCount initial|)
          (assembleMoleculeConfiguration Identity.equivFin (root, nonroot))) ≤
      (∑ H : Marks retained, ENNReal.ofReal (associatedIntegralEpsilonFactor d M.data epsilon) *
        ∫⁻ nonroot : MoleculeNonrootConfiguration d M.data, ENNReal.ofReal
          (geometricUnsignedOperator (fullErrorRetainedDeletion retained) Identity.equivFin hd positive tau
            (sourceInput M H.1 (Finset.mem_powerset.mp H.2)
              (fun point => |factor point|) (fun previousRoot => |previous H.1 previousRoot|))
            (assembleMoleculeConfiguration Identity.equivFin (root, nonroot)))) +
      ENNReal.ofReal (associatedIntegralEpsilonFactor d M.data epsilon *
        ∫ nonroot : MoleculeNonrootConfiguration d M.data, phaseFiberSumReal flow
          (fun initial => weight initial * |residual initial|)
          (assembleMoleculeConfiguration Identity.equivFin (root, nonroot))) := by
  dsimp only
  let M := molecule retained
  let correlation := actualSignedCorrelation epsilon
    (actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0) M.data.incidence.lineCount
  haveI : SigmaFinite (volume : Measure (MoleculeRootConfiguration d M.data)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d M.data)) := Measure.pi.sigmaFinite _
  let split := moleculeConfigurationSplitMeasurableEquiv d M.data Identity.equivFin
  have inverse : MeasurePreserving split.symm
      ((volume : Measure (MoleculeRootConfiguration d M.data)).prod
        (volume : Measure (MoleculeNonrootConfiguration d M.data)))
      (volume : Measure (Configuration d M.data.incidence.lineCount)) :=
    (measurePreserving_moleculeConfigurationSplitMeasurableEquiv d M.data Identity.equivFin).symm
  have eachL1 := fun H : Marks retained => marked_native_L1 retained hd positive tau capPositive
    f0 finite factor factorL1 previous previousL1 H
  have residualNativeL1 := native_L1 retained hd positive tau capPositive f0 finite
    (fun initial => |residual initial|) residualL1.abs
  have eachSection := ae_all_iff.mpr (fun H : Marks retained =>
    (inverse.integrable_comp_of_integrable (eachL1 H)).prod_right_ae)
  have residualSection := (inverse.integrable_comp_of_integrable residualNativeL1).prod_right_ae
  have inputBound := ae_native_expansion_bound retained hd positive tau factor previous residual correlation expansion
  have sections := Measure.ae_ae_of_ae_prod (inverse.quasiMeasurePreserving.ae inputBound)
  have geometry := ae_canonicalNativePaperOperator_geometric_bounds
    (fullErrorRetainedOneLayer retained) (fullErrorRetainedDeletion retained)
    (fullErrorRetained_labelBounds retained)
    (fullErrorRetainedRepresentative_conditions retained).1.1.1.2.2.2.2.1
    hd positive tau (fullErrorRetainedIndex retained)
  have geometricSections := Measure.ae_ae_of_ae_prod (inverse.quasiMeasurePreserving.ae geometry)
  filter_upwards [eachSection, residualSection, sections, geometricSections]
    with root eachIntegrable residualIntegrable bounded geometric
  simp only [Function.comp_apply, split, moleculeConfigurationSplitMeasurableEquiv_symm_apply]
    at eachIntegrable residualIntegrable bounded geometric
  let assemble := fun nonroot : MoleculeNonrootConfiguration d M.data =>
    assembleMoleculeConfiguration Identity.equivFin (root, nonroot)
  let marked := fun H : Marks retained => fun nonroot =>
    native retained hd positive tau (markedInput retained factor previous H) (assemble nonroot)
  let remainder := fun nonroot => native retained hd positive tau (fun initial => |residual initial|) (assemble nonroot)
  let original := fun nonroot => native retained hd positive tau (fun initial => |correlation initial|) (assemble nonroot)
  change ∀ᵐ nonroot : MoleculeNonrootConfiguration d M.data ∂volume,
    0 ≤ original nonroot ∧
      original nonroot ≤ (∑ H : Marks retained, marked H nonroot) + remainder nonroot at bounded
  have markL1 (H : Marks retained) : Integrable (marked H) := eachIntegrable H
  have remainderL1 : Integrable remainder := residualIntegrable
  have markPositive (H : Marks retained) : 0 ≤ᵐ[volume] marked H := by
    filter_upwards [geometric] with nonroot law
    exact (law (markedInput retained factor previous H) (markedInput_nonnegative retained factor previous H)).1
  have remainderPositive : 0 ≤ᵐ[volume] remainder := by
    filter_upwards [geometric] with nonroot law
    exact (law (fun initial => |residual initial|) (fun _ => abs_nonneg _)).1
  have sumL1 : Integrable (fun nonroot => ∑ H : Marks retained, marked H nonroot) :=
    integrable_finsetSum Finset.univ (fun H _ => markL1 H)
  have integrated : (∫ nonroot, original nonroot) ≤
      (∑ H : Marks retained, ∫ nonroot, marked H nonroot) + ∫ nonroot, remainder nonroot := by
    have bound := integral_mono_of_nonneg (bounded.mono (fun _ law => law.1))
      (sumL1.add remainderL1) (bounded.mono (fun _ law => law.2))
    change (∫ nonroot, original nonroot) ≤
      ∫ nonroot, (∑ H : Marks retained, marked H nonroot) + remainder nonroot at bound
    simpa only [integral_add sumL1 remainderL1,
      integral_finsetSum Finset.univ (fun H _ => markL1 H)] using bound
  let scale := associatedIntegralEpsilonFactor d M.data epsilon
  have scalePositive : 0 ≤ scale := (associatedIntegralEpsilonFactor_pos positive).le
  have scaled : scale * (∫ nonroot, original nonroot) ≤
      (∑ H : Marks retained, scale * ∫ nonroot, marked H nonroot) +
        scale * ∫ nonroot, remainder nonroot := by
    simpa only [mul_add, Finset.mul_sum] using mul_le_mul_of_nonneg_left integrated scalePositive
  have markedNonnegative (H : Marks retained) : 0 ≤ scale * ∫ nonroot, marked H nonroot :=
    mul_nonneg scalePositive (integral_nonneg_of_ae (markPositive H))
  have residualNonnegative : 0 ≤ scale * ∫ nonroot, remainder nonroot :=
    mul_nonneg scalePositive (integral_nonneg_of_ae remainderPositive)
  calc
    _ ≤ ENNReal.ofReal ((∑ H : Marks retained, scale * ∫ nonroot, marked H nonroot) +
        scale * ∫ nonroot, remainder nonroot) := ENNReal.ofReal_le_ofReal scaled
    _ = (∑ H : Marks retained, ENNReal.ofReal (scale * ∫ nonroot, marked H nonroot)) +
        ENNReal.ofReal (scale * ∫ nonroot, remainder nonroot) := by
      rw [ENNReal.ofReal_add (Finset.sum_nonneg (fun H _ => markedNonnegative H)) residualNonnegative,
        ENNReal.ofReal_sum_of_nonneg (fun H _ => markedNonnegative H)]
    _ ≤ _ := by
      apply add_le_add _ le_rfl
      apply Finset.sum_le_sum
      intro H _
      rw [ENNReal.ofReal_mul scalePositive,
        ofReal_integral_eq_lintegral_ofReal (markL1 H) (markPositive H)]
      apply mul_le_mul_right
      apply lintegral_mono_ae
      filter_upwards [geometric] with nonroot law
      exact ENNReal.ofReal_le_ofReal
        (law (markedInput retained factor previous H) (markedInput_nonnegative retained factor previous H)).2

end
end Boltzmann.HardSphere.Section5ActualAE.Topological

namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Section4ActualAE
open Definition317ActualGeometricDynamics Section5GeometricCSourceWeight
open scoped NNReal BigOperators
noncomputable section

/-- Before any geometric comparison, the actual exceptional PAPER integral
is bounded by ALL original marked PAPER integrals and the SAME propagated
residual. Genuine input L1 supplies the sections used in the finite sum. -/
theorem ae_fullErrorNativeCorrelation_paperMarkedExpansion_majorant
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : FullErrorRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters))
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (capPositive : 1 ≤ parameters.Lambda)
    (caps : ℕ → ℕ) (L : ℕ) (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (factor : PhasePoint d → ℝ) (factorL1 : Integrable factor)
    (previous : ∀ H : Finset ℕ, LabelConfiguration d H → ℝ)
    (previousL1 : ∀ H : {H : Finset ℕ // H ∈ (fullErrorRetainedOneLayer retained).molecule.labels.labelSet.powerset},
      Integrable (previous H.1))
    (residual : Configuration d (fullErrorRetainedOneLayer retained).molecule.data.incidence.lineCount → ℝ)
    (residualL1 : Integrable residual)
    (expansion : ∀ᵐ initial : Configuration d (fullErrorRetainedOneLayer retained).molecule.data.incidence.lineCount ∂volume,
      actualSignedCorrelation epsilon
        (actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0)
        (fullErrorRetainedOneLayer retained).molecule.data.incidence.lineCount initial =
      (∑ H : {H : Finset ℕ // H ∈ (fullErrorRetainedOneLayer retained).molecule.labels.labelSet.powerset},
        sourceInput (fullErrorRetainedOneLayer retained).molecule H.1 (Finset.mem_powerset.mp H.2)
          factor (previous H.1) initial) + residual initial) :
    let M := (fullErrorRetainedOneLayer retained).molecule
    let flow := fun initial => geometricTrajectory (fullErrorRetainedDeletion retained)
      Identity.equivFin hd positive tau initial tau.1
    let weight := canonicalNativePaperWeight (fullErrorRetainedOneLayer retained)
      (fullErrorRetainedDeletion retained) (fullErrorRetained_labelBounds retained)
      hd positive parameters.Lambda parameters.Gamma tau (fullErrorRetainedIndex retained)
    ∀ᵐ root : MoleculeRootConfiguration d M.data ∂volume,
      associatedIntegralEpsilonFactor d M.data epsilon *
        (∫ nonroot : MoleculeNonrootConfiguration d M.data, phaseFiberSumReal flow
          (fun initial => weight initial * |actualSignedCorrelation epsilon
            (actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0)
            M.data.incidence.lineCount initial|)
          (assembleMoleculeConfiguration Identity.equivFin (root, nonroot))) ≤
      (∑ H : {H : Finset ℕ // H ∈ M.labels.labelSet.powerset},
        associatedIntegralEpsilonFactor d M.data epsilon *
          ∫ nonroot : MoleculeNonrootConfiguration d M.data, phaseFiberSumReal flow
            (fun initial => weight initial * sourceInput M H.1 (Finset.mem_powerset.mp H.2)
              (fun point => |factor point|) (fun previousRoot => |previous H.1 previousRoot|) initial)
            (assembleMoleculeConfiguration Identity.equivFin (root, nonroot))) +
      associatedIntegralEpsilonFactor d M.data epsilon *
        ∫ nonroot : MoleculeNonrootConfiguration d M.data, phaseFiberSumReal flow
          (fun initial => weight initial * |residual initial|)
          (assembleMoleculeConfiguration Identity.equivFin (root, nonroot)) := by
  dsimp only
  let M := molecule retained
  let correlation := actualSignedCorrelation epsilon
    (actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0) M.data.incidence.lineCount
  haveI : SigmaFinite (volume : Measure (MoleculeRootConfiguration d M.data)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d M.data)) := Measure.pi.sigmaFinite _
  let split := moleculeConfigurationSplitMeasurableEquiv d M.data Identity.equivFin
  have inverse : MeasurePreserving split.symm
      ((volume : Measure (MoleculeRootConfiguration d M.data)).prod
        (volume : Measure (MoleculeNonrootConfiguration d M.data)))
      (volume : Measure (Configuration d M.data.incidence.lineCount)) :=
    (measurePreserving_moleculeConfigurationSplitMeasurableEquiv d M.data Identity.equivFin).symm
  have eachL1 := fun H : Marks retained => marked_native_L1 retained hd positive tau capPositive
    f0 finite factor factorL1 previous previousL1 H
  have residualNativeL1 := native_L1 retained hd positive tau capPositive f0 finite
    (fun initial => |residual initial|) residualL1.abs
  have eachSection := ae_all_iff.mpr (fun H : Marks retained =>
    (inverse.integrable_comp_of_integrable (eachL1 H)).prod_right_ae)
  have residualSection := (inverse.integrable_comp_of_integrable residualNativeL1).prod_right_ae
  have inputBound := ae_native_expansion_bound retained hd positive tau factor previous residual correlation expansion
  have sections := Measure.ae_ae_of_ae_prod (inverse.quasiMeasurePreserving.ae inputBound)
  filter_upwards [eachSection, residualSection, sections]
    with root eachIntegrable residualIntegrable bounded
  simp only [Function.comp_apply, split, moleculeConfigurationSplitMeasurableEquiv_symm_apply]
    at eachIntegrable residualIntegrable bounded
  let assemble := fun nonroot : MoleculeNonrootConfiguration d M.data =>
    assembleMoleculeConfiguration Identity.equivFin (root, nonroot)
  let marked := fun H : Marks retained => fun nonroot =>
    native retained hd positive tau (markedInput retained factor previous H) (assemble nonroot)
  let remainder := fun nonroot => native retained hd positive tau (fun initial => |residual initial|) (assemble nonroot)
  let original := fun nonroot => native retained hd positive tau (fun initial => |correlation initial|) (assemble nonroot)
  change ∀ᵐ nonroot : MoleculeNonrootConfiguration d M.data ∂volume,
    0 ≤ original nonroot ∧
      original nonroot ≤ (∑ H : Marks retained, marked H nonroot) + remainder nonroot at bounded
  have markL1 (H : Marks retained) : Integrable (marked H) := eachIntegrable H
  have remainderL1 : Integrable remainder := residualIntegrable
  have sumL1 : Integrable (fun nonroot => ∑ H : Marks retained, marked H nonroot) :=
    integrable_finsetSum Finset.univ (fun H _ => markL1 H)
  have integrated : (∫ nonroot, original nonroot) ≤
      (∑ H : Marks retained, ∫ nonroot, marked H nonroot) + ∫ nonroot, remainder nonroot := by
    have bound := integral_mono_of_nonneg (bounded.mono (fun _ law => law.1))
      (sumL1.add remainderL1) (bounded.mono (fun _ law => law.2))
    change (∫ nonroot, original nonroot) ≤
      ∫ nonroot, (∑ H : Marks retained, marked H nonroot) + remainder nonroot at bound
    simpa only [integral_add sumL1 remainderL1,
      integral_finsetSum Finset.univ (fun H _ => markL1 H)] using bound
  have scaled := mul_le_mul_of_nonneg_left integrated
    (associatedIntegralEpsilonFactor_pos (data := M.data) (d := d) positive).le
  simpa only [mul_add, Finset.mul_sum, original, marked, remainder,
    native, markedInput, correlation, assemble, M, molecule] using scaled

end
end Boltzmann.HardSphere.Section5ActualAE.Topological

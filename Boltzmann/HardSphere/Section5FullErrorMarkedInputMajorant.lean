module

public import Boltzmann.HardSphere.Section5ActualErrorClassCorrelation
public import Boltzmann.HardSphere.Section5NativePaperGeometricMajorant
public import Boltzmann.HardSphere.Section5GeometricCSourceWeight

/-!
# The original full error molecule consumes the previous marked input

Use the original full error representative, its actual paper kernel and
every literal previous-label subset. The input is the same previous
correlation expansion used by the regular step, with the same residual.
Actual null-image control and full finite fibers first give geometric
domination; root Fubini then gives its epsilon-weighted positive integral.
No regular qualification, output L1 assumption or finite upper integral
is imposed on the error carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Section4ActualAE
open Definition317ActualGeometricDynamics Definition322323GeometricDynamicsIntegral
open Section5GeometricCSourceWeight
open scoped NNReal BigOperators
noncomputable section

variable {d N ell s : ℕ} {parameters : Definition57Parameters}
  (retained : FullErrorRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters))

private abbrev molecule := (fullErrorRetainedOneLayer retained).molecule
private abbrev Marks := {H : Finset ℕ // H ∈ (molecule retained).labels.labelSet.powerset}

private theorem sourceInput_absolute (H : Marks retained) (factor : PhasePoint d → ℝ)
    (previous : LabelConfiguration d H.1 → ℝ)
    (initial : Configuration d (molecule retained).data.incidence.lineCount) :
    |sourceInput (molecule retained) H.1 (Finset.mem_powerset.mp H.2) factor previous initial| =
      sourceInput (molecule retained) H.1 (Finset.mem_powerset.mp H.2)
        (fun point => |factor point|) (fun root => |previous root|) initial := by
  unfold sourceInput
  rw [abs_mul, Finset.abs_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro line _
  split_ifs <;> simp only [abs_one]

variable (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (caps : ℕ → ℕ) (L : ℕ) (f0 : OneParticleProbabilityDensity d)
  (factor : PhasePoint d → ℝ) (previous : ∀ H : Finset ℕ, LabelConfiguration d H → ℝ)
  (residual : Configuration d (molecule retained).data.incidence.lineCount → ℝ)

private abbrev correlation := actualSignedCorrelation epsilon
  (actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0)
  (molecule retained).data.incidence.lineCount

private def positiveInput := fun initial =>
  (∑ H : Marks retained, sourceInput (molecule retained) H.1 (Finset.mem_powerset.mp H.2)
    (fun point => |factor point|) (fun root => |previous H.1 root|) initial) + |residual initial|

private theorem positiveInput_nonnegative
    (initial : Configuration d (molecule retained).data.incidence.lineCount) :
    0 ≤ positiveInput retained factor previous residual initial := by
  apply add_nonneg _ (abs_nonneg _)
  apply Finset.sum_nonneg
  intro H _
  rw [← sourceInput_absolute retained H factor (previous H.1)]
  exact abs_nonneg _

private theorem output_majorant
    (expansion : ∀ᵐ initial : Configuration d (molecule retained).data.incidence.lineCount ∂volume,
      correlation retained hd positive tau caps L f0 initial =
        (∑ H : Marks retained, sourceInput (molecule retained) H.1 (Finset.mem_powerset.mp H.2)
          factor (previous H.1) initial) + residual initial) :
    let flow := fun initial => geometricTrajectory (fullErrorRetainedDeletion retained)
      Identity.equivFin hd positive tau initial tau.1
    let weight := canonicalNativePaperWeight (fullErrorRetainedOneLayer retained)
      (fullErrorRetainedDeletion retained) (fullErrorRetained_labelBounds retained)
      hd positive parameters.Lambda parameters.Gamma tau (fullErrorRetainedIndex retained)
    ∀ᵐ output : Configuration d (molecule retained).data.incidence.lineCount ∂volume,
      0 ≤ phaseFiberSumReal flow
        (fun initial => weight initial * |correlation retained hd positive tau caps L f0 initial|) output ∧
      phaseFiberSumReal flow
        (fun initial => weight initial * |correlation retained hd positive tau caps L f0 initial|) output ≤
        geometricUnsignedOperator (fullErrorRetainedDeletion retained) Identity.equivFin hd positive tau
          (positiveInput retained factor previous residual) output := by
  let flow := fun initial => geometricTrajectory (fullErrorRetainedDeletion retained)
    Identity.equivFin hd positive tau initial tau.1
  let weight := canonicalNativePaperWeight (fullErrorRetainedOneLayer retained)
    (fullErrorRetainedDeletion retained) (fullErrorRetained_labelBounds retained)
    hd positive parameters.Lambda parameters.Gamma tau (fullErrorRetainedIndex retained)
  have bounds := (fullErrorRetainedRepresentative_conditions retained).1.1.1.2.2.2.2.1
  have supported := ae_canonicalNativePaperWeight_geometric_support
    (fullErrorRetainedOneLayer retained) (fullErrorRetainedDeletion retained)
    (fullErrorRetained_labelBounds retained) bounds hd positive tau (fullErrorRetainedIndex retained)
  let good := fun initial => correlation retained hd positive tau caps L f0 initial =
      (∑ H : Marks retained, sourceInput (molecule retained) H.1 (Finset.mem_powerset.mp H.2)
        factor (previous H.1) initial) + residual initial ∧ 0 ≤ weight initial
  have goodAE : ∀ᵐ initial ∂volume, good initial := by
    filter_upwards [expansion, supported] with initial equal valid
    exact ⟨equal, valid.1.1⟩
  have null : volume (flow '' {initial | ¬ good initial}) = 0 :=
    volume_image_alexanderModifiedFlow_of_null hd positive
      (allOGeometricGoverning (fullErrorRetainedDeletion retained) Identity.equivFin tau)
      tau.1 (ae_iff.mp goodAE)
  have geometric := ae_canonicalNativePaperOperator_geometric_bounds
    (fullErrorRetainedOneLayer retained) (fullErrorRetainedDeletion retained)
    (fullErrorRetained_labelBounds retained) bounds hd positive tau (fullErrorRetainedIndex retained)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp null, geometric] with output outside geometricBound
  have valid (initial : {initial // flow initial = output}) : good initial.1 := by
    by_contra bad
    exact outside ⟨initial.1, bad, initial.2⟩
  refine ⟨tsum_nonneg (fun initial => mul_nonneg (valid initial).2 (abs_nonneg _)), ?_⟩
  apply le_trans _ (geometricBound (positiveInput retained factor previous residual)
    (positiveInput_nonnegative retained factor previous residual)).2
  have finiteFiber : {initial | flow initial = output}.Finite :=
    finite_fiber_alexanderModifiedFlow hd positive
      (allOGeometricGoverning (fullErrorRetainedDeletion retained) Identity.equivFin tau) tau.1 output
  letI : Fintype {initial // flow initial = output} := finiteFiber.fintype
  change (∑' initial : {initial // flow initial = output}, weight initial.1 *
      |correlation retained hd positive tau caps L f0 initial.1|) ≤
    ∑' initial : {initial // flow initial = output}, weight initial.1 *
      positiveInput retained factor previous residual initial.1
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
  simpa only [sourceInput_absolute] using bound

/-- The actual original error correlation integrand is bounded at its own
root by the geometric operator of ALL absolute marked inputs plus the SAME
absolute residual. The original epsilon factor and full nonroot volume are
retained; the upper nonnegative integral may be infinite. -/
theorem ae_fullErrorNativeCorrelation_markedInput_positive_majorant
    (expansion : ∀ᵐ initial : Configuration d (molecule retained).data.incidence.lineCount ∂volume,
      correlation retained hd positive tau caps L f0 initial =
        (∑ H : Marks retained, sourceInput (molecule retained) H.1 (Finset.mem_powerset.mp H.2)
          factor (previous H.1) initial) + residual initial) :
    let M := fullErrorRetainedOneLayer retained
    let flow := fun initial => geometricTrajectory (fullErrorRetainedDeletion retained)
      Identity.equivFin hd positive tau initial tau.1
    let weight := canonicalNativePaperWeight M (fullErrorRetainedDeletion retained)
      (fullErrorRetained_labelBounds retained) hd positive parameters.Lambda parameters.Gamma tau
      (fullErrorRetainedIndex retained)
    ∀ᵐ root : MoleculeRootConfiguration d M.molecule.data ∂volume,
      ENNReal.ofReal (associatedIntegralEpsilonFactor d M.molecule.data epsilon *
        ∫ nonroot : MoleculeNonrootConfiguration d M.molecule.data,
          phaseFiberSumReal flow
            (fun initial => weight initial * |correlation retained hd positive tau caps L f0 initial|)
            (assembleMoleculeConfiguration Identity.equivFin (root, nonroot))) ≤
      ENNReal.ofReal (associatedIntegralEpsilonFactor d M.molecule.data epsilon) *
        (∫⁻ nonroot : MoleculeNonrootConfiguration d M.molecule.data, ENNReal.ofReal
          (geometricUnsignedOperator (fullErrorRetainedDeletion retained) Identity.equivFin hd positive tau
            (fun initial => (∑ H : Marks retained,
              sourceInput M.molecule H.1 (Finset.mem_powerset.mp H.2)
                (fun point => |factor point|) (fun root => |previous H.1 root|) initial) + |residual initial|)
            (assembleMoleculeConfiguration Identity.equivFin (root, nonroot)))) := by
  let M := fullErrorRetainedOneLayer retained
  let chart := moleculeConfigurationSplitMeasurableEquiv d M.molecule.data Identity.equivFin
  haveI : SigmaFinite (volume : Measure (MoleculeRootConfiguration d M.molecule.data)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d M.molecule.data)) := Measure.pi.sigmaFinite _
  have preserving : MeasurePreserving chart.symm
      ((volume : Measure (MoleculeRootConfiguration d M.molecule.data)).prod
        (volume : Measure (MoleculeNonrootConfiguration d M.molecule.data)))
      (volume : Measure (Configuration d M.molecule.data.incidence.lineCount)) :=
    (measurePreserving_moleculeConfigurationSplitMeasurableEquiv d M.molecule.data Identity.equivFin).symm
  have operators := output_majorant retained hd positive tau caps L f0 factor previous residual expansion
  filter_upwards [Measure.ae_ae_of_ae_prod (preserving.quasiMeasurePreserving.ae operators)] with root good
  rw [ENNReal.ofReal_mul (associatedIntegralEpsilonFactor_pos positive).le]
  apply mul_le_mul_right
  let integrand := fun nonroot : MoleculeNonrootConfiguration d M.molecule.data =>
    phaseFiberSumReal
      (fun initial => geometricTrajectory (fullErrorRetainedDeletion retained) Identity.equivFin hd positive tau initial tau.1)
      (fun initial => canonicalNativePaperWeight M (fullErrorRetainedDeletion retained)
        (fullErrorRetained_labelBounds retained) hd positive parameters.Lambda parameters.Gamma tau
        (fullErrorRetainedIndex retained) initial * |correlation retained hd positive tau caps L f0 initial|)
      (assembleMoleculeConfiguration Identity.equivFin (root, nonroot))
  have nonnegative : 0 ≤ᵐ[volume] integrand := by
    filter_upwards [good] with nonroot valid
    exact valid.1
  by_cases integrable : Integrable integrand
  · rw [show (∫ nonroot, integrand nonroot) = _ from rfl,
      ofReal_integral_eq_lintegral_ofReal integrable nonnegative]
    apply lintegral_mono_ae
    filter_upwards [good] with nonroot valid
    exact ENNReal.ofReal_le_ofReal valid.2
  · change ENNReal.ofReal (∫ nonroot, integrand nonroot) ≤ _
    rw [integral_undef integrable, ENNReal.ofReal_zero]
    exact bot_le

end
end Boltzmann.HardSphere.Section5ActualAE.Topological

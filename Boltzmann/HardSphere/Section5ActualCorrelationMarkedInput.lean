module

public import Boltzmann.HardSphere.Section5ActualCorrelationExpansion
public import Boltzmann.HardSphere.Section5NativePaperGeometricMajorant
public import Boltzmann.HardSphere.Definition514MarkedInputIntegrable

/-!
# Original actual correlation input expanded into all marked subsets

The hypothesis is precisely the previous-layer correlation expansion used
in the induction. The conclusion acts on the SAME actual previous iterate
inside the original native paper operator. Every literal marked subset is
retained, together with the previous-layer residual Err from (5.40). Actual null-image control and finite full fibers supply the bound;
no operator, root-integral, summability or next-layer recurrence oracle is
assumed. The previous-layer expansion itself is not constructed here.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Section4ActualAE
open Definition317ActualGeometricDynamics
open scoped NNReal BigOperators
noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
  (base : Definition514MarkedExactFAtRoot parameters ell Q)

private abbrev Subsets := {H : Finset ℕ // H ∈ base.molecule.1.labels.labelSet.powerset}

private def markedSubset (H : Subsets base) : Definition514MarkedExactFAtRoot parameters ell Q where
  molecule := base.molecule
  previousLabels := H.1
  previousLabels_subset := Finset.mem_powerset.mp H.2

private theorem input_absolute {d : ℕ} (H : Subsets base) (factor : PhasePoint d → ℝ)
    (previous : LabelConfiguration d H.1 → ℝ) (initial : Configuration d base.molecule.1.data.incidence.lineCount) :
    |definition514MarkedEquation542Input d (markedSubset base H) factor previous initial| =
      definition514MarkedEquation542Input d (markedSubset base H) (fun point => |factor point|)
        (fun root => |previous root|) initial := by
  unfold definition514MarkedEquation542Input
  rw [abs_mul, Finset.abs_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro line _
  split_ifs <;> simp only [abs_one]

/-- The absolute actual previous truncated correlation, with the induction's
previous-layer expansion, is controlled by the complete finite sum of
original marked inputs plus the original propagated residual under the SAME native paper operator. The full
original O indexing and every raw preimage are retained. -/
theorem ae_actualNativeCorrelation_markedInput_majorant
    {d N : ℕ} (deleted : AllODeletedCMolecule base.molecule.1.data)
    (bounds : ∀ line, base.molecule.1.labels line ∈ Finset.Icc 1 N)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (index : Definition57ExactPaperOAtomIndexing (definition514MarkedOneLayerMolecule base))
    (caps : ℕ → ℕ) (L : ℕ) (f0 : OneParticleProbabilityDensity d)
    (factor : PhasePoint d → ℝ) (previous : ∀ H : Finset ℕ, LabelConfiguration d H → ℝ)
    (residual : Configuration d base.molecule.1.data.incidence.lineCount → ℝ)
    (expansion : ∀ᵐ initial : Configuration d base.molecule.1.data.incidence.lineCount ∂volume,
      actualSignedCorrelation epsilon (actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0)
        base.molecule.1.data.incidence.lineCount initial =
        (∑ H : {H : Finset ℕ // H ∈ base.molecule.1.labels.labelSet.powerset},
          definition514MarkedEquation542Input d
            { molecule := base.molecule, previousLabels := H.1, previousLabels_subset := Finset.mem_powerset.mp H.2 }
            factor (previous H.1) initial) + residual initial) :
    ∀ᵐ output : Configuration d base.molecule.1.data.incidence.lineCount ∂volume,
      let flow := fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial tau.1
      let weight := canonicalNativePaperWeight (definition514MarkedOneLayerMolecule base) deleted bounds hd positive
        parameters.Lambda parameters.Gamma tau index
      phaseFiberSumReal flow (fun initial => weight initial *
        |actualSignedCorrelation epsilon (actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0)
          base.molecule.1.data.incidence.lineCount initial|) output ≤
        (∑ H : {H : Finset ℕ // H ∈ base.molecule.1.labels.labelSet.powerset},
          phaseFiberSumReal flow (fun initial => weight initial *
            definition514MarkedEquation542Input d
              { molecule := base.molecule, previousLabels := H.1, previousLabels_subset := Finset.mem_powerset.mp H.2 }
              (fun point => |factor point|) (fun root => |previous H.1 root|) initial) output) +
        phaseFiberSumReal flow (fun initial => weight initial * |residual initial|) output := by
  let flow := fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial tau.1
  let weight := canonicalNativePaperWeight (definition514MarkedOneLayerMolecule base) deleted bounds hd positive
    parameters.Lambda parameters.Gamma tau index
  let correlation := actualSignedCorrelation epsilon
    (actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0) base.molecule.1.data.incidence.lineCount
  let input := fun (H : Subsets base) => definition514MarkedEquation542Input d (markedSubset base H) factor (previous H.1)
  let absoluteInput := fun (H : Subsets base) => definition514MarkedEquation542Input d (markedSubset base H)
    (fun point => |factor point|) (fun root => |previous H.1 root|)
  let good := fun initial => correlation initial = (∑ H : Subsets base, input H initial) + residual initial ∧ 0 ≤ weight initial
  have goodAE : ∀ᵐ initial ∂volume, good initial := by
    filter_upwards [expansion, ae_canonicalNativePaperWeight_geometric_support
      (definition514MarkedOneLayerMolecule base) deleted bounds base.molecule.2.1.2.2.2.2.1 hd positive tau index]
      with initial equal supported
    exact ⟨equal, supported.1.1⟩
  have null : volume (flow '' {initial | ¬ good initial}) = 0 :=
    volume_image_alexanderModifiedFlow_of_null hd positive (allOGeometricGoverning deleted Identity.equivFin tau)
      tau.1 (ae_iff.mp goodAE)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp null] with output outside
  have finiteFiber : {initial | flow initial = output}.Finite :=
    finite_fiber_alexanderModifiedFlow hd positive (allOGeometricGoverning deleted Identity.equivFin tau) tau.1 output
  letI : Fintype {initial // flow initial = output} := finiteFiber.fintype
  change (∑' initial : {initial // flow initial = output}, weight initial.1 * |correlation initial.1|) ≤
    (∑ H : Subsets base, ∑' initial : {initial // flow initial = output}, weight initial.1 * absoluteInput H initial.1) +
      ∑' initial : {initial // flow initial = output}, weight initial.1 * |residual initial.1|
  simp_rw [tsum_fintype]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro initial _
  have valid : good initial.1 := by
    by_contra bad
    exact outside ⟨initial.1, bad, initial.2⟩
  rw [valid.1, ← Finset.mul_sum, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ valid.2
  have bound := Finset.abs_sum_le_sum_abs (fun H : Subsets base => input H initial.1) Finset.univ
  apply (abs_add_le _ _).trans
  apply add_le_add _ le_rfl
  simpa only [input, absoluteInput, input_absolute] using bound

end
end Boltzmann.HardSphere.Section5ActualAE.Topological

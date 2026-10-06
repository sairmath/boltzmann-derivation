module

public import Boltzmann.Molecule.Definition818NormalizedActualProfileCutTree
public import Boltzmann.Molecule.Definition818ActualProfileCutTreeCompactLimit

/-!
# Common limits of the actual independently normalized leaf operators

Each leaf retains its own printed (7.6) factor in the independently
constructed tree operator following the ordered pattern of (8.7).
Its refinement into final connected components remains separate.
The proved factor identity, not a new
normalization assumption, connects this operator to the original whole
regularized integral. The same original compact test and original strict
time domain survive. No leafwise singular limit is taken or exchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NormalizedCutTreeCompactLimit

open Classical MeasureTheory Filter ProbabilityTheory
open ActualProfileCutTree ActualProfileCutTreeCompactLimit
open NormalizedActualProfileCutTree ActualCutKernelScaling
open scoped ENNReal Topology

noncomputable section

variable {data : MoleculeData} {wellFormed : data.WellFormed}
  (tree : CutTree data wellFormed) (d : ℕ)

/-- The actual leaf-normalized real integral has exactly the original
integer-power factor. This is algebraic; it does not assert L1 for arbitrary Q. -/
theorem integral_normalizedProfileKernel
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞)
    (positive : 0 < epsilon)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (Q : Definition73RealAssociatedVariables d data.incidence → ℝ) :
    (∫ input, Q input ∂normalizedProfileKernel tree d presentations epsilon
      profiles finiteProfiles fixed) =
      definition73AssociatedEpsilonFactor d data.incidence epsilon *
        ∫ input, Q input ∂profileKernel tree d presentations epsilon profiles fixed := by
  letI := isSFiniteKernel_profileKernel tree d presentations epsilon profiles finiteProfiles
  have nonnegative : 0 ≤ definition73AssociatedEpsilonFactor d data.incidence epsilon :=
    le_of_lt (zpow_pos positive _)
  rw [normalizedProfileKernel_eq_scaled tree d presentations epsilon profiles finiteProfiles positive,
    scaledKernel_apply, integral_smul_measure,
    ENNReal.toReal_ofReal nonnegative, smul_eq_mul]

/-- The common scale limit of independently normalized actual leaves is
the SAME original normalized full regular compact-test functional. -/
theorem tendsto_normalizedProfileKernel_canonical_full_compact
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (schedule : data.incidence.Definition73AtomLinearization)
    (full : data.incidence.IsFull)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (Q : Definition73RealAssociatedVariables d data.incidence → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q) :
    Tendsto (fun scale : ℝ =>
      ∫ input, Q input ∂normalizedProfileKernel tree d presentations epsilon
        (definition73ScaledLocalResidualProfiles
          (fun _ : data.incidence.Atom => definition73CanonicalLocalResidualProfile d) scale)
        (fun _ _ => ENNReal.ofReal_ne_top) fixed)
      atTop (𝓝 (schedule.definition73FullRegularAssociatedIntegral full wellFormed.linePathWellFormed
        presentations epsilon Q)) := by
  have original := tendsto_profileKernel_canonical_normalized_full_compact
    tree d allC schedule full presentations hd positive fixed Q continuousQ compactQ
  apply original.congr'
  exact Filter.Eventually.of_forall fun scale =>
    (integral_normalizedProfileKernel tree d presentations epsilon
      (definition73ScaledLocalResidualProfiles
        (fun _ : data.incidence.Atom => definition73CanonicalLocalResidualProfile d) scale)
      (fun _ _ => ENNReal.ofReal_ne_top) positive fixed Q).symm

/-- Independently normalized leaves preserve the original WHOLE strict
domain via scale first and cutoff second. No output-domain substitution. -/
theorem exists_normalizedProfileKernel_canonical_wholeDomain_iteratedLimit
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (schedule : data.incidence.Definition73AtomLinearization)
    (full : data.incidence.IsFull)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (tau : PositiveLayerWidth)
    (Q : Definition73RealAssociatedVariables d data.incidence → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q) :
    ∃ values : ℕ → ℝ,
      (∀ n, Tendsto (fun scale : ℝ =>
        ∫ input, (definition73WholeRealDomainCutoff data.layers tau n input.2 * Q input)
          ∂normalizedProfileKernel tree d presentations epsilon
            (definition73ScaledLocalResidualProfiles
              (fun _ : data.incidence.Atom => definition73CanonicalLocalResidualProfile d) scale)
            (fun _ _ => ENNReal.ofReal_ne_top) fixed)
        atTop (𝓝 (values n))) ∧
      Tendsto values atTop (𝓝 (schedule.definition73FullRegularAssociatedIntegral
        full wellFormed.linePathWellFormed presentations epsilon
        ((Prod.snd ⁻¹' definition73RealAssociatedTimeDomain data.layers tau).indicator Q))) := by
  obtain ⟨values, scales, limit⟩ :=
    exists_profileKernel_canonical_wholeDomain_iteratedLimit tree d allC schedule full
      presentations hd positive fixed tau Q continuousQ compactQ
  refine ⟨values, ?_, limit⟩
  intro n
  apply (scales n).congr'
  exact Filter.Eventually.of_forall fun scale =>
    (integral_normalizedProfileKernel tree d presentations epsilon
      (definition73ScaledLocalResidualProfiles
        (fun _ : data.incidence.Atom => definition73CanonicalLocalResidualProfile d) scale)
      (fun _ _ => ENNReal.ofReal_ne_top) positive fixed
      (fun input => definition73WholeRealDomainCutoff data.layers tau n input.2 * Q input)).symm

end

end Boltzmann.Molecule.NormalizedCutTreeCompactLimit

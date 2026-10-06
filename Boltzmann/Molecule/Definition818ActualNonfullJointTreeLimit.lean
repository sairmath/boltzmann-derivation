module

public import Boltzmann.Molecule.Definition818ActualChronologicalMeasure
public import Boltzmann.Molecule.Definition73NonfullJointProfileLimit
public import Boltzmann.Molecule.Definition73CanonicalResidualProfile

/-!
# Nonfull joint compact limits for actual normalized complete-component trees

Locked arXiv:2408.07818v3, Remark 8.15, Definition 8.16 / (8.7), and the
cut-only induction of Proposition 8.18, printed pages 73--74.

Every actual cut-tree leaf is refined into ALL its complete components,
each with its own printed epsilon factor and inherited fixed tuple. The
proved ordinary-profile tree identity and the original nonfull joint
source limit give one common-scale limit against the SAME compact signed
test of original star/time variables AND every original fixed parameter.
No new tree induction or fixed-slice integrability hypothesis is used.

The actual chronological execution has the same limit by its proved
readback measure identity. Every initial terminal tuple is allowed; the
fixed child still sees the SAME completed free output. No independent
product over dependent terminal laws or leafwise limit is substituted.

Ordinary fixed-parameter volume is used only on the approximating side.
The target is the existing singular nonfull regular JOINT measure, not a
pointwise mixed-fixed kernel or a density of its fixed marginal. The
all-C source, positive dimension/epsilon and compact-test restrictions
remain explicit. General C/O composition, physical Q, unrestricted Delta,
whole-domain removal, deletion/splitting and full Proposition 8.18 are
not asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNonfullJointTreeLimit

open Classical MeasureTheory Filter ProbabilityTheory
open ActualProfileCutTree ActualComponentRefinedCutTree
open FixedProfileFluxKernel ActualCutKernelScaling
open NonfullFixedCoordinateTransfer NonfullJointProfileLimit
open ActualCutTreeFinalComponentOrder ActualTerminalCoordinateChart
open ActualTerminalPrefixKernel ActualTerminalExecutionOrder
open ActualChronologicalMeasure FiniteDependentUpdateIntegral
open scoped ENNReal Topology

noncomputable section

private theorem canonicalMeasurable (M : RawIncidence) (d : ℕ) (scale : ℝ) :
    ∀ atom : M.Atom, Measurable
      (definition73ScaledLocalResidualProfiles
        (fun _ : M.Atom => definition73CanonicalLocalResidualProfile d) scale atom) := by
  intro atom
  change Measurable (fun residual : Definition73LocalPhaseTimeOutput d =>
    ENNReal.ofReal (scale ^ Module.finrank ℝ (Definition73LocalPhaseTimeOutput d) *
      definition73CanonicalLocalResidualProfile d (scale • residual)))
  apply Measurable.ennreal_ofReal
  exact (continuous_const.mul
    ((continuous_definition73CanonicalLocalResidualProfile d).comp
      (continuous_const_smul scale))).measurable

variable {data : MoleculeData} {wellFormed : data.WellFormed}
  (tree : CutTree data wellFormed) (d : ℕ)

private theorem integral_componentRefinedKernel_eq_density
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (measurableProfiles : ∀ atom, Measurable (profiles atom))
    (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (Q : Definition73RealAssociatedVariables d data.incidence → ℝ) :
    (∫ input, Q input ∂componentRefinedKernel tree d presentations positive profiles
      measurableProfiles finiteProfiles fixed) =
      definition73AssociatedEpsilonFactor d data.incidence epsilon *
        ∫ input, Q input *
          (definition73AllEdgeProfileFluxProduct presentations epsilon profiles
            (definition73GlueFixedPhase d data.incidence fixed input.1, input.2)).toReal
          ∂definition73RealAssociatedLebesgueVolume d data.incidence := by
  letI := isSFiniteKernel_fixedProfileFluxKernel presentations epsilon profiles finiteProfiles
  have nonnegative : 0 ≤ definition73AssociatedEpsilonFactor d data.incidence epsilon :=
    (zpow_pos positive _).le
  rw [componentRefinedKernel_eq_original tree d allC presentations positive profiles
    measurableProfiles finiteProfiles, scaledKernel_apply, integral_smul_measure,
    ENNReal.toReal_ofReal nonnegative, smul_eq_mul]
  congr 1
  rw [fixedProfileFluxKernel, Kernel.withDensity_apply _
    (measurable_fixedProfileFluxDensity presentations epsilon profiles measurableProfiles)]
  simp only [Kernel.const_apply]
  have measurableDensity : Measurable
      (fixedProfileFluxDensity presentations epsilon profiles fixed) := by
    apply (measurable_definition73AllEdgeProfileFluxProduct
      presentations epsilon profiles measurableProfiles).comp
    exact ((definition73StarFixedPhaseMeasurableEquiv d data.incidence).measurable.comp
      (measurable_fst.prodMk measurable_const)).prodMk measurable_snd
  rw [integral_withDensity_eq_integral_toReal_smul
    (f := fixedProfileFluxDensity presentations epsilon profiles fixed) measurableDensity
    (Filter.Eventually.of_forall (fun input => lt_top_iff_ne_top.mpr
      (fixedProfileFluxDensity_ne_top presentations epsilon profiles finiteProfiles fixed input))) Q]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun input => by
    dsimp only [fixedProfileFluxDensity]
    exact mul_comm _ _

/-- Independently normalized actual complete components at EVERY tree
leaf have the original nonfull JOINT compact-test limit. Ordinary fixed
volume tests all original fixed coordinates; it is not the limit marginal. -/
theorem tendsto_componentRefinedKernel_canonical_nonfull_joint_compact
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Q : Definition73RealAssociatedVariables d data.incidence ×
      Definition73FixedPhaseConfiguration d data.incidence → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q) :
    Tendsto (fun scale : ℝ =>
      ∫ originalFixed : Definition73FixedPhaseConfiguration d data.incidence,
        ∫ input, Q (input, originalFixed)
          ∂componentRefinedKernel tree d presentations positive
            (definition73ScaledLocalResidualProfiles
              (fun _ : data.incidence.Atom => definition73CanonicalLocalResidualProfile d) scale)
            (canonicalMeasurable data.incidence d scale)
            (fun _ _ => ENNReal.ofReal_ne_top) originalFixed)
      atTop (𝓝 (definition73AssociatedEpsilonFactor d data.incidence epsilon *
        ∫ input, Q input ∂nonfullFixedRegularJointMeasure schedule presentations epsilon)) := by
  letI : SigmaFinite
      (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  let profiles := fun _ : data.incidence.Atom => definition73CanonicalLocalResidualProfile d
  have original := (tendsto_integral_scaledProfileFluxProduct_nonfull_joint_compact
    schedule wellFormed.linePathWellFormed presentations hd positive Q continuousQ compactQ
    profiles (fun _ => definition73CanonicalLocalResidualProfile_nonneg d)
    (fun _ => hasCompactSupport_definition73CanonicalLocalResidualProfile d)
    (fun _ => integral_definition73CanonicalLocalResidualProfile d)).const_mul
      (definition73AssociatedEpsilonFactor d data.incidence epsilon)
  apply original.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with scale positiveScale
  have jointL1 := integrable_scaledProfileFluxProduct_nonfull_joint
    schedule wellFormed.linePathWellFormed presentations positive Q continuousQ compactQ
    profiles (fun _ => definition73CanonicalLocalResidualProfile_nonneg d)
    (fun _ => integral_definition73CanonicalLocalResidualProfile d) positiveScale
  calc
    _ = definition73AssociatedEpsilonFactor d data.incidence epsilon *
        ∫ originalFixed : Definition73FixedPhaseConfiguration d data.incidence,
          ∫ input, Q (input, originalFixed) *
            (definition73AllEdgeProfileFluxProduct presentations epsilon
              (definition73ScaledLocalResidualProfiles profiles scale)
              (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2)).toReal
            ∂definition73RealAssociatedLebesgueVolume d data.incidence :=
      congrArg (fun value : ℝ =>
        definition73AssociatedEpsilonFactor d data.incidence epsilon * value)
        (integral_prod_symm _ jointL1)
    _ = ∫ originalFixed : Definition73FixedPhaseConfiguration d data.incidence,
        definition73AssociatedEpsilonFactor d data.incidence epsilon *
          ∫ input, Q (input, originalFixed) *
            (definition73AllEdgeProfileFluxProduct presentations epsilon
              (definition73ScaledLocalResidualProfiles profiles scale)
              (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2)).toReal
            ∂definition73RealAssociatedLebesgueVolume d data.incidence :=
      (integral_const_mul (definition73AssociatedEpsilonFactor d data.incidence epsilon) _).symm
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun originalFixed =>
        (integral_componentRefinedKernel_eq_density tree d allC presentations positive
          (definition73ScaledLocalResidualProfiles profiles scale)
          (canonicalMeasurable data.incidence d scale) (fun _ _ => ENNReal.ofReal_ne_top)
          originalFixed (fun input => Q (input, originalFixed))).symm

/-- Literal chronological execution of every final component, from ANY
initial tuple, has the SAME joint limit. The signed test is transported by
the actual measure identity, not by taking toReal of infinite integrals. -/
theorem tendsto_terminalChronologicalKernel_canonical_nonfull_joint_compact
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (initialInputs : (part : TerminalComponent tree) →
      Definition73RealAssociatedVariables d (terminalData tree part).incidence)
    (Q : Definition73RealAssociatedVariables d data.incidence ×
      Definition73FixedPhaseConfiguration d data.incidence → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q) :
    Tendsto (fun scale : ℝ =>
      ∫ originalFixed : Definition73FixedPhaseConfiguration d data.incidence,
        ∫ state, Q ((terminalMeasurableEquiv tree d).symm state.2, originalFixed)
          ∂chronologicalKernel
            (terminalConfigurationKernel tree d presentations epsilon
              (definition73ScaledLocalResidualProfiles
                (fun _ : data.incidence.Atom => definition73CanonicalLocalResidualProfile d) scale)
              (fun _ _ => ENNReal.ofReal_ne_top))
            (terminalExecutionOrder tree) (originalFixed, initialInputs))
      atTop (𝓝 (definition73AssociatedEpsilonFactor d data.incidence epsilon *
        ∫ input, Q input ∂nonfullFixedRegularJointMeasure schedule presentations epsilon)) := by
  have original := tendsto_componentRefinedKernel_canonical_nonfull_joint_compact
    tree d allC schedule presentations hd positive Q continuousQ compactQ
  apply original.congr'
  exact Filter.Eventually.of_forall fun scale => by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun originalFixed =>
      (integral_chronologicalKernel_eq_componentRefinedKernel tree d presentations positive
        (definition73ScaledLocalResidualProfiles
          (fun _ : data.incidence.Atom => definition73CanonicalLocalResidualProfile d) scale)
        (canonicalMeasurable data.incidence d scale) (fun _ _ => ENNReal.ofReal_ne_top)
        originalFixed initialInputs (fun input => Q (input, originalFixed))
        (continuousQ.comp (continuous_id.prodMk continuous_const)).stronglyMeasurable).symm

end

end Boltzmann.Molecule.ActualNonfullJointTreeLimit

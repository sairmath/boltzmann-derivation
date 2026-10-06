module

public import Boltzmann.Molecule.Section14RootCenteredJoint
public import Boltzmann.Molecule.ActualRootMaskedCompactLimit
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# The original mixed-tree common-profile limit at EVERY single root

Use one compact normalized root bump to localize the existing joint limit.
The actual original root source and retained fixed-top source evaluate the
same centered test at the requested root, by the proved covariance laws.
All profile data are explicit normalized bumps. The tree's actual consumed
mask, both C/O kinds, the complete original Q and signed clocks remain.
This supplies the fixed-root original limit needed before (14.28)/P6.1;
it does not identify a composition of native terminal contact kernels.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14SingleRootProfileLimit

open Classical MeasureTheory Filter
open ActualProfileCutTree ActualTerminalClassStarSource ActualTreeConsumedMasks
open MaskedVectorRemainder ActualRootMaskedCompactLimit
open Section14RootCenteredTest Section14RootCenteredJoint RetainedFixedTopDisintegration
open scoped Topology ENNReal

noncomputable section

private def phaseBump (d : ℕ) : ContDiffBump (0 : PhasePoint d) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

private def radialBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- Explicit common-scale profiles on the actual tree mask; no profile data
or convergence premise is supplied by the caller. -/
def canonicalProfiles {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) (scale : ℝ) :
    data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞ :=
  maskedResidualProfiles (treeConsumedMask tree presentations)
    (fun _ _ point => ENNReal.ofReal
      (scale ^ Module.finrank ℝ (PhasePoint d) * (phaseBump d).normed volume (scale • point)))
    (fun _ radius => ENNReal.ofReal (scale * radialBump.normed volume (scale * radius)))

private theorem phase_bump_mass (d : ℕ) :
    (∫⁻ phase, ENNReal.ofReal ((phaseBump d).normed volume phase)) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (phaseBump d).integrable_normed
    (Filter.Eventually.of_forall (phaseBump d).nonneg_normed),
    (phaseBump d).integral_normed, ENNReal.ofReal_one]

private theorem measurable_scaled_phase (d : ℕ) (scale : ℝ) :
    Measurable (fun point : PhasePoint d => ENNReal.ofReal
      (scale ^ Module.finrank ℝ (PhasePoint d) * (phaseBump d).normed volume (scale • point))) := by
  apply Measurable.ennreal_ofReal
  exact measurable_const.mul ((phaseBump d).continuous_normed.measurable.comp
    (measurable_const_smul scale))

private theorem measurable_scaled_radial (scale : ℝ) :
    Measurable (fun radius : ℝ => ENNReal.ofReal
      (scale * radialBump.normed volume (scale * radius))) := by
  apply Measurable.ennreal_ofReal
  exact measurable_const.mul (radialBump.continuous_normed.measurable.comp
    (measurable_const.mul measurable_id))

private theorem measurable_canonicalProfiles {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (scale : ℝ) (atom : data.incidence.Atom) :
    Measurable (canonicalProfiles tree d presentations scale atom) := by
  unfold canonicalProfiles
  apply measurable_maskedResidualProfiles
  · exact fun _ _ => measurable_scaled_phase d scale
  · exact fun _ => measurable_scaled_radial scale

private def centeredJointPairing {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (root : data.incidence.Edge) (target : PhasePoint d)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ) (scale : ℝ) : ℝ≥0∞ :=
  ∫⁻ fixed : Definition73FixedPhaseConfiguration d data.incidence,
    ∫⁻ roots : RootBlocks tree d, ∫⁻ times : Definition73RealAtomTimes data.incidence,
      ENNReal.ofReal (rootCenteredTest root target ((phaseBump d).normed volume) Q
        (allEdgeReader tree d fixed (rootBlockReader tree d roots), times)) *
        definition73AllEdgeProfileFluxProduct presentations epsilon
          (canonicalProfiles tree d presentations scale)
          (allEdgeReader tree d fixed (rootBlockReader tree d roots), times)
      ∂volume ∂rootBlockMeasure tree d ∂volume

private theorem centeredJoint_eq {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (root : Definition73FixedEdge data.incidence)
    (onlyRoot : ∀ edge : Definition73FixedEdge data.incidence, edge = root)
    (target : PhasePoint d) (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Continuous Q) (scale : ℝ) :
    centeredJointPairing tree d presentations epsilon root.val target Q scale =
      ∫⁻ input : RootBlocks tree d × Definition73RealAtomTimes data.incidence,
        definition73AllEdgeProfileFluxProduct presentations epsilon
          (canonicalProfiles tree d presentations scale)
          (allEdgeReader tree d (fun _ => target) (rootBlockReader tree d input.1), input.2) *
        ENNReal.ofReal (Q (allEdgeReader tree d (fun _ => target)
          (rootBlockReader tree d input.1), input.2))
        ∂(rootBlockMeasure tree d).prod volume := by
  have equality := lintegral_centered_profile_joint tree d presentations epsilon
    (canonicalProfiles tree d presentations scale) (measurable_canonicalProfiles tree d presentations scale)
    root onlyRoot target ((phaseBump d).normed volume) Q
    (phaseBump d).continuous_normed hQ (phaseBump d).nonneg_normed (phase_bump_mass d)
  simpa only [centeredJointPairing, mul_comm] using equality

private theorem centeredJoint_limit {data : MoleculeData} {wf : data.WellFormed} {d : ℕ}
    (tree : CutTree data wf) (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (root : data.incidence.Edge) (target : PhasePoint d)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Continuous Q) (compactQ : HasCompactSupport Q) (nonnegativeQ : ∀ state, 0 ≤ Q state) :
    (∀ scale : ℝ, 0 < scale → centeredJointPairing tree d presentations epsilon root target Q scale < ⊤) ∧
      Tendsto (centeredJointPairing tree d presentations epsilon root target Q) atTop
        (𝓝 (∫⁻ input, ENNReal.ofReal
          (rootCenteredTest root target ((phaseBump d).normed volume) Q input)
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon)) := by
  let centered := rootCenteredTest root target ((phaseBump d).normed volume) Q
  have centeredContinuous : Continuous centered :=
    continuous_rootCenteredTest _ _ _ _ (phaseBump d).continuous_normed hQ
  have centeredCompact : HasCompactSupport centered :=
    hasCompactSupport_rootCenteredTest _ _ _ _ (phaseBump d).hasCompactSupport_normed compactQ
  have centeredNonnegative : ∀ input, 0 ≤ centered input :=
    nonnegative_rootCenteredTest _ _ _ _ (phaseBump d).nonneg_normed nonnegativeQ
  exact finite_and_tendsto_actualRootMaskedProfile_regularSource
    tree schedule presentations hd hepsilon centered centeredContinuous centeredCompact centeredNonnegative
    (fun _ _ => (phaseBump d).normed volume) (fun _ => radialBump.normed volume)
    (fun _ _ => (phaseBump d).nonneg_normed) (fun _ => radialBump.nonneg_normed)
    (fun _ _ => (phaseBump d).hasCompactSupport_normed) (fun _ => radialBump.hasCompactSupport_normed)
    (fun _ _ => (phaseBump d).integral_normed) (fun _ => radialBump.integral_normed)

/-- The actual original tree source is finite at each positive common scale
and converges to the EXISTING retained source at each prescribed root phase.
The singleton condition is the original fixed-edge carrier, not a source law. -/
theorem finite_and_tendsto_singleRoot_profile
    {data : MoleculeData} {wf : data.WellFormed} {d : ℕ}
    (tree : CutTree data wf) (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (root : FixedTopEdge data.incidence)
    (onlyRoot : ∀ edge : Definition73FixedEdge data.incidence, edge.val = root.val.val)
    (target : PhasePoint d)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Continuous Q) (compactQ : HasCompactSupport Q) (nonnegativeQ : ∀ state, 0 ≤ Q state) :
    let profiles := canonicalProfiles tree d presentations
    let state := fun input : RootBlocks tree d × Definition73RealAtomTimes data.incidence =>
      (allEdgeReader tree d (fun _ => target) (rootBlockReader tree d input.1), input.2)
    let pairing := fun scale : ℝ =>
      ∫⁻ input, definition73AllEdgeProfileFluxProduct presentations epsilon (profiles scale)
        (state input) * ENNReal.ofReal (Q (state input))
        ∂(rootBlockMeasure tree d).prod
          (volume : Measure (Definition73RealAtomTimes data.incidence))
    (∀ scale : ℝ, 0 < scale → pairing scale < ⊤) ∧
      Tendsto pairing atTop
        (𝓝 (∫⁻ state, ENNReal.ofReal (Q state)
          ∂retainedFixedTopKernel schedule wf.linePathWellFormed presentations epsilon
            (fun _ => target))) := by
  intro profiles state pairing
  let rootAll : Definition73FixedEdge data.incidence := ⟨root.val.val, root.property⟩
  have onlyAll (edge : Definition73FixedEdge data.incidence) : edge = rootAll :=
    Subtype.ext (onlyRoot edge)
  have onlyTop (edge : FixedTopEdge data.incidence) : edge = root :=
    Subtype.ext (Subtype.ext (onlyRoot ⟨edge.val.val, edge.property⟩))
  obtain ⟨jointFinite, jointLimit⟩ := centeredJoint_limit tree schedule presentations
    hd hepsilon root.val.val target Q hQ compactQ nonnegativeQ
  have joint_eq (scale : ℝ) :
      centeredJointPairing tree d presentations epsilon root.val.val target Q scale = pairing scale :=
    centeredJoint_eq tree d presentations epsilon rootAll onlyAll target Q hQ scale
  have target_eq := lintegral_centered_regular_joint schedule wf.linePathWellFormed presentations
    hd hepsilon root onlyTop target ((phaseBump d).normed volume) Q
    (phaseBump d).continuous_normed hQ (phaseBump d).nonneg_normed (phase_bump_mass d)
  rw [target_eq] at jointLimit
  refine ⟨fun scale positive => ?_, ?_⟩
  · rw [← joint_eq]
    exact jointFinite scale positive
  · exact jointLimit.congr (fun scale => joint_eq scale)

end
end Boltzmann.Molecule.Section14SingleRootProfileLimit

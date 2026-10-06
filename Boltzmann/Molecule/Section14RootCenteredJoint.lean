module

public import Boltzmann.Molecule.Section14RootCenteredPairings

/-!
# Removing the root bump from the original joint pairings

For the actual single-root boundary, native fixed-coordinate volume is one
phase volume. The same unit-mass root bump evaluates both original joint
pairings at the prescribed root. No almost-everywhere boundary value is
chosen. This supplies the joint-to-fixed-root step before (14.28)/P6.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14RootCenteredJoint

open Classical MeasureTheory
open Section14RootCenteredTest Section14RootCenteredPairings
open ActualProfileCutTree ActualTerminalClassStarSource RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

private theorem lintegral_single_coordinate {I : Type} [Fintype I] (root : I)
    (onlyRoot : ∀ i : I, i = root) (d : ℕ) (F : (I → PhasePoint d) → ℝ≥0∞)
    (hF : Measurable F) :
    (∫⁻ fixed, F fixed) = ∫⁻ phase : PhasePoint d, F (fun _ => phase) := by
  let originalEnumeration : Fintype I := inferInstance
  letI single : Unique I := ⟨⟨root⟩, onlyRoot⟩
  letI : Fintype I := originalEnumeration
  have volume_eq (enumeration : Fintype I) :
      @volume (I → PhasePoint d)
        (@MeasureSpace.pi I enumeration (fun _ => PhasePoint d) (fun _ => inferInstance)) =
      @volume (I → PhasePoint d)
        (@MeasureSpace.pi I originalEnumeration (fun _ => PhasePoint d) (fun _ => inferInstance)) :=
    congrArg (fun enumeration : Fintype I =>
      (show Measure (I → PhasePoint d) from @volume (I → PhasePoint d)
        (@MeasureSpace.pi I enumeration (fun _ => PhasePoint d) (fun _ => inferInstance))))
      (Subsingleton.elim enumeration originalEnumeration)
  have law := (((volume_preserving_funUnique I (PhasePoint d)).symm
    (MeasurableEquiv.funUnique I (PhasePoint d))).lintegral_comp hF).symm
  have inverse (phase : PhasePoint d) :
      (MeasurableEquiv.funUnique I (PhasePoint d)).symm phase = fun _ => phase := by
    funext i
    exact @uniqueElim_const I (PhasePoint d) single phase i
  simpa only [volume_eq, inverse] using law

/-- The original regular joint source with the compact centered test
equals the actual retained source at the requested root. -/
theorem lintegral_centered_regular_joint {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (root : FixedTopEdge M) (onlyRoot : ∀ edge : FixedTopEdge M, edge = root)
    (target : PhasePoint d) (bump : PhasePoint d → ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (hbump : Continuous bump) (hQ : Continuous Q) (bumpNonnegative : ∀ z, 0 ≤ bump z)
    (bumpMass : ∫⁻ phase, ENNReal.ofReal (bump phase) = 1) :
    (∫⁻ state, ENNReal.ofReal (rootCenteredTest root.val.val target bump Q state)
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ state, ENNReal.ofReal (Q state)
        ∂retainedFixedTopKernel schedule path presentations epsilon (fun _ => target) := by
  have measurableTest :=
    (continuous_rootCenteredTest root.val.val target bump Q hbump hQ).measurable.ennreal_ofReal
  rw [lintegral_joint_eq_retainedFixedTop schedule path presentations hd hepsilon measurableTest,
    lintegral_single_coordinate root onlyRoot d _ measurableTest.lintegral_kernel]
  calc
    _ = ∫⁻ phase : PhasePoint d, ENNReal.ofReal (bump phase) *
        ∫⁻ state, ENNReal.ofReal (Q state)
          ∂retainedFixedTopKernel schedule path presentations epsilon (fun _ => target) :=
      lintegral_congr fun phase => lintegral_centered_retained
        schedule path presentations epsilon root target phase bump Q hbump hQ bumpNonnegative
    _ = _ := by
      rw [lintegral_mul_const _ hbump.measurable.ennreal_ofReal, bumpMass, one_mul]

private instance phaseVolume_sigmaFinite (d : ℕ) : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private instance indexedVolume_sigmaFinite (d : ℕ) (I : Type*) [Fintype I] :
    SigmaFinite (volume : Measure (I → PhasePoint d)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

/-- The actual original fixed/root/clock profile pairing with the same
centered test evaluates the exact fiber at the requested root, at every scale. -/
theorem lintegral_centered_profile_joint {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (measurableProfiles : ∀ atom, Measurable (profiles atom))
    (root : Definition73FixedEdge data.incidence)
    (onlyRoot : ∀ edge : Definition73FixedEdge data.incidence, edge = root)
    (target : PhasePoint d) (bump : PhasePoint d → ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hbump : Continuous bump) (hQ : Continuous Q) (bumpNonnegative : ∀ z, 0 ≤ bump z)
    (bumpMass : ∫⁻ phase, ENNReal.ofReal (bump phase) = 1) :
    let state := fun fixed roots times =>
      (allEdgeReader tree d fixed (rootBlockReader tree d roots), times)
    (∫⁻ fixed : Definition73FixedPhaseConfiguration d data.incidence,
      ∫⁻ roots, ∫⁻ times : Definition73RealAtomTimes data.incidence,
        definition73AllEdgeProfileFluxProduct presentations epsilon profiles (state fixed roots times) *
          ENNReal.ofReal (rootCenteredTest root.val target bump Q (state fixed roots times))
        ∂volume ∂rootBlockMeasure tree d ∂volume) =
      ∫⁻ input : RootBlocks tree d × Definition73RealAtomTimes data.incidence,
        definition73AllEdgeProfileFluxProduct presentations epsilon profiles
          (state (fun _ => target) input.1 input.2) *
        ENNReal.ofReal (Q (state (fun _ => target) input.1 input.2))
        ∂(rootBlockMeasure tree d).prod volume := by
  intro state
  let mu := (rootBlockMeasure tree d).prod
    (volume : Measure (Definition73RealAtomTimes data.incidence))
  let density := fun pair : Definition73FixedPhaseConfiguration d data.incidence ×
      (RootBlocks tree d × Definition73RealAtomTimes data.incidence) =>
    definition73AllEdgeProfileFluxProduct presentations epsilon profiles (state pair.1 pair.2.1 pair.2.2) *
      ENNReal.ofReal (rootCenteredTest root.val target bump Q (state pair.1 pair.2.1 pair.2.2))
  have measurableState : Measurable (fun pair : Definition73FixedPhaseConfiguration d data.incidence ×
      (RootBlocks tree d × Definition73RealAtomTimes data.incidence) => state pair.1 pair.2.1 pair.2.2) :=
    ((definition73StarFixedPhaseMeasurableEquiv d data.incidence).measurable.comp
      (((starPhaseEquiv tree d).measurable.comp ((measurable_rootBlockReader tree d).comp
        (measurable_fst.comp measurable_snd))).prodMk measurable_fst)).prodMk
      (measurable_snd.comp measurable_snd)
  have measurableDensity : Measurable density :=
    ((measurable_definition73AllEdgeProfileFluxProduct presentations epsilon profiles measurableProfiles).mul
      (continuous_rootCenteredTest root.val target bump Q hbump hQ).measurable.ennreal_ofReal).comp
        measurableState
  letI : SigmaFinite (rootBlockMeasure tree d) := by unfold rootBlockMeasure; infer_instance
  calc
    _ = ∫⁻ fixed, ∫⁻ input, density (fixed, input) ∂mu := by
      apply lintegral_congr
      intro fixed
      exact (lintegral_prod _ (measurableDensity.comp measurable_prodMk_left).aemeasurable).symm
    _ = ∫⁻ phase : PhasePoint d, ∫⁻ input, density ((fun _ => phase), input) ∂mu :=
      lintegral_single_coordinate root onlyRoot d _ measurableDensity.lintegral_prod_right'
    _ = ∫⁻ phase : PhasePoint d, ENNReal.ofReal (bump phase) *
        ∫⁻ input : RootBlocks tree d × Definition73RealAtomTimes data.incidence,
          definition73AllEdgeProfileFluxProduct presentations epsilon profiles
            (state (fun _ => target) input.1 input.2) *
          ENNReal.ofReal (Q (state (fun _ => target) input.1 input.2)) ∂mu :=
      lintegral_congr fun phase => lintegral_centered_profile tree d presentations epsilon
        profiles measurableProfiles root target phase bump Q hbump hQ bumpNonnegative
    _ = _ := by
      rw [lintegral_mul_const _ hbump.measurable.ennreal_ofReal, bumpMass, one_mul]

end
end Boltzmann.Molecule.Section14RootCenteredJoint

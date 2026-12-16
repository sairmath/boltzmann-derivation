module

public import Boltzmann.Estimates.Section6ActualFullTruncationHistorySource
public import Boltzmann.Molecule.Section5ActualLayerReplayAE
public import Boltzmann.HardSphere.UniformInitialCollisionExclusion

/-!
# The actual padded bad-history input follows the same selected replay

For the terminal source in (5.96)--(5.98), the computed prescribed
certificate already starts at the literal original restricted initial
configuration, including every missing root phase. The finite coordinate
restriction theorem gives ONE original initial full-volume set on which
all such restricted configurations are Alexander-good. Actual certificate
uniqueness then identifies the same assembly with the existing selected
Chapter-5 causal replay, before all query times.

This supplies the actual terminal input to the existing ordered source
piece consumers. It does not reconstruct lower histories, identify the
geometric Definition-3.17 rule, or assert a global truncation splice.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
noncomputable section
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal

private theorem ae_all_restrictedInitials_alexanderGood
    {d N : ℕ} {epsilon : ℝ} (positive : 0 < epsilon) :
    ∀ᵐ initial : Configuration d N ∂volume,
      ∀ K : ℕ, ∀ embedding : Fin K ↪ Fin N,
        (fun particle => initial (embedding particle)) ∉
          alexanderDynamicalExceptionalSet d K epsilon := by
  apply ae_all_iff.mpr
  intro K
  apply ae_all_iff.mpr
  intro embedding
  exact (configuration_restrict_quasiMeasurePreserving embedding).ae
    (measure_eq_zero_iff_ae_notMem.mp (volume_alexanderDynamicalExceptionalSet positive))

/-- The actual padded component's selected replay is the SAME computed
assembly on ONE original initial conull set, before every source history,
particle choice, output layer, normalized labeling and replay query.
The original restricted initial law and missing-root phases are unchanged. -/
theorem section6_ae_actualRootPadding_selectedReplay
    {d N : ℕ} {epsilon : ℝ} (dimension : 2 ≤ d) (positive : 0 < epsilon) :
    ∀ᵐ initial : Configuration d N ∂volume,
      ∀ (Pro : ModifiedGoverningProperty d N epsilon)
        (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
        (query : ℝ≥0) (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
        (ell : ℕ) (ellPositive : 1 ≤ ell) (tau : PositiveLayerWidth)
        (queryBound : query ≤ (ell : ℝ≥0) * tau.1) (_localBound : query ≤ tau.1)
        (particle : Fin N) (outputLayer s : ℕ) (_positiveOutputLayer : 1 ≤ outputLayer)
        (roots : s ≤ N),
        let padded := regular.section15ActualRootPadding ell ellPositive tau queryBound
          particle outputLayer s
        let state := certificate.section15ActualRootPaddingState regular ell ellPositive tau
          queryBound particle outputLayer s roots
        ∀ labels : NormalizedLineLabeling padded.data.incidence,
          (alexanderModifiedDynamicsRegularRealization dimension positive
            (section5CausalReplayGoverning labels)).trajectory
            (fun internal => initial (certificate.section15ActualRootPaddingParticle regular
              ell ellPositive tau queryBound particle outputLayer s roots (labels.symm internal))) =
            padded.wellFormed.linePathWellFormed.definition73AssembledTrajectory
              labels state.1 state.2 := by
  filter_upwards [ae_all_restrictedInitials_alexanderGood (d := d) (N := N) positive,
    ae_allTrajectories_noInitialCollision (d := d) (N := N) positive]
    with initial restrictedGood noZero
  intro Pro certificate query regular ell ellPositive tau queryBound localBound particle
    outputLayer s positiveOutputLayer roots
  dsimp only
  intro labels
  let padded := regular.section15ActualRootPadding ell ellPositive tau queryBound
    particle outputLayer s
  let restricted := fun internal => initial (certificate.section15ActualRootPaddingParticle
    regular ell ellPositive tau queryBound particle outputLayer s roots (labels.symm internal))
  let embedding : Fin padded.data.incidence.lineCount ↪ Fin N :=
    { toFun := fun internal => certificate.section15ActualRootPaddingParticle regular
        ell ellPositive tau queryBound particle outputLayer s roots (labels.symm internal)
      inj' := (certificate.section15ActualRootPaddingParticle regular ell ellPositive tau
        queryBound particle outputLayer s roots).injective.comp labels.symm.injective }
  have good : restricted ∉
      alexanderDynamicalExceptionalSet d padded.data.incidence.lineCount epsilon :=
    restrictedGood padded.data.incidence.lineCount embedding
  let computed := certificate.section6ActualRootPaddingPrescribedCertificate regular ell
    ellPositive tau queryBound particle outputLayer s roots dimension positive
    positiveOutputLayer localBound (noZero certificate.trajectory certificate.initial) labels
  let selected := alexanderModifiedDynamicsRegularRealization dimension positive
    (section15PrescribedHistoryGoverning labels)
  have same : computed.trajectory = selected.trajectory restricted :=
    (selected.trajectory_unique restricted good computed).trans
      (selected.extendTrajectory_eq_certificate (fun state _ => state) good).symm
  have original := certificate.section6ActualRootPaddingPrescribedCertificate_trajectory
    regular ell ellPositive tau queryBound particle outputLayer s roots dimension positive
    positiveOutputLayer localBound (noZero certificate.trajectory certificate.initial) labels
  have replay := same.symm.trans original
  dsimp only [selected] at replay
  rw [section15PrescribedHistoryGoverning_eq_section5CausalReplayGoverning
    (d := d) (epsilon := epsilon) padded.wellFormed labels] at replay
  exact replay

end
end Boltzmann.HardSphere

module

public import Boltzmann.HardSphere.Section5ActualAEPartialDynamics
public import Boltzmann.HardSphere.PartialDynamicsRelabelCovariance

/-!
# Physical relabeling of the actual Chapter 5 partial trajectories

The already proved causal subsystem comparison applies to a bijective
particle chart: its isolation condition follows from surjectivity. The
actual Alexander certificates and their finite histories are supplied on
both sides by their genuine exceptional sets. No governing covariance,
flow equality, or total certified realization is an input.

The resulting equality uses the existing `Section5ActualAE.partialTrajectory`
and the original Definition 5.1 subset-label action. It is an initial-volume
AE result before all observation times, not an inhabitant of the legacy
pointwise `Definition51PartialDynamicsRelabelCovariance` interface.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- The actual causal representatives commute with a bijective physical
chart on one original-initial conull set before ALL observation times.
Surjectivity supplies the subsystem isolation condition. -/
theorem ae_actualCausalTrajectory_equiv
    {d K N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (particles : Fin K ≃ Fin N) :
    ∀ᵐ initial : Configuration d N ∂volume,
      ∀ (time : ℝ≥0) (particle : Fin K),
        ((alexanderModifiedDynamicsRegularRealization hd positive
          (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).trajectory
            (fun particle => initial (particles particle))) time particle =
        ((alexanderModifiedDynamicsRegularRealization hd positive
          (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).trajectory initial)
            time (particles particle) := by
  have preserving : MeasurePreserving
      (fun initial : Configuration d N => fun particle => initial (particles particle))
      volume volume := by
    convert volume_measurePreserving_piCongrLeft
      (fun _ : Fin K => PhasePoint d) particles.symm using 1
    funext initial particle
    simpa only [Equiv.symm_apply_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply particles.symm
        (β := fun _ : Fin K => PhasePoint d) initial (particles particle)).symm
  filter_upwards
    [preserving.quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.mp
      (volume_alexanderDynamicalExceptionalSet (d := d) (N := K) positive)),
     measure_eq_zero_iff_ae_notMem.mp
      (volume_alexanderDynamicalExceptionalSet (d := d) (N := N) positive)]
      with initial localGood ambientGood
  let S := alexanderModifiedDynamicsRegularRealization (N := K) hd positive
    (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)
  let T := alexanderModifiedDynamicsRegularRealization (N := N) hd positive
    (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)
  let localCertificate := S.certificate (fun particle => initial (particles particle)) localGood
  let ambientCertificate := T.certificate initial ambientGood
  intro time particle
  have comparison := section4Causal_subsystem_prefixEquivalent
    .particleLineCount Lambda Gamma ambientCertificate particles.toEmbedding
    localCertificate time
    (ambientCertificate.regularTrajectoryOn_of_notMem_exceptional ambientGood time).collisionTimesFinite
    (localCertificate.regularTrajectoryOn_of_notMem_exceptional localGood time).collisionTimesFinite
    (fun _ _ _ other _ _ => particles.surjective other)
  have atTime := congrFun ((trajectoryPrefixEquivalent_iff.mp comparison) time le_rfl) particle
  change S.trajectory _ time particle = T.trajectory initial time (particles particle)
  rw [ModifiedDynamicsRegularRealization.trajectory,
    S.extendTrajectory_eq_certificate _ localGood,
    ModifiedDynamicsRegularRealization.trajectory,
    T.extendTrajectory_eq_certificate _ ambientGood]
  exact atTime

/-- The original subset-label action commutes with the selected actual
partial trajectory on ONE subset-initial conull set before every ambient
permutation and every time. Empty subsets and time zero are included. -/
theorem ae_partialTrajectory_relabel
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (lambda : Definition51ParticleSubset N) :
    ∀ᵐ initial : Definition51PartialConfiguration d lambda ∂volume,
      ∀ (sigma : Equiv.Perm (Definition46ParticleLabel N)) (time : ℝ≥0),
        partialTrajectory hd positive Lambda Gamma (lambda.image sigma)
            (definition51RelabelPartialConfiguration sigma initial) time =
          definition51RelabelPartialConfiguration sigma
            (partialTrajectory hd positive Lambda Gamma lambda initial time) := by
  rw [ae_all_iff]
  intro sigma
  let sourceLabels := Fintype.equivFin (Definition51SubsetLabel lambda)
  let targetLabels := Fintype.equivFin (Definition51SubsetLabel (lambda.image sigma))
  let labels := definition51SubsetLabelRelabelEquiv sigma lambda
  let particles := targetLabels.symm.trans (labels.symm.trans sourceLabels)
  have natural := ae_actualCausalTrajectory_equiv hd positive Lambda Gamma particles
  filter_upwards [(measurePreserving_definition51SubsetConfigurationEquiv
    d lambda).quasiMeasurePreserving.ae natural] with initial same
  have initialEq :
      definition51SubsetConfigurationEquiv d (lambda.image sigma)
          (definition51RelabelPartialConfiguration sigma initial) =
        fun particle => definition51SubsetConfigurationEquiv d lambda initial
          (particles particle) := by
    funext particle
    change initial (labels.symm (targetLabels.symm particle)) =
      initial (sourceLabels.symm (particles particle))
    simp only [particles, Equiv.trans_apply, Equiv.symm_apply_apply]
  intro time
  funext label
  change (subsetRealization hd positive Lambda Gamma (lambda.image sigma)).trajectory
      (definition51SubsetConfigurationEquiv d (lambda.image sigma)
        (definition51RelabelPartialConfiguration sigma initial)) time (targetLabels label) =
    (subsetRealization hd positive Lambda Gamma lambda).trajectory
      (definition51SubsetConfigurationEquiv d lambda initial) time
        (sourceLabels (labels.symm label))
  rw [initialEq]
  simpa only [subsetRealization, particles, Equiv.trans_apply, Equiv.symm_apply_apply] using
    same time (targetLabels label)

/-- The actual partial-flow covariance is available on ONE full-initial
conull set before all literal subsets, ambient permutations and times.
This is the common ambient domain needed by finite interaction families. -/
theorem ae_allSubset_partialTrajectory_relabel
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (lambda : Definition51ParticleSubset N)
        (sigma : Equiv.Perm (Definition46ParticleLabel N)) (time : ℝ≥0),
        partialTrajectory hd positive Lambda Gamma (lambda.image sigma)
            (definition51RelabelPartialConfiguration sigma
              (definition51RestrictConfiguration lambda initial)) time =
          definition51RelabelPartialConfiguration sigma
            (partialTrajectory hd positive Lambda Gamma lambda
              (definition51RestrictConfiguration lambda initial) time) := by
  letI : SigmaFinite (volume : Measure (Boltzmann.PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Boltzmann.Position d)).prod
      (volume : Measure (Boltzmann.Velocity d)))
    infer_instance
  rw [ae_all_iff]
  intro lambda
  letI : SigmaFinite (volume : Measure (Definition51PartialConfiguration d lambda)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure (Definition51ComplementConfiguration d lambda)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have split := (measurePreserving_definition51SplitConfigurationMeasurableEquiv
    d lambda).quasiMeasurePreserving
  have selected := MeasureTheory.QuasiMeasurePreserving.fst split
  simpa only [Function.comp_def, definition51SplitConfigurationMeasurableEquiv_apply,
    definition51SplitConfiguration, Equiv.coe_fn_mk] using
    selected.ae (ae_partialTrajectory_relabel hd positive Lambda Gamma lambda)

end
end Boltzmann.HardSphere.Section5ActualAE

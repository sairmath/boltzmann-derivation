module

public import Boltzmann.HardSphere.Section5AllOReplayReduction
public import Boltzmann.Molecule.Definition73PhysicalLabeledResidualMass
public import Boltzmann.Molecule.Definition73AlmostEverywhereCompactResidualApproximation
public import Boltzmann.Molecule.Definition73WholeDomainInnerCutoff

/-!
# The original mixed residual time fiber on the selected replay

The independent, Jacobian-normalized simultaneous residual Dirac has exactly
the original mixed reduction indicator on the actual all-O selected replay.
Its bottom is the forward original clock of the inverse normalized initial
configuration. The time event is an arbitrary measurable subset of the WHOLE
strict real D, with no additional chronology or regularity requirement.

The second result evaluates the actual ordinary-volume printed residual and
single printed-flux approximation. For each continuous compact inner cutoff,
the profile scale tends to infinity first. Removing those cutoffs then gives
the entire original open D and the same replay indicator. Every profile is
allowed on ONE initial conull set. The original residual closure/grazing
theorem supplies this set; no boundary-null assumption or limit exchange is
used. Each limit exists before `limUnder` is evaluated.

This is an all-bottom fiber result. It neither gives every prescribed root
fiber an AE property nor identifies the Definition-3.17 strict-prefix rule
with a replacement oracle. The ordered distributional limit is not asserted
to be a single-scale mollification of the discontinuous D indicator.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AllODeletion

open Classical Boltzmann.HardSphere MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable section

/-- The original simultaneous residual time mass is the selected replay's
OWN original mixed reduction indicator, at almost every physical initial
configuration. No prescribed-flow support equality is supplied. -/
theorem section5AllO_ae_residualDirac_time_mass_eq_replay_indicator
    {source target : MoleculeData} {d : ℕ}
    (deletion : AllODeletion source target) (hd : 2 ≤ d)
    (hlowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (timeSet : Set (Definition73RealAtomTimes source.incidence))
    (hsub : timeSet ⊆ definition73RealAssociatedTimeDomain source.layers tau)
    (schedule : source.incidence.Definition73AtomLinearization)
    (hmeas : MeasurableSet timeSet) :
    ∀ᵐ initial : Configuration d source.incidence.lineCount ∂volume,
      definition73FixedBottomResidualDiracMeasure
        deletion.source_wellFormed.linePathWellFormed presentations epsilon
          (definition73BottomClockOriginMeasurableEquiv
            (((source.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))
            ((definition73BottomEndToNormalizedConfigurationMeasurableEquiv
              deletion.source_wellFormed.lineEndWellFormed labels d).symm initial))
          ((fun outputs : source.incidence.Atom → Definition73LocalPhaseTimeOutput d =>
            fun atom => (outputs atom).2) ⁻¹' timeSet) =
        if ∃ reduction : AssociatedTopologicalReduction source epsilon
            (fun time particle =>
              (alexanderModifiedDynamicsRegularRealization hd hepsilon
                (section5CausalReplayGoverning
                  (deletion.transportNormalizedLineLabeling labels))).trajectory
                  (deletion.definition73PhysicalConfigurationMeasurableEquiv d initial)
                  time (finCongr deletion.lineCount_eq particle)) tau.1,
          reduction.lineParticleEquiv = labels ∧ reduction.absoluteClockAtomTimes ∈ timeSet
        then 1 else 0 := by
  filter_upwards
    [deletion.source_wellFormed.ae_definition73ResidualDirac_time_mass_eq_physicalLabeledReduction_indicator
      hd hlowest labels presentations tau hepsilon timeSet hsub schedule hmeas,
     deletion.section5_ae_initial_labeledReduction_iff_allOReplay
      hd hlowest labels presentations tau hepsilon schedule] with initial mass event
  rw [mass, event timeSet]

private def outputDomainCutoff {M : RawIncidence} {d : ℕ}
    (layers : LayerData M) (tau : PositiveLayerWidth) (n : ℕ)
    (outputs : M.Atom → Definition73LocalPhaseTimeOutput d) : ℝ :=
  max 0 (min 1 ((n : ℝ) + 1 - ‖outputs‖)) *
    definition73WholeRealDomainCutoff layers tau n (fun atom => (outputs atom).2)

private theorem outputDomainCutoff_continuous_compact
    {M : RawIncidence} {d : ℕ} (layers : LayerData M)
    (tau : PositiveLayerWidth) (n : ℕ) :
    Continuous (outputDomainCutoff (d := d) layers tau n) ∧
      HasCompactSupport (outputDomainCutoff (d := d) layers tau n) := by
  have radialContinuous : Continuous (fun outputs : M.Atom → Definition73LocalPhaseTimeOutput d =>
      max (0 : ℝ) (min 1 ((n : ℝ) + 1 - ‖outputs‖))) := by fun_prop
  have radialCompact : HasCompactSupport
      (fun outputs : M.Atom → Definition73LocalPhaseTimeOutput d =>
        max (0 : ℝ) (min 1 ((n : ℝ) + 1 - ‖outputs‖))) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : M.Atom → Definition73LocalPhaseTimeOutput d) ((n : ℝ) + 1))
    intro outputs nonzero
    change max (0 : ℝ) (min 1 ((n : ℝ) + 1 - ‖outputs‖)) ≠ 0 at nonzero
    by_contra outside
    have bound : ¬ ‖outputs‖ ≤ (n : ℝ) + 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using outside
    exact nonzero (max_eq_left ((min_le_right _ _).trans (by linarith)))
  exact ⟨radialContinuous.mul
    ((continuous_definition73WholeRealDomainCutoff layers tau n).comp (by fun_prop)),
    radialCompact.mul_right⟩

private theorem outputDomainCutoff_tendsto
    {M : RawIncidence} {d : ℕ} (layers : LayerData M)
    (tau : PositiveLayerWidth) (outputs : M.Atom → Definition73LocalPhaseTimeOutput d) :
    Tendsto (fun n => outputDomainCutoff layers tau n outputs) atTop
      (𝓝 (if (fun atom => (outputs atom).2) ∈
        definition73RealAssociatedTimeDomain layers tau then (1 : ℝ) else 0)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge ‖outputs‖
  have radialLimit : Tendsto
      (fun n : ℕ => max (0 : ℝ) (min 1 ((n : ℝ) + 1 - ‖outputs‖))) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have bound : ‖outputs‖ ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  simpa only [outputDomainCutoff, one_mul, Set.indicator_apply, Pi.one_apply] using
    radialLimit.mul (tendsto_definition73WholeRealDomainCutoff layers tau
      (fun atom => (outputs atom).2))

private theorem integral_outputDomainCutoff_tendsto
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    Tendsto (fun n => ∫ outputs, outputDomainCutoff layers tau n outputs
        ∂definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom)
      atTop (𝓝 ((definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom
        ((fun outputs : M.Atom → Definition73LocalPhaseTimeOutput d =>
          fun atom => (outputs atom).2) ⁻¹'
            definition73RealAssociatedTimeDomain layers tau)).toReal)) := by
  by_cases solution : ∃ outputs ∈ definition73FixedBottomPrintedStrictStratum
      hpath presentations bottom,
      definition73FixedBottomPrintedResidual hpath presentations epsilon bottom outputs =
        fun _ : M.Atom => (0, epsilon)
  · obtain ⟨outputs, strict, residual⟩ := solution
    rw [definition73FixedBottomResidualDiracMeasure_eq_dirac_of_residual
      schedule hpath presentations epsilon bottom outputs strict residual]
    have evaluation (n : ℕ) :
        (∫ current, outputDomainCutoff layers tau n current ∂Measure.dirac outputs) =
          outputDomainCutoff layers tau n outputs :=
      integral_dirac' _ outputs
        (outputDomainCutoff_continuous_compact layers tau n).1.stronglyMeasurable
    simp_rw [evaluation]
    rw [Measure.dirac_apply' outputs
      ((measurableSet_definition73RealAssociatedTimeDomain layers tau).preimage (by fun_prop))]
    simpa only [Set.indicator_apply, Set.mem_preimage, Pi.one_apply,
      apply_ite ENNReal.toReal, ENNReal.toReal_one, ENNReal.toReal_zero] using
      outputDomainCutoff_tendsto layers tau outputs
  · rw [definition73FixedBottomResidualDiracMeasure_eq_zero_of_no_residual
      schedule hpath presentations epsilon bottom solution]
    simp only [integral_zero_measure, Measure.coe_zero, Pi.zero_apply, ENNReal.toReal_zero]
    exact tendsto_const_nhds

/-- Original ordinary-volume residual profiles, first at each compact
inner cutoff and then over the entire open D, recover the actual mixed
replay indicator. The conull set precedes every admissible profile. -/
theorem section5AllO_ae_tendsto_residualProfile_openDomain_replay_indicator
    {source target : MoleculeData} {d : ℕ}
    (deletion : AllODeletion source target) (hd : 2 ≤ d)
    (hlowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (schedule : source.incidence.Definition73AtomLinearization) :
    ∀ᵐ initial : Configuration d source.incidence.lineCount ∂volume,
      let bottom := definition73BottomClockOriginMeasurableEquiv
        (((source.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))
        ((definition73BottomEndToNormalizedConfigurationMeasurableEquiv
          deletion.source_wellFormed.lineEndWellFormed labels d).symm initial)
      ∀ profile : (source.incidence.Atom → Definition73LocalPhaseTimeOutput d) → ℝ,
        (∀ residual, 0 ≤ profile residual) → HasCompactSupport profile →
        (∫ residual, profile residual ∂(Measure.pi fun _ : source.incidence.Atom =>
          (volume : Measure (Definition73LocalPhaseTimeOutput d))) = 1) →
        Tendsto (fun n : ℕ => Filter.limUnder atTop (fun scale : ℝ =>
          ∫ outputs,
            (scale ^ Module.finrank ℝ (source.incidence.Atom → Definition73LocalPhaseTimeOutput d) *
              profile (scale • definition73FixedBottomLiteralPrintedResidual
                deletion.source_wellFormed.linePathWellFormed presentations epsilon bottom outputs)) *
              (definition73FixedBottomPrintedFluxProduct
                deletion.source_wellFormed.linePathWellFormed presentations epsilon bottom outputs).toReal *
              (max 0 (min 1 ((n : ℝ) + 1 - ‖outputs‖)) *
                definition73WholeRealDomainCutoff source.layers tau n (fun atom => (outputs atom).2))
            ∂(Measure.pi fun _ : source.incidence.Atom =>
              (volume : Measure (Definition73LocalPhaseTimeOutput d))))) atTop
          (𝓝 (if ∃ reduction : AssociatedTopologicalReduction source epsilon
              (fun time particle =>
                (alexanderModifiedDynamicsRegularRealization hd hepsilon
                  (section5CausalReplayGoverning
                    (deletion.transportNormalizedLineLabeling labels))).trajectory
                    (deletion.definition73PhysicalConfigurationMeasurableEquiv d initial)
                    time (finCongr deletion.lineCount_eq particle)) tau.1,
            reduction.lineParticleEquiv = labels ∧ reduction.absoluteClockAtomTimes ∈
              definition73RealAssociatedTimeDomain source.layers tau then (1 : ℝ) else 0)) := by
  have pullback :=
    (measurePreserving_definition73PhysicalInitialBottom
      deletion.source_wellFormed.lineEndWellFormed labels
      (((source.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).quasiMeasurePreserving.ae
        (ae_tendsto_integral_definition73LiteralResidual_printedFlux_compact
          schedule deletion.source_wellFormed.linePathWellFormed presentations
          (lt_of_lt_of_le (by decide : 0 < 2) hd) hepsilon)
  filter_upwards [pullback,
    deletion.section5AllO_ae_residualDirac_time_mass_eq_replay_indicator
      hd hlowest labels presentations tau hepsilon
      (definition73RealAssociatedTimeDomain source.layers tau) (Subset.refl _)
      schedule (measurableSet_definition73RealAssociatedTimeDomain source.layers tau)]
      with initial approximates mass
  dsimp only
  intro profile nonnegative compactProfile unitMass
  let bottom := definition73BottomClockOriginMeasurableEquiv
    (((source.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))
    ((definition73BottomEndToNormalizedConfigurationMeasurableEquiv
      deletion.source_wellFormed.lineEndWellFormed labels d).symm initial)
  have limits (n : ℕ) := approximates
    (outputDomainCutoff source.layers tau n)
    (outputDomainCutoff_continuous_compact source.layers tau n).1
    (outputDomainCutoff_continuous_compact source.layers tau n).2
    profile nonnegative compactProfile unitMass
  have outer := integral_outputDomainCutoff_tendsto schedule
    deletion.source_wellFormed.linePathWellFormed presentations epsilon source.layers tau bottom
  rw [mass] at outer
  simp only [apply_ite ENNReal.toReal, ENNReal.toReal_one, ENNReal.toReal_zero] at outer
  apply outer.congr
  intro n
  exact (limits n).limUnder_eq.symm

end

end Boltzmann.Molecule.AllODeletion

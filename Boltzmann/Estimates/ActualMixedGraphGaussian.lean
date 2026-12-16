module

public import Boltzmann.Estimates.ActualRegularSelectedFluxGaussian
public import Boltzmann.Molecule.ActualMixedNormalFirstGraph

/-!
# The SAME P9.8 Gaussian bound inside the actual parameter graph

Keep the proved graph after changing to normals/time/partner order, and
consume the original common Gaussian prefactor pointwise inside that graph.
The SAME B controls every complete omitted-clock domain. No source-AE fact
is moved to the unweighted word, and no native kernel/supremum is permuted.
This is the fixed-normal Gaussian majorant needed by the existing Y bound;
actual terminal-coordinate matching, cutoff production and Y application
remain separate, not supplied here as assumed measure identities.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMixedGraphGaussian

open Classical MeasureTheory Section10
open ActualProfileCutTree ActualMixedSelectedSpine ActualMixedSelectedSource
open ActualMixedSelectedTerminalMap ActualTerminalNamedAngularSource
open ActualNormalThreeAngularChart ActualMixedUnweightedTrace
open ActualMixedNormalFirstGraph ActualMixedParameterReader
open ActualMixedParameterGraphMajorant ActualRegularSelectedFluxGaussian
open ActualUnweightedFluxDomination (normalizedUnweightedTracePairing_mono)
open scoped ENNReal BigOperators

noncomputable section

/-- Actual normal-first graph-supported Gaussian domination with ONE
original common B and all its omitted-clock bounds. The supplied Q cutoff
is unchanged; graph support, physical-product and trace measurability are
proved inputs, not new hypotheses. -/
theorem original_real_scale_mixed_graph_gaussian
    (d layers Gamma : ℕ) (dimension : 2 ≤ d)
    (tau : PositiveLayerWidth) (Cv : ℝ) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let A := c * (1 + 8 * (Gamma : ℝ))
    let C := Real.exp (64 * A ^ 3) * c
    let K : ℝ := ((2 * (((10 * d) ^ 2) ^ layers * (10 * d) + 1) + 1 : ℕ) : ℝ)
    let Cstar := max (max 0 Cv + 2) (K + 1)
    let epsilon0 := min (Real.exp (-((Gamma : ℝ) + 2)))
      (Real.exp (-max 3 (max (Real.exp ((2 * A) ^ 3 * (2 * (layers : ℝ)) ^ 2))
        (tau.1 : ℝ)⁻¹)))
    1 ≤ C ∧ 0 ≤ Cstar ∧ 0 < epsilon0 ∧
      ∀ (scales : RealScaleSequence), scales.dimension = d → scales.layers = layers →
        0 < scales.epsilon → scales.epsilon ≤ epsilon0 →
        ∀ (ell : PositiveCumulantLayerIndex scales.layers) (M : LabeledMolecule),
          M.data.layers.bounds.ellLo = 1 → M.data.layers.bounds.ellHi = ell.1 →
          (∀ layer : AtomLayer M.data.layers.bounds,
            ((M.data.layers.linesCrossingAt layer).card : ℝ) ≤ scales.A layer.1) →
          (∀ (layer : AtomLayer M.data.layers.bounds)
            (component : M.data.ExactLayerComponent layer),
            (M.data.exactLayerComponentClusterNumber layer component : ℝ) <
              scales.Lambda layer.1) →
          (∀ (layer : AtomLayer M.data.layers.bounds)
            (cluster : M.data.ExactLayerCluster layer),
            (M.data.exactLayerClusterParticleNumber layer cluster : ℝ) ≤
              scales.Lambda layer.1) →
          (∀ (layer : AtomLayer M.data.layers.bounds)
            (cluster : M.data.ExactLayerCluster layer),
            M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster ≤
              (Gamma : ℤ)) →
          M.data.ExactDefinition320ClauseC M.wellFormed →
          ∀ (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
            (gamma : ℝ), |Real.log scales.epsilon|⁻¹ ≤ gamma → gamma ≤ 1 →
            ∃ B : ℝ, 1 ≤ B ∧
              (∀ omitted : Finset M.data.incidence.Atom,
                ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
                  M.data.layers tau omitted) ≤
                  ENNReal.ofReal (((Real.sqrt gamma)⁻¹ * C * (tau.1 : ℝ)) ^
                    M.data.incidence.atomCount * |Real.log scales.epsilon| ^
                      (Cstar * ((M.definition71Rho : ℝ) + (omitted.card : ℝ))))) ∧
              ∀ (tree : CutTree M.data M.wellFormed) (selection : Selection tree)
                (full : M.data.IsFull)
                (schedule : M.data.incidence.Definition73AtomLinearization),
                ∃ (choices : Choices selection) (orientations : Orientations selection),
                  IncomingWitness selection choices orientations ∧
                  ∀ Q : Definition73AllEdgeRealAssociatedVariables d M.data.incidence → ℝ≥0∞,
                    Measurable Q →
                    (∀ state, Q state ≠ 0 → ∀ edge : M.data.incidence.Edge,
                      ‖(state.1 edge).2‖ ≤ |Real.log scales.epsilon| ^ Cv) →
                    ENNReal.ofReal (definition73AssociatedEpsilonFactor
                        d M.data.incidence scales.epsilon) *
                      (∫⁻ state, Q state * ENNReal.ofReal (Real.exp (-2 * gamma *
                          ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2))
                        ∂schedule.definition73ScheduledRegularJointMeasure
                          presentations scales.epsilon) ≤
                      ∫⁻ omega, ∫⁻ time, ∫⁻ velocity,
                        normalizedUnweightedTracePairing selection choices full
                          d scales.epsilon ((terminalCoordinates selection d).symm
                            (fun terminal => (time terminal, (omega terminal, velocity terminal))))
                          (fun obs =>
                            if (parameterProjection selection d
                                ((terminalCoordinates selection d).symm
                                  (fun terminal => (time terminal, (omega terminal, velocity terminal)))),
                                obs.2) ∈
                              readbackGraph selection choices orientations full d scales.epsilon
                                presentations
                            then ENNReal.ofReal B * Q obs.2 *
                              ENNReal.ofReal (Real.exp (-gamma *
                                ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖(obs.2.1 edge).2‖ ^ 2))
                            else 0)
                        ∂Measure.pi (fun _ : ↥(selectedTerminalComponents selection) =>
                          (volume : Measure (Velocity d)))
                        ∂Measure.pi (fun _ : ↥(selectedTerminalComponents selection) =>
                          (volume : Measure ℝ))
                        ∂Measure.pi (fun _ : ↥(selectedTerminalComponents selection) =>
                          HardSphere.collisionSphereMeasure d) := by
  have original := original_real_scale_regular_selected_flux_gaussian
    d layers Gamma dimension tau Cv
  dsimp only at original ⊢
  obtain ⟨constantOne, exponentNonnegative, epsilonPositive, prefactors⟩ := original
  refine ⟨constantOne, exponentNonnegative, epsilonPositive, ?_⟩
  intro scales dimensionEq layersEq positive small ell M lowest highest crossings
    componentClusters clusterParticles clusterRecollisions clauseC presentations gamma
    gammaLower gammaUpper
  obtain ⟨B, bOne, pointwise, clockBound⟩ :=
    prefactors scales dimensionEq layersEq positive small ell M lowest highest
      crossings componentClusters clusterParticles clusterRecollisions clauseC
      presentations gamma gammaLower gammaUpper
  refine ⟨B, bOne, clockBound, ?_⟩
  intro tree selection full schedule
  obtain ⟨choices, orientations, incoming, sourceBound⟩ :=
    exists_original_le_normal_first_physicalFlux_graph selection full schedule presentations
  refine ⟨choices, orientations, incoming, ?_⟩
  intro Q hQ cutoff
  let Raw := Definition73AllEdgeRealAssociatedVariables d M.data.incidence
  let energy : Raw → ℝ := fun state =>
    ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2
  let weighted : Raw → ℝ≥0∞ := fun state =>
    Q state * ENNReal.ofReal (Real.exp (-2 * gamma * energy state))
  let upper : Raw → ℝ≥0∞ := fun state =>
    ENNReal.ofReal B * Q state * ENNReal.ofReal (Real.exp (-gamma * energy state))
  let graph := readbackGraph selection choices orientations full d scales.epsilon presentations
  let physical : Raw → ℝ≥0∞ := fun state =>
    ∏ atom ∈ selectedOriginalAtoms selection, definition73IncomingFlux scales.epsilon
      (state.2 atom, (presentations atom).incomingPhasePair state.1)
  have hEnergy : Measurable energy := by
    change Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d
      M.data.incidence =>
        ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)
    apply Finset.measurable_sum
    intro edge _
    fun_prop
  have hWeighted : Measurable weighted := hQ.mul
    (ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul hEnergy)))
  have pointwiseMajorant (parameter : Parameters selection d) (state : Raw) :
      physical state * (if (parameter, state) ∈ graph then weighted state else 0) ≤
        if (parameter, state) ∈ graph then upper state else 0 := by
    by_cases member : (parameter, state) ∈ graph
    · rw [ite_eq_left member, ite_eq_left member]
      by_cases vanishes : Q state = 0
      · simp only [weighted, upper, vanishes, zero_mul, mul_zero, le_refl]
      · have bound : physical state *
            ENNReal.ofReal (Real.exp (-2 * gamma * energy state)) ≤
              ENNReal.ofReal B * ENNReal.ofReal (Real.exp (-gamma * energy state)) :=
          pointwise state member.1 (cutoff state vanishes) (selectedOriginalAtoms selection)
        calc
          physical state * weighted state =
              (physical state * ENNReal.ofReal (Real.exp (-2 * gamma * energy state))) *
                Q state := by dsimp only [weighted]; ac_rfl
          _ ≤ (ENNReal.ofReal B * ENNReal.ofReal (Real.exp (-gamma * energy state))) *
              Q state := mul_le_mul' bound le_rfl
          _ = upper state := by dsimp only [upper]; ac_rfl
    · simp only [ite_eq_right member, mul_zero, le_refl]
  have bound := sourceBound d (by omega) scales.epsilon positive weighted hWeighted
  apply bound.trans
  apply lintegral_mono
  intro omega
  apply lintegral_mono
  intro time
  apply lintegral_mono
  intro velocity
  let theta := (terminalCoordinates selection d).symm
    (fun terminal => (time terminal, (omega terminal, velocity terminal)))
  exact normalizedUnweightedTracePairing_mono selection d scales.epsilon full choices theta
    (fun obs => physical obs.2 *
      if (parameterProjection selection d theta, obs.2) ∈ graph then weighted obs.2 else 0)
    (fun obs =>
      if (parameterProjection selection d theta, obs.2) ∈ graph then upper obs.2 else 0)
    (fun obs => pointwiseMajorant (parameterProjection selection d theta) obs.2)

end

end Boltzmann.Molecule.ActualMixedGraphGaussian

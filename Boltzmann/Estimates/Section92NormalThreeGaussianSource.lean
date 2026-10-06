module

public import Boltzmann.Estimates.Section92FamilyRetainedGaussian
public import Boltzmann.Molecule.ActualMixedNormalFirstGraph

/-!
# The same two-family B and Gaussian with all selected normals fixed first

Consume the proved actual common-prefactor factory and the existing joint
bare-word measurability/Tonelli backend. One B controls the original source
and every projected-clock domain. The proved original-contact/selected-parameter graph is retained.
All independent selected normals are outside the selected signed clocks and partner velocities; the complete
positive Gaussian, Q, original epsilon factor and dependent kept word remain.

This supplies the actual weight input for (9.74)/(9.75) on the existing
mixed Selection skeleton. Its geometric coverage and fixed-tau threshold
are unchanged. No Y-domain volume, full legal-word source or uniform I1 rate
is asserted, and no weighted-source AE assertion is transferred to a bare
word or fixed-normal fiber.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92NormalThreeGaussianSource

open Classical MeasureTheory Boltzmann.Molecule
open ActualProfileCutTree ActualMixedSelectedSpine ActualMixedSelectedSource
open ActualMixedSelectedTerminalMap ActualNormalThreeAngularChart
open ActualTerminalNamedAngularSource ActualMixedUnweightedTrace
open ActualMixedNormalFirstGraph ActualMixedParameterGraphMajorant ActualMixedParameterReader
open ActualUnweightedFluxDomination
open scoped ENNReal BigOperators

noncomputable section

/-- The SAME family prefactor controls the complete original Gaussian
source in the joint normal/time/partner order and every omitted-clock domain.
The witnesses and B precede Q; no abstract remainder estimate is a premise. -/
theorem naturalFamily_fixedWidth_normal_first_gaussian
    (d layers Gamma : ℕ) (dimension : 2 ≤ d)
    (tau : PositiveLayerWidth) (Cv : ℝ) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let A := c * (1 + 8 * (Gamma : ℝ))
    let C := Real.exp (64 * A ^ 3) * c
    let K : ℝ := ((2 * (((10 * d) ^ 2) ^ layers * (10 * d)) + 3 : ℕ) : ℝ)
    let Cstar := max (max 0 Cv + 2) (K + 1)
    let epsilon0 := Real.exp (-max ((Gamma : ℝ) + 2)
      (max 3 (max (Real.exp ((2 * A) ^ 3 * (2 * (layers : ℝ)) ^ 2))
        (tau.1 : ℝ)⁻¹)))
    1 ≤ C ∧ 0 ≤ Cstar ∧ 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters), parameters.scaleDimension = d →
        parameters.L = layers → parameters.Gamma = Gamma →
        parameters.epsilon ≤ epsilon0 →
        ∀ (ell : PositiveCumulantLayerIndex parameters.L) (source : InitialGainMolecule),
          (source.ExactIsFRepresentative (parameters.fParameters ell) ∨
            source.ExactIsFErrorRepresentativeBounded (parameters.fParameters ell)) →
          ∀ (presentations : source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
            (gamma : ℝ), |Real.log parameters.epsilon|⁻¹ ≤ gamma → gamma ≤ 1 →
            ∃ B : ℝ, 1 ≤ B ∧
              (∀ omitted : Finset source.molecule.data.incidence.Atom,
                ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
                  source.molecule.data.layers tau omitted) ≤
                  ENNReal.ofReal (((Real.sqrt gamma)⁻¹ * C * (tau.1 : ℝ)) ^
                    source.molecule.data.incidence.atomCount * |Real.log parameters.epsilon| ^
                      (Cstar * ((source.definition71Rho : ℝ) + (omitted.card : ℝ))))) ∧
              ∀ (tree : CutTree source.molecule.data source.molecule.wellFormed)
                (selection : Selection tree) (full : source.molecule.data.IsFull)
                (schedule : source.molecule.data.incidence.Definition73AtomLinearization),
                ∃ (choices : Choices selection) (orientations : Orientations selection),
                  IncomingWitness selection choices orientations ∧
                  ∀ Q : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞,
                    Measurable Q →
                    (∀ state, Q state ≠ 0 → ∀ edge : source.molecule.data.incidence.Edge,
                      ‖(state.1 edge).2‖ ≤ |Real.log parameters.epsilon| ^ Cv) →
                    ENNReal.ofReal (definition73AssociatedEpsilonFactor
                        d source.molecule.data.incidence parameters.epsilon) *
                      (∫⁻ state, Q state * ENNReal.ofReal (Real.exp (-2 * gamma *
                          ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2))
                        ∂schedule.definition73ScheduledRegularJointMeasure
                          presentations parameters.epsilon) ≤
                      ∫⁻ omega, ∫⁻ time, ∫⁻ velocity,
                        normalizedUnweightedTracePairing selection choices full d parameters.epsilon
                          ((terminalCoordinates selection d).symm
                            (fun terminal => (time terminal, (omega terminal, velocity terminal))))
                          (fun obs =>
                            if (parameterProjection selection d
                                ((terminalCoordinates selection d).symm
                                  (fun terminal => (time terminal, (omega terminal, velocity terminal)))),
                                obs.2) ∈ readbackGraph selection choices orientations full
                                  d parameters.epsilon presentations
                            then ENNReal.ofReal B * Q obs.2 *
                              ENNReal.ofReal (Real.exp (-gamma *
                                ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges,
                                  ‖(obs.2.1 edge).2‖ ^ 2))
                            else 0)
                        ∂Measure.pi (fun _ : ↥(selectedTerminalComponents selection) =>
                          (volume : Measure (Velocity d)))
                      ∂Measure.pi (fun _ : ↥(selectedTerminalComponents selection) =>
                        (volume : Measure ℝ))
                    ∂Measure.pi (fun _ : ↥(selectedTerminalComponents selection) =>
                      HardSphere.collisionSphereMeasure d) := by
  have factory := Section92FamilyRetainedGaussian.naturalFamily_fixedWidth_regular_selected_flux_gaussian
    d layers Gamma dimension tau Cv
  dsimp only at factory ⊢
  obtain ⟨constantOne, exponentNonnegative, epsilonPositive, prefactors⟩ := factory
  refine ⟨constantOne, exponentNonnegative, epsilonPositive, ?_⟩
  intro parameters dimensionEq layersEq gammaEq small ell source member presentations gamma
    gammaLower gammaUpper
  obtain ⟨B, bOne, pointwise, clocks⟩ :=
    prefactors parameters dimensionEq layersEq gammaEq small ell source member presentations
      gamma gammaLower gammaUpper
  refine ⟨B, bOne, clocks, ?_⟩
  intro tree selection full schedule
  obtain ⟨choices, orientations, incoming, sourceBound⟩ :=
    exists_original_le_normal_first_physicalFlux_graph selection full schedule presentations
  refine ⟨choices, orientations, incoming, ?_⟩
  intro Q hQ cutoff
  let Raw := Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence
  let energy : Raw → ℝ := fun state =>
    ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2
  let weighted : Raw → ℝ≥0∞ := fun state =>
    Q state * ENNReal.ofReal (Real.exp (-2 * gamma * energy state))
  let physical : Raw → ℝ≥0∞ := fun state =>
    ∏ atom ∈ selectedOriginalAtoms selection, definition73IncomingFlux parameters.epsilon
      (state.2 atom, (presentations atom).incomingPhasePair state.1)
  let upper : Raw → ℝ≥0∞ := fun state =>
    ENNReal.ofReal B * Q state * ENNReal.ofReal (Real.exp (-gamma * energy state))
  let graph := readbackGraph selection choices orientations full d parameters.epsilon presentations
  have hEnergy : Measurable energy := by
    change Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d
      source.molecule.data.incidence =>
      ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)
    apply Finset.measurable_sum
    intro edge _
    fun_prop
  have hWeighted : Measurable weighted := hQ.mul
    (ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul hEnergy)))
  have bound := sourceBound d (by omega) parameters.epsilon parameters.epsilon_positive
    weighted hWeighted
  apply bound.trans
  apply lintegral_mono
  intro omega
  apply lintegral_mono
  intro time
  apply lintegral_mono
  intro velocity
  let theta := (terminalCoordinates selection d).symm
    (fun terminal => (time terminal, (omega terminal, velocity terminal)))
  apply normalizedUnweightedTracePairing_mono selection d parameters.epsilon full choices theta
  intro obs
  change physical obs.2 * (if (parameterProjection selection d theta, obs.2) ∈ graph
      then weighted obs.2 else 0) ≤
    if (parameterProjection selection d theta, obs.2) ∈ graph then upper obs.2 else 0
  by_cases belongs : (parameterProjection selection d theta, obs.2) ∈ graph
  · rw [ite_eq_left belongs, ite_eq_left belongs]
    by_cases vanishes : Q obs.2 = 0
    · simp only [weighted, upper, vanishes, zero_mul, mul_zero, le_refl]
    · have scalar : physical obs.2 *
          ENNReal.ofReal (Real.exp (-2 * gamma * energy obs.2)) ≤
            ENNReal.ofReal B * ENNReal.ofReal (Real.exp (-gamma * energy obs.2)) :=
        pointwise obs.2 belongs.1 (cutoff obs.2 vanishes) (selectedOriginalAtoms selection)
      calc
        physical obs.2 * weighted obs.2 =
            (physical obs.2 * ENNReal.ofReal (Real.exp (-2 * gamma * energy obs.2))) *
              Q obs.2 := by dsimp only [weighted]; ac_rfl
        _ ≤ (ENNReal.ofReal B * ENNReal.ofReal (Real.exp (-gamma * energy obs.2))) *
            Q obs.2 := mul_le_mul' scalar le_rfl
        _ = upper obs.2 := by dsimp only [upper]; ac_rfl
  · simp only [ite_eq_right belongs, mul_zero, le_refl]

end

end Boltzmann.Estimates.Section92NormalThreeGaussianSource

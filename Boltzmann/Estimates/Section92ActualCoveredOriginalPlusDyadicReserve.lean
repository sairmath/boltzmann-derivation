module

public import Boltzmann.Estimates.Section92OriginalPlusDeltaPayment
public import Boltzmann.Estimates.Prop97QualifiedInterface

/-!
# Dyadic original-end Gaussian reserve on the actual capped PLUS source

The actual qualified source's original PLUS integral, truncated to the
literal velocity cap `|log epsilon|^Cv` on every edge, is decomposed over
the original end-radius dyadic shells. The SAME two-family `B` pays every
omitted projected clock domain once, and each shell remainder is the
complete radius-localized mixed word carrying the paper's inverse-Gaussian
compensation, ready for the per-shell word payment. Both the literal shell
sum and its `dyadicGaussianConstant`-times-supremum form are retained.

This consumes main's
`naturalFamily_delta_payment_originalPlus_dyadic_clock_volume` at the
actual qualified input with the cap event supplying the cutoff; the two
dropped clock modules are not republished. The velocity tail outside the
cap, the payment of each shell remainder and the (9.75) fold are separate
obligations. No Covered before-structure, word rate or full integral rate
is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualCoveredOriginalPlusDyadicReserve

open Classical MeasureTheory Boltzmann.Molecule
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualMixedSelectedSpine ActualMixedSelectedSource
open ActualMixedSelectedTerminalMap ActualNormalThreeAngularChart
open ActualTerminalNamedAngularSource ActualMixedUnweightedTrace
open ActualMixedParameterReader ActualMixedParameterGraphMajorant
open ActualMixedGraphClockDomain ActualProjectedClockDomain
open ActualMixedGraphVolumeSupremum ActualMixedCommonScalar
open Section92PlusMagnitudeCompatibility
open ActualEndDyadicGaussian ActualEndDyadicSupremum
open ActualWholeEndEnergyBalance ActualRegularLocalEnergy
open Boltzmann.HardSphere.Proposition97Qualified
open scoped ENNReal BigOperators Pointwise

noncomputable section

/-- The literal velocity cap on the all-edge chart. -/
private def velocityCapAllEdge {source : InitialGainMolecule} {d : ℕ} (Cv epsilon : ℝ) :
    Set (Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :=
  {state | ∀ edge : source.molecule.data.incidence.Edge,
    ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv}

private theorem measurableSet_velocityCapAllEdge {source : InitialGainMolecule} {d : ℕ}
    (Cv epsilon : ℝ) :
    MeasurableSet (velocityCapAllEdge (source := source) (d := d) Cv epsilon) := by
  simp only [velocityCapAllEdge, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro edge
  exact measurableSet_le
    ((measurable_snd.comp ((measurable_pi_apply edge).comp measurable_fst)).norm)
      measurable_const

/-- The same cap read on the full real chart through the all-edge
measurable equivalence. -/
private def velocityCapEvent {source : InitialGainMolecule} {d : ℕ}
    (full : source.molecule.data.IsFull) (Cv epsilon : ℝ) :
    Set (Definition73RealAssociatedVariables d source.molecule.data.incidence) :=
  (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full) ⁻¹'
    velocityCapAllEdge (source := source) (d := d) Cv epsilon

private theorem measurableSet_velocityCapEvent {source : InitialGainMolecule} {d : ℕ}
    (full : source.molecule.data.IsFull) (Cv epsilon : ℝ) :
    MeasurableSet (velocityCapEvent (source := source) (d := d) full Cv epsilon) :=
  (measurableSet_velocityCapAllEdge Cv epsilon).preimage
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).measurable

/-- **The dyadic original-end Gaussian reserve.** One epsilon threshold is
chosen before all parameters, sources and physical times. The actual
qualified source keeps its literal member disjunction, and the SAME `B`
pays every omitted clock domain at the fixed numerical width `Delta`. The
velocity-capped original PLUS integral is bounded by the dyadic end-radius
shell sum of the complete compensated remainders, and by the
`dyadicGaussianConstant` power times their Gaussian-weighted supremum. -/
theorem exists_actual_original_plus_dyadic_end_reserve
    (d layers Gamma : ℕ) (Delta : PositiveLayerWidth) (Cv gamma : ℝ)
    (dimension : 2 ≤ d) (gammaPositive : 0 < gamma) (gammaUpper : gamma ≤ 1) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let A := c * (1 + 8 * (Gamma : ℝ))
    let C := Real.exp (64 * A ^ 3) * c
    let K : ℝ := ((2 * (((10 * d) ^ 2) ^ layers * (10 * d)) + 3 : ℕ) : ℝ)
    let Cstar := max (max 0 Cv + 2) (K + 1)
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (p : Proposition325Parameters), p.scaleDimension = d →
        p.L = layers → p.Gamma = Gamma → p.epsilon ≤ epsilon0 →
      ∀ (source : InitialGainMolecule) (family : Boltzmann.HardSphere.Proposition97Blueprint.Family)
        (input : QualifiedSourceInput source family d p.epsilon)
        (capLayer : PositiveCumulantLayerIndex p.L),
      (source.ExactIsFRepresentative (p.fParameters capLayer) ∨
        source.ExactIsFErrorRepresentativeBounded (p.fParameters capLayer)) →
      ∃ B : ℝ, 1 ≤ B ∧
        (∀ (tau : PositiveLayerWidth), tau.1 ≤ Delta.1 →
          ∀ omitted : Finset source.molecule.data.incidence.Atom,
            ENNReal.ofReal B * volume (projectedDomain
              source.molecule.data.layers tau omitted) ≤
              ENNReal.ofReal (((Real.sqrt gamma)⁻¹ * C * (Delta.1 : ℝ)) ^
                source.molecule.data.incidence.atomCount * |Real.log p.epsilon| ^
                  (Cstar * ((source.definition71Rho : ℝ) + (omitted.card : ℝ))))) ∧
        ∀ (tau : PositiveLayerWidth), tau.1 ≤ Delta.1 →
        ∀ (tree : CutTree source.molecule.data source.molecule.wellFormed)
          (selection : Selection tree)
          (schedule : source.molecule.data.incidence.Definition73AtomLinearization),
          ∃ (choices : Choices selection) (orientations : Orientations selection),
            IncomingWitness selection choices orientations ∧
            ∀ (_shapes : ∀ terminal : TerminalComponent tree,
                terminal ∉ selectedTerminalComponents selection →
                (terminalData tree terminal).incidence.PieceIsElementary Finset.univ Finset.univ ∨
                  (terminalData tree terminal).incidence.atomCount = 0)
              (initialLinks : AdmissibleInitialLinkFactor (d := d)
                source.molecule.wellFormed input.labels p.epsilon),
              let originalQ := (velocityCapEvent input.full Cv p.epsilon).indicator (fun state =>
                ENNReal.ofReal (source.gain.factor d p.epsilon) * ENNReal.ofReal
                  (definition73RealTimeZeroExtension
                    (definition73FullProofPlusMagnitudeInput input.full input.lowest input.labels
                      tau input.fA initialLinks) state))
              let allEdgeQ := fun raw : Definition73AllEdgeRealAssociatedVariables d
                  source.molecule.data.incidence =>
                originalQ ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
                  input.full).symm raw)
              let selected := selectedTerminalComponents selection
              let J := fun (n : ↥source.molecule.data.incidence.endEdges → ℕ)
                  (omega : ↥selected → HardSphere.CollisionNormal d)
                  (time : ↥selected → ℝ) (velocity : ↥selected → Velocity d) =>
                let theta := (terminalCoordinates selection d).symm
                  (fun terminal => (time terminal, (omega terminal, velocity terminal)))
                normalizedUnweightedTracePairing selection choices input.full d p.epsilon theta
                  (fun obs => if (parameterProjection selection d theta, obs.2) ∈
                      readbackGraph selection choices orientations input.full d p.epsilon
                        input.presentations
                    then ({state : Definition73AllEdgeRealAssociatedVariables d
                        source.molecule.data.incidence |
                        ∀ edge : ↥source.molecule.data.incidence.endEdges,
                          ‖(state.1 edge.val).2‖ ≤ (2 : ℝ) ^ n edge}).indicator
                      (fun state => allEdgeQ state * ENNReal.ofReal (Real.exp (2 * gamma *
                        ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges,
                          ‖(state.1 edge).2‖ ^ 2))) obs.2 else 0)
              let clockBound := ENNReal.ofReal
                (((Real.sqrt gamma)⁻¹ * C * (Delta.1 : ℝ)) ^
                  source.molecule.data.incidence.atomCount *
                    |Real.log p.epsilon| ^ (Cstar * ((source.definition71Rho : ℝ) +
                      ((Finset.univ \ selectedOriginalAtoms selection).card : ℝ))))
              let Ybound := fun n : ↥source.molecule.data.incidence.endEdges → ℕ => ENNReal.ofReal
                (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^
                  source.molecule.data.incidence.atomCount *
                    |Real.log p.epsilon| ^
                      ((1 + 8 * (d : ℝ) * max 0 Cv) * ((Finset.univ \ selected).card : ℝ)) *
                    ∏ edge : ↥source.molecule.data.incidence.endEdges, ((2 : ℝ) ^ n edge) ^ d)
              let remainder := fun n : ↥source.molecule.data.incidence.endEdges → ℕ =>
                ∫⁻ omega, Ybound n * clockBound * (⨆ time, ⨆ velocity, J n omega time velocity)
                  ∂Measure.pi (fun _ : ↥selected => HardSphere.collisionSphereMeasure d)
              (schedule.definition73FullRegularAssociatedLIntegral input.full
                source.molecule.wellFormed.linePathWellFormed input.presentations p.epsilon
                  originalQ ≤
                ∑' n : ↥source.molecule.data.incidence.endEdges → ℕ,
                  (∏ edge : ↥source.molecule.data.incidence.endEdges, ENNReal.ofReal
                    (Real.exp (-(gamma / 8) * ((2 : ℝ) ^ n edge) ^ 2))) * remainder n) ∧
              (schedule.definition73FullRegularAssociatedLIntegral input.full
                source.molecule.wellFormed.linePathWellFormed input.presentations p.epsilon
                  originalQ ≤
                dyadicGaussianConstant gamma ^ source.molecule.data.incidence.endEdges.card *
                  ⨆ n : ↥source.molecule.data.incidence.endEdges → ℕ,
                    (∏ edge : ↥source.molecule.data.incidence.endEdges, ENNReal.ofReal
                      (Real.exp (-(gamma / 16) * ((2 : ℝ) ^ n edge) ^ 2))) * remainder n) := by
  intro c A C K Cstar
  have factory := Section92OriginalPlusDeltaPayment.naturalFamily_delta_payment_originalPlus_dyadic_clock_volume
    d layers Gamma dimension Delta Cv
  dsimp only at factory
  obtain ⟨constantOne, exponentNonnegative, epsilonPositive, original⟩ := factory
  refine ⟨min _ (Real.exp (-gamma⁻¹)), lt_min epsilonPositive (Real.exp_pos _), ?_⟩
  intro p dimensionEq layersEq GammaEq small source family input capLayer member
  have logSmall := Real.log_le_log p.epsilon_positive (small.trans (min_le_right _ _))
  rw [Real.log_exp] at logSmall
  have gammaInvLog : gamma⁻¹ ≤ |Real.log p.epsilon| := by
    calc
      gamma⁻¹ ≤ -Real.log p.epsilon := by linarith
      _ ≤ _ := neg_le_abs _
  have gammaLower : |Real.log p.epsilon|⁻¹ ≤ gamma :=
    inv_le_of_inv_le₀ gammaPositive gammaInvLog
  obtain ⟨B, bOne, clocks, dyadic⟩ := original p dimensionEq layersEq GammaEq
    (small.trans (min_le_left _ _)) capLayer source member input.presentations gamma
      gammaLower gammaUpper
  refine ⟨B, bOne, ?_, ?_⟩
  · intro tau widthBound omitted
    exact clocks tau widthBound omitted
  · intro tau widthBound tree selection schedule
    obtain ⟨choices, orientations, incoming, bound⟩ := dyadic tau widthBound tree selection
      input.full schedule
    refine ⟨choices, orientations, incoming, ?_⟩
    intro shapes initialLinks originalQ allEdgeQ selected J clockBound Ybound remainder
    have cutoff : ∀ state, allEdgeQ state ≠ 0 →
        ∀ edge : source.molecule.data.incidence.Edge,
          ‖(state.1 edge).2‖ ≤ |Real.log p.epsilon| ^ Cv := by
      intro state nonzero edge
      have mem : (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm
          state ∈ velocityCapEvent input.full Cv p.epsilon :=
        Set.mem_of_indicator_ne_zero nonzero
      simp only [velocityCapEvent, velocityCapAllEdge, Set.mem_preimage,
        MeasurableEquiv.apply_symm_apply, Set.mem_ofPred_eq] at mem
      exact mem edge
    exact bound shapes input.lowest input.labels input.fA initialLinks
      (velocityCapEvent input.full Cv p.epsilon)
      (measurableSet_velocityCapEvent input.full Cv p.epsilon) cutoff

end
end Boltzmann.Estimates.Section92ActualCoveredOriginalPlusDyadicReserve

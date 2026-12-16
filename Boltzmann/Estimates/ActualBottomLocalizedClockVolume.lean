module

public import Boltzmann.Estimates.ActualLiteralCapEvent
public import Boltzmann.Estimates.ActualMixedLiteralDyadicClockVolume

/-!
# The actual bottom-localized literal source has the SAME clock-volume bound

Replace C852's pointwise ALL-raw edge cutoff by the actual localized
original-bottom energy bound. C2468 inserts the measurable all-edge cap
without changing the original source integral. Inside the retained word,
the existing readback graph itself gives original regular contact, so
C2467 proves original/capped test equality POINTWISE on that graph.

Thus both resulting estimates contain the original complete J, not a new
capped remainder. No original-source AE statement is transferred to an
unweighted native kernel. Constants, the common B factory, choices before
literal data, clocks, end radii, compensation, empty components and the
unselected-terminal hypotheses remain exactly those of C852. Constructing
the physical localization or its tails and P9.7 classification is separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualBottomLocalizedClockVolume

open Classical MeasureTheory Section10
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualMixedSelectedSpine ActualMixedSelectedSource ActualMixedSelectedTerminalMap
open ActualMixedParameterReader ActualMixedParameterGraphMajorant
open ActualTerminalNamedAngularSource ActualMixedUnweightedTrace
open ActualProjectedClockDomain ActualEndDyadicGaussian ActualEndDyadicSupremum
open ActualOriginalEdgeEnergy ActualLiteralCapEvent
open scoped ENNReal BigOperators

noncomputable section

private theorem cap_indicator_eq_of_regularContact
    {d : ℕ} (M : RawIncidence) (full : M.IsFull)
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (event : Set (Definition73RealAssociatedVariables d M))
    (Q : Definition73RealAssociatedVariables d M → ℝ≥0∞)
    (L : ℝ) (nonnegative : 0 ≤ L)
    (bottomBound : ∀ state : Definition73AllEdgeRealAssociatedVariables d M,
      event.indicator Q
          ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).symm state) ≠ 0 →
        (∑ bottom ∈ M.bottomEndEdges, ‖(state.1 bottom).2‖ ^ 2) ≤ L ^ 2)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (regular : ∀ atom : M.Atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    (event ∩ fullAllEdgeVelocityCap full d L).indicator Q
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).symm state) =
      event.indicator Q
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).symm state) := by
  let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
  change (event ∩ fullAllEdgeVelocityCap full d L).indicator Q (chart.symm state) =
    event.indicator Q (chart.symm state)
  by_cases member : chart.symm state ∈ event
  · by_cases inside : chart.symm state ∈ fullAllEdgeVelocityCap full d L
    · simp only [Set.indicator_of_mem member,
        Set.indicator_of_mem (show chart.symm state ∈
          event ∩ fullAllEdgeVelocityCap full d L from ⟨member, inside⟩)]
    · have zero : event.indicator Q (chart.symm state) = 0 := by
        by_contra nonzero
        have cap := original_edge_velocity_le_of_regularContact M schedule hpath
          presentations epsilon state regular L nonnegative (bottomBound state nonzero)
        apply inside
        change ∀ edge : M.Edge, ‖((chart (chart.symm state)).1 edge).2‖ ≤ L
        simpa only [chart.apply_symm_apply] using cap
      have outside : chart.symm state ∉ event ∩ fullAllEdgeVelocityCap full d L :=
        fun h => inside h.2
      rw [Set.indicator_of_notMem outside, zero]
  · have outside : chart.symm state ∉ event ∩ fullAllEdgeVelocityCap full d L :=
      fun h => member h.1
    simp only [Set.indicator_of_notMem outside, Set.indicator_of_notMem member]

/-- The same actual source and same complete unweighted J satisfy the
C852 dyadic-sum and dyadic-supremum bounds from localized original bottom
energy. The all-raw cutoff is derived on the capped input, then removed
pointwise INSIDE the graph using its original regular-contact conjunct. -/
theorem original_real_scale_bottom_localized_dyadic_clock_volume_bound
    (d layers Gamma : ℕ) (dimension : 2 ≤ d)
    (tau : PositiveLayerWidth) (Cv : ℝ) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let A := c * (1 + 8 * (Gamma : ℝ))
    let C := Real.exp (64 * A ^ 3) * c
    let K : ℝ := ((2 * (((10 * d) ^ 2) ^ layers * (10 * d) + 1) + 1 : ℕ) : ℝ)
    let Cstar := max (max 0 Cv + 2) (K + 1)
    let epsilon0 := min
      (min (Real.exp (-((Gamma : ℝ) + 2)))
        (Real.exp (-max 3 (max (Real.exp ((2 * A) ^ 3 * (2 * (layers : ℝ)) ^ 2))
          (tau.1 : ℝ)⁻¹))))
      (Real.exp (-max 3 ((6 * Real.exp (2 * Real.pi)) ^ (9 * d))))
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
                ENNReal.ofReal B * volume (projectedDomain M.data.layers tau omitted) ≤
                  ENNReal.ofReal (((Real.sqrt gamma)⁻¹ * C * (tau.1 : ℝ)) ^
                    M.data.incidence.atomCount * |Real.log scales.epsilon| ^
                      (Cstar * ((M.definition71Rho : ℝ) + (omitted.card : ℝ))))) ∧
              ∀ (tree : CutTree M.data M.wellFormed) (selection : Selection tree)
                (full : M.data.IsFull)
                (schedule : M.data.incidence.Definition73AtomLinearization),
                ∃ (choices : Choices selection) (orientations : Orientations selection),
                  IncomingWitness selection choices orientations ∧
                  ∀ (_shapes : ∀ terminal : TerminalComponent tree,
                      terminal ∉ selectedTerminalComponents selection →
                      (terminalData tree terminal).incidence.PieceIsElementary Finset.univ Finset.univ ∨
                        (terminalData tree terminal).incidence.atomCount = 0),
                    ∀ (lowestPositive : 1 ≤ M.data.layers.bounds.ellLo)
                      (labels : NormalizedLineLabeling M.data.incidence)
                      (fA : ApproximateOneParticleDensity d)
                      (initialLinks : AdmissibleInitialLinkFactor
                        (d := d) M.wellFormed labels scales.epsilon)
                      (event : Set (Definition73RealAssociatedVariables d M.data.incidence)),
                      MeasurableSet event →
                      let originalQ := event.indicator (fun input => ENNReal.ofReal
                        (definition73RealTimeZeroExtension
                          (definition73FullLiteralEquation78Input full lowestPositive
                            labels tau fA initialLinks) input))
                      let allEdgeQ := fun raw :
                          Definition73AllEdgeRealAssociatedVariables d M.data.incidence =>
                        originalQ
                          ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).symm raw)
                      (∀ state, allEdgeQ state ≠ 0 →
                        (∑ bottom ∈ M.data.incidence.bottomEndEdges,
                          ‖(state.1 bottom).2‖ ^ 2) ≤ (|Real.log scales.epsilon| ^ Cv) ^ 2) →
                      let selected := selectedTerminalComponents selection
                      let J := fun (n : ↥M.data.incidence.endEdges → ℕ)
                          (omega : ↥selected → HardSphere.CollisionNormal d)
                          (time : ↥selected → ℝ) (velocity : ↥selected → Velocity d) =>
                        let theta := (terminalCoordinates selection d).symm
                          (fun terminal => (time terminal, (omega terminal, velocity terminal)))
                        normalizedUnweightedTracePairing selection choices full d scales.epsilon theta
                          (fun obs => if (parameterProjection selection d theta, obs.2) ∈
                            readbackGraph selection choices orientations full d scales.epsilon presentations
                            then ({state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence |
                              ∀ edge : ↥M.data.incidence.endEdges,
                                ‖(state.1 edge.val).2‖ ≤ (2 : ℝ) ^ n edge}).indicator
                              (fun state => allEdgeQ state * ENNReal.ofReal
                                (Real.exp (2 * gamma * ∑ edge ∈ M.data.incidence.bottomEndEdges,
                                  ‖(state.1 edge).2‖ ^ 2))) obs.2 else 0)
                      let clockBound := ENNReal.ofReal
                        (((Real.sqrt gamma)⁻¹ * C * (tau.1 : ℝ)) ^ M.data.incidence.atomCount *
                          |Real.log scales.epsilon| ^ (Cstar * ((M.definition71Rho : ℝ) +
                            ((Finset.univ \ selectedOriginalAtoms selection).card : ℝ))))
                      let Ybound := fun n : ↥M.data.incidence.endEdges → ℕ => ENNReal.ofReal
                        (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^ M.data.incidence.atomCount *
                          |Real.log scales.epsilon| ^
                            ((1 + 8 * (d : ℝ) * max 0 Cv) * ((Finset.univ \ selected).card : ℝ)) *
                          ∏ edge : ↥M.data.incidence.endEdges, ((2 : ℝ) ^ n edge) ^ d)
                      let remainder := fun n : ↥M.data.incidence.endEdges → ℕ =>
                        ∫⁻ omega, Ybound n * clockBound * (⨆ time, ⨆ velocity, J n omega time velocity)
                          ∂Measure.pi (fun _ : ↥selected => HardSphere.collisionSphereMeasure d)
                      (schedule.definition73FullRegularAssociatedLIntegral full
                        M.wellFormed.linePathWellFormed presentations scales.epsilon originalQ ≤
                        ∑' n : ↥M.data.incidence.endEdges → ℕ,
                          (∏ edge : ↥M.data.incidence.endEdges, ENNReal.ofReal
                            (Real.exp (-(gamma / 8) * ((2 : ℝ) ^ n edge) ^ 2))) * remainder n) ∧
                      (schedule.definition73FullRegularAssociatedLIntegral full
                        M.wellFormed.linePathWellFormed presentations scales.epsilon originalQ ≤
                        dyadicGaussianConstant gamma ^ M.data.incidence.endEdges.card *
                          ⨆ n : ↥M.data.incidence.endEdges → ℕ,
                            (∏ edge : ↥M.data.incidence.endEdges, ENNReal.ofReal
                              (Real.exp (-(gamma / 16) * ((2 : ℝ) ^ n edge) ^ 2))) * remainder n) := by
  intro c A C K Cstar epsilon0
  obtain ⟨constantOne, exponentNonnegative, epsilonPositive, previous⟩ :=
    ActualMixedLiteralDyadicClockVolume.original_real_scale_literal_dyadic_clock_volume_bound
      d layers Gamma dimension tau Cv
  refine ⟨constantOne, exponentNonnegative, epsilonPositive, ?_⟩
  intro scales dimensionEq layersEq positive small ell M lowest highest crossings
    componentClusters clusterParticles clusterRecollisions clauseC presentations gamma
    gammaLower gammaUpper
  obtain ⟨B, bOne, clocks, previous⟩ :=
    previous scales dimensionEq layersEq positive small ell M lowest highest crossings
      componentClusters clusterParticles clusterRecollisions clauseC presentations gamma
      gammaLower gammaUpper
  refine ⟨B, bOne, clocks, ?_⟩
  intro tree selection full schedule
  obtain ⟨choices, orientations, incoming, previous⟩ := previous tree selection full schedule
  refine ⟨choices, orientations, incoming, ?_⟩
  intro shapes lowestPositive labels fA initialLinks event hevent
    originalQ allEdgeQ bottomBound selected J clockBound Ybound remainder
  let Raw := Definition73AllEdgeRealAssociatedVariables d M.data.incidence
  let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
  let base := fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
    (definition73FullLiteralEquation78Input full lowestPositive labels tau fA initialLinks) input)
  let L := |Real.log scales.epsilon| ^ Cv
  have nonnegative : 0 ≤ L := Real.rpow_nonneg (abs_nonneg _) Cv
  let cappedEvent := event ∩ fullAllEdgeVelocityCap full d L
  let cappedQ := cappedEvent.indicator base
  let cappedAllEdge : Raw → ℝ≥0∞ := fun state => cappedQ (chart.symm state)
  obtain ⟨capMeasurable, capCutoff, sourceEqual⟩ :=
    literal_lintegral_eq_cap_inter M.data M.wellFormed full d schedule
      M.wellFormed.linePathWellFormed presentations scales.epsilon lowestPositive
      labels tau fA initialLinks event hevent L nonnegative bottomBound
  change schedule.definition73FullRegularAssociatedLIntegral full
      M.wellFormed.linePathWellFormed presentations scales.epsilon originalQ =
    schedule.definition73FullRegularAssociatedLIntegral full
      M.wellFormed.linePathWellFormed presentations scales.epsilon cappedQ at sourceEqual
  let cappedJ := fun (n : ↥M.data.incidence.endEdges → ℕ)
      (omega : ↥selected → HardSphere.CollisionNormal d)
      (time : ↥selected → ℝ) (velocity : ↥selected → Velocity d) =>
    let theta := (terminalCoordinates selection d).symm
      (fun terminal => (time terminal, (omega terminal, velocity terminal)))
    normalizedUnweightedTracePairing selection choices full d scales.epsilon theta
      (fun obs => if (parameterProjection selection d theta, obs.2) ∈
        readbackGraph selection choices orientations full d scales.epsilon presentations
        then ({state : Raw | ∀ edge : ↥M.data.incidence.endEdges,
          ‖(state.1 edge.val).2‖ ≤ (2 : ℝ) ^ n edge}).indicator
          (fun state => cappedAllEdge state * ENNReal.ofReal
            (Real.exp (2 * gamma * ∑ edge ∈ M.data.incidence.bottomEndEdges,
              ‖(state.1 edge).2‖ ^ 2))) obs.2 else 0)
  let cappedRemainder := fun n : ↥M.data.incidence.endEdges → ℕ =>
    ∫⁻ omega, Ybound n * clockBound * (⨆ time, ⨆ velocity, cappedJ n omega time velocity)
      ∂Measure.pi (fun _ : ↥selected => HardSphere.collisionSphereMeasure d)
  have cappedEstimate := previous shapes lowestPositive labels fA initialLinks
    cappedEvent capMeasurable capCutoff
  change
    (schedule.definition73FullRegularAssociatedLIntegral full
      M.wellFormed.linePathWellFormed presentations scales.epsilon cappedQ ≤
      ∑' n : ↥M.data.incidence.endEdges → ℕ,
        (∏ edge : ↥M.data.incidence.endEdges, ENNReal.ofReal
          (Real.exp (-(gamma / 8) * ((2 : ℝ) ^ n edge) ^ 2))) * cappedRemainder n) ∧
    (schedule.definition73FullRegularAssociatedLIntegral full
      M.wellFormed.linePathWellFormed presentations scales.epsilon cappedQ ≤
      dyadicGaussianConstant gamma ^ M.data.incidence.endEdges.card *
        ⨆ n : ↥M.data.incidence.endEdges → ℕ,
          (∏ edge : ↥M.data.incidence.endEdges, ENNReal.ofReal
            (Real.exp (-(gamma / 16) * ((2 : ℝ) ^ n edge) ^ 2))) * cappedRemainder n)
    at cappedEstimate
  have regularAgreement (state : Raw)
      (regular : ∀ atom : M.data.incidence.Atom,
        state ∈ (presentations atom).definition73RegularContactStateSet scales.epsilon) :
      cappedAllEdge state = allEdgeQ state :=
    cap_indicator_eq_of_regularContact M.data.incidence full schedule
      M.wellFormed.linePathWellFormed presentations scales.epsilon event base
      L nonnegative bottomBound state regular
  have sameJ : cappedJ = J := by
    funext n omega time velocity
    dsimp only [cappedJ, J]
    apply congrArg (normalizedUnweightedTracePairing selection choices full d scales.epsilon
      ((terminalCoordinates selection d).symm
        (fun terminal => (time terminal, (omega terminal, velocity terminal)))))
    funext obs
    by_cases graph : (parameterProjection selection d
        ((terminalCoordinates selection d).symm
          (fun terminal => (time terminal, (omega terminal, velocity terminal)))), obs.2) ∈
        readbackGraph selection choices orientations full d scales.epsilon presentations
    · simp only [ite_eq_left graph]
      have same := regularAgreement obs.2 graph.1
      by_cases radius : obs.2 ∈ {state : Raw | ∀ edge : ↥M.data.incidence.endEdges,
          ‖(state.1 edge.val).2‖ ≤ (2 : ℝ) ^ n edge}
      · dsimp only [Raw] at radius ⊢
        simp only [Set.indicator_of_mem radius, same]
      · dsimp only [Raw] at radius ⊢
        simp only [Set.indicator_of_notMem radius]
    · simp only [ite_eq_right graph]
  have sameRemainder : cappedRemainder = remainder := by
    funext n
    dsimp only [cappedRemainder, remainder]
    rw [sameJ]
  simpa only [← sourceEqual, sameRemainder] using cappedEstimate

end

end Boltzmann.Molecule.ActualBottomLocalizedClockVolume

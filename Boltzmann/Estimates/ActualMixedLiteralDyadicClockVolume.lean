module

public import Boltzmann.Estimates.ActualMixedGraphVolumeSupremum
public import Boltzmann.Molecule.ActualMixedCommonScalar
public import Boltzmann.Estimates.ActualMixedGraphGaussian
public import Boltzmann.Estimates.ActualEndDyadicGaussian
public import Boltzmann.Estimates.ActualEndDyadicSupremum
public import Boltzmann.Estimates.ActualWholeEndEnergyBalance
public import Boltzmann.Molecule.ActualRegularLocalEnergy

/-!
# Actual literal mixed source: dyadic clock/volume bound with the SAME B

Localize the original literal test, not the mixed word. The SAME Gaussian
producer is applied to each radius-localized test with the algebraic
3-gamma input weight. Its source and trace Gaussians leave respectively
gamma and 2-gamma compensation. Original-source energy and the existing
all-original-end dyadic Gaussian dominate the source by the sum of these
separate source bounds. No countable sum is moved through a native word.

At each normal family, C2464 with B=1 and finite common-B homogeneity
combine with the SAME returned projected-clock estimate. The actual T/V
supremum is enlarged to all named times/partners before integrating
normals, so no measurable selection of Y is needed. The final dyadic
supremum encloses the complete normal integral, not individual operators.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMixedLiteralDyadicClockVolume

open Classical MeasureTheory Section10
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualMixedSelectedSpine ActualMixedSelectedSource ActualMixedSelectedTerminalMap
open ActualMixedParameterReader ActualMixedParameterGraphMajorant
open ActualTerminalNamedAngularSource ActualMixedUnweightedTrace
open ActualMixedGraphGaussian ActualMixedGraphVolumeSupremum ActualMixedCommonScalar
open ActualMixedGraphClockDomain ActualProjectedClockDomain
open ActualEndDyadicGaussian ActualEndDyadicSupremum
open ActualWholeEndEnergyBalance ActualRegularLocalEnergy
open scoped ENNReal BigOperators

noncomputable section

private theorem ae_allEnd_energy_le_twice_bottom
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    ∀ᵐ state ∂schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon,
      (∑ edge ∈ M.endEdges, ‖(state.1 edge).2‖ ^ 2) ≤
        2 * ∑ edge ∈ M.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2 := by
  filter_upwards [ae_scheduledRegularJointMeasure_local_energy
    schedule hpath presentations epsilon] with state localEnergy
  have top := sum_topEnd_energy_eq_sum_bottomEnd_energy
    M hpath presentations (fun edge => (state.1 edge).2) localEnergy
  have ends := Finset.sum_union_inter (s₁ := M.bottomEndEdges) (s₂ := M.topEndEdges)
    (f := fun edge => ‖(state.1 edge).2‖ ^ 2)
  rw [M.bottomEndEdges_union_topEndEdges hpath,
    M.bottomEndEdges_inter_topEndEdges hpath, top] at ends
  have emptyNonnegative : 0 ≤ ∑ edge ∈ M.emptyEndEdges, ‖(state.1 edge).2‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  linarith

private theorem measurable_dyadic_radius {d : ℕ} (M : RawIncidence)
    (n : ↥M.endEdges → ℕ) :
    MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M |
      ∀ edge : ↥M.endEdges, ‖(state.1 edge.val).2‖ ≤ (2 : ℝ) ^ n edge} := by
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro edge
  exact measurableSet_le
    ((measurable_snd.comp ((measurable_pi_apply edge.val).comp measurable_fst)).norm)
    measurable_const

private theorem source_dyadic_majorant {d : ℕ} (M : RawIncidence)
    (gamma : ℝ) (positive : 0 < gamma) (small : gamma ≤ 1)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (energyBound : (∑ edge ∈ M.endEdges, ‖(state.1 edge).2‖ ^ 2) ≤
      2 * ∑ edge ∈ M.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) :
    Q state ≤ ∑' n : ↥M.endEdges → ℕ,
      (∏ edge : ↥M.endEdges, ENNReal.ofReal
        (Real.exp (-(gamma / 8) * ((2 : ℝ) ^ n edge) ^ 2))) *
      ({raw : Definition73AllEdgeRealAssociatedVariables d M |
        ∀ edge : ↥M.endEdges, ‖(raw.1 edge.val).2‖ ≤ (2 : ℝ) ^ n edge}.indicator Q state *
          ENNReal.ofReal (Real.exp (gamma *
            ∑ edge ∈ M.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2))) := by
  let E := ∑ edge ∈ M.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2
  let D := fun n : ↥M.endEdges → ℕ =>
    {raw : Definition73AllEdgeRealAssociatedVariables d M |
      ∀ edge : ↥M.endEdges, ‖(raw.1 edge.val).2‖ ≤ (2 : ℝ) ^ n edge}
  let w := fun n : ↥M.endEdges → ℕ => ∏ edge : ↥M.endEdges,
    ENNReal.ofReal (Real.exp (-(gamma / 8) * ((2 : ℝ) ^ n edge) ^ 2))
  have bottomLe : ENNReal.ofReal (Real.exp (-gamma * E)) ≤
      ENNReal.ofReal (Real.exp (-(gamma / 2) *
        ∑ edge ∈ M.endEdges, ‖(state.1 edge).2‖ ^ 2)) := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have scaled := mul_le_mul_of_nonneg_left energyBound positive.le
    dsimp only [E]
    nlinarith
  have major := bottomLe.trans
    (allEndGaussian_le_tsum_dyadicFamily M (fun edge => (state.1 edge).2) positive small)
  have factors (n : ↥M.endEdges → ℕ) :
      (∏ edge : ↥M.endEdges,
        {x : ℝ | x ≤ (2 : ℝ) ^ n edge}.indicator
          (fun _ => ENNReal.ofReal (Real.exp (-(gamma / 8) *
            ((2 : ℝ) ^ n edge) ^ 2))) ‖(state.1 edge.val).2‖) =
        (D n).indicator (fun _ => w n) state := by
    by_cases inside : state ∈ D n
    · rw [Set.indicator_of_mem inside]
      apply Finset.prod_congr rfl
      intro edge _
      exact Set.indicator_of_mem (s := {x : ℝ | x ≤ (2 : ℝ) ^ n edge}) (inside edge) _
    · rw [Set.indicator_of_notMem inside]
      change ¬ ∀ edge : ↥M.endEdges, ‖(state.1 edge.val).2‖ ≤ (2 : ℝ) ^ n edge at inside
      obtain ⟨edge, outside⟩ := not_forall.mp inside
      exact Finset.prod_eq_zero (Finset.mem_univ edge)
        (Set.indicator_of_notMem (s := {x : ℝ | x ≤ (2 : ℝ) ^ n edge}) outside _)
  simp_rw [factors] at major
  let compensation := ENNReal.ofReal (Real.exp (gamma * E))
  have cancel : compensation * ENNReal.ofReal (Real.exp (-gamma * E)) = 1 := by
    dsimp only [compensation]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    have exponent : gamma * E + -gamma * E = 0 := by ring
    rw [exponent, Real.exp_zero, ENNReal.ofReal_one]
  change Q state ≤ ∑' n, w n * ((D n).indicator Q state * compensation)
  calc
    Q state = (Q state * compensation) * ENNReal.ofReal (Real.exp (-gamma * E)) := by
      rw [mul_assoc, cancel, mul_one]
    _ ≤ (Q state * compensation) * ∑' n, (D n).indicator (fun _ => w n) state :=
      mul_le_mul_right major (Q state * compensation)
    _ = _ := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro n
      by_cases inside : state ∈ D n
      · simp only [Set.indicator_of_mem inside]
        exact mul_comm _ _
      · simp only [Set.indicator_of_notMem inside, mul_zero, zero_mul]

/-- The true original literal associated integral is bounded by the
end-labelled dyadic sum and its existing sum-to-supremum majorant. The
SAME common B is consumed with the original omitted-clock bound. The
remaining supremum is over the whole normalized native graph word, with
literal inverse-Gaussian compensation retained, and stays inside the
normal integral. Original cutoff and unselected shapes remain explicit;
the Y log threshold follows from the fixed-parameter epsilon threshold.
No measurable-J, support or matching premise is added. -/
theorem original_real_scale_literal_dyadic_clock_volume_bound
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
                      (∀ state, allEdgeQ state ≠ 0 → ∀ edge : M.data.incidence.Edge,
                        ‖(state.1 edge).2‖ ≤ |Real.log scales.epsilon| ^ Cv) →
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
  have original := original_real_scale_mixed_graph_gaussian d layers Gamma dimension tau Cv
  dsimp only at original
  obtain ⟨constantOne, exponentNonnegative, epsilonPositive, original⟩ := original
  refine ⟨constantOne, exponentNonnegative, lt_min epsilonPositive (Real.exp_pos _), ?_⟩
  intro scales dimensionEq layersEq positive small ell M lowest highest crossings
    componentClusters clusterParticles clusterRecollisions clauseC presentations gamma
    gammaLower gammaUpper
  obtain ⟨B, bOne, clocks, original⟩ :=
    original scales dimensionEq layersEq positive (small.trans (min_le_left _ _))
      ell M lowest highest crossings
      componentClusters clusterParticles clusterRecollisions clauseC presentations gamma
      gammaLower gammaUpper
  refine ⟨B, bOne, clocks, ?_⟩
  intro tree selection full schedule
  obtain ⟨choices, orientations, incoming, gaussian⟩ := original tree selection full schedule
  refine ⟨choices, orientations, incoming, ?_⟩
  intro shapes lowestPositive labels fA initialLinks event hevent
    originalQ allEdgeQ cutoff selected J clockBound Ybound remainder
  let Raw := Definition73AllEdgeRealAssociatedVariables d M.data.incidence
  let E : Raw → ℝ := fun state =>
    ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2
  let D := fun n : ↥M.data.incidence.endEdges → ℕ =>
    {state : Raw | ∀ edge : ↥M.data.incidence.endEdges,
      ‖(state.1 edge.val).2‖ ≤ (2 : ℝ) ^ n edge}
  let w := fun n : ↥M.data.incidence.endEdges → ℕ =>
    ∏ edge : ↥M.data.incidence.endEdges, ENNReal.ofReal
      (Real.exp (-(gamma / 8) * ((2 : ℝ) ^ n edge) ^ 2))
  let localTest := fun (n : ↥M.data.incidence.endEdges → ℕ) (state : Raw) =>
    (D n).indicator allEdgeQ state * ENNReal.ofReal (Real.exp (gamma * E state))
  let qn := fun (n : ↥M.data.incidence.endEdges → ℕ) (state : Raw) =>
    (D n).indicator allEdgeQ state * ENNReal.ofReal (Real.exp (3 * gamma * E state))
  let compensation : Raw → ℝ≥0∞ := fun state => ENNReal.ofReal (Real.exp (2 * gamma * E state))
  let sourceMeasure : Measure Raw :=
    schedule.definition73ScheduledRegularJointMeasure presentations scales.epsilon
  let epsilonFactor := ENNReal.ofReal (definition73AssociatedEpsilonFactor
    d M.data.incidence scales.epsilon)
  let timeMeasure := Measure.pi (fun _ : ↥selected => (volume : Measure ℝ))
  let partnerMeasure := Measure.pi (fun _ : ↥selected => (volume : Measure (Velocity d)))
  let normalMeasure := Measure.pi (fun _ : ↥selected => HardSphere.collisionSphereMeasure d)
  let JB := fun (n : ↥M.data.incidence.endEdges → ℕ)
      (omega : ↥selected → HardSphere.CollisionNormal d)
      (time : ↥selected → ℝ) (velocity : ↥selected → Velocity d) =>
    let theta := (terminalCoordinates selection d).symm
      (fun terminal => (time terminal, (omega terminal, velocity terminal)))
    normalizedUnweightedTracePairing selection choices full d scales.epsilon theta
      (fun obs => if (parameterProjection selection d theta, obs.2) ∈
        readbackGraph selection choices orientations full d scales.epsilon presentations then
        ENNReal.ofReal B * (D n).indicator (fun state => allEdgeQ state * compensation state) obs.2 else 0)
  let originalRemainder := fun n : ↥M.data.incidence.endEdges → ℕ =>
    ∫⁻ omega, ∫⁻ time, ∫⁻ velocity, JB n omega time velocity
      ∂partnerMeasure ∂timeMeasure ∂normalMeasure
  have thresholdSmall : scales.epsilon ≤
      Real.exp (-max 3 ((6 * Real.exp (2 * Real.pi)) ^ (9 * d))) :=
    small.trans (min_le_right _ _)
  have logBound := Real.log_le_log positive thresholdSmall
  rw [Real.log_exp] at logBound
  have logLower : max 3 ((6 * Real.exp (2 * Real.pi)) ^ (9 * d)) ≤
      -Real.log scales.epsilon := by linarith
  have large : 3 ≤ |Real.log scales.epsilon| :=
    (le_max_left _ _).trans (logLower.trans (neg_le_abs _))
  have logThreshold : (6 * Real.exp (2 * Real.pi)) ^ (9 * d) ≤ |Real.log scales.epsilon| :=
    (le_max_right _ _).trans (logLower.trans (neg_le_abs _))
  have gammaPositive : 0 < gamma :=
    (inv_pos.mpr (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) large)).trans_le gammaLower
  let sourceChart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
  have originalMeasurable : Measurable originalQ :=
    (ENNReal.measurable_ofReal.comp
      (measurable_definition73RealTimeZeroExtension
        (measurable_definition73FullLiteralEquation78Input
          full lowestPositive labels tau fA initialLinks))).indicator hevent
  have hQ : Measurable allEdgeQ := originalMeasurable.comp sourceChart.symm.measurable
  have hE : Measurable E := by
    change Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d
      M.data.incidence =>
        ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)
    apply Finset.measurable_sum
    intro edge _
    fun_prop
  have hExp (a : ℝ) : Measurable (fun state : Raw => ENNReal.ofReal (Real.exp (a * E state))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_const.mul hE))
  have hD (n : ↥M.data.incidence.endEdges → ℕ) : MeasurableSet (D n) :=
    measurable_dyadic_radius M.data.incidence n
  have hLocal (n : ↥M.data.incidence.endEdges → ℕ) : Measurable (localTest n) :=
    (hQ.indicator (hD n)).mul (hExp gamma)
  have hqn (n : ↥M.data.incidence.endEdges → ℕ) : Measurable (qn n) :=
    (hQ.indicator (hD n)).mul (hExp (3 * gamma))
  have qnSupport (n : ↥M.data.incidence.endEdges → ℕ) (state : Raw)
      (nonzero : qn n state ≠ 0) : allEdgeQ state ≠ 0 := by
    intro zero
    apply nonzero
    simp only [qn, Set.indicator_apply, zero, ite_self, zero_mul]
  have sourceCancel (n : ↥M.data.incidence.endEdges → ℕ) (state : Raw) :
      qn n state * ENNReal.ofReal (Real.exp (-2 * gamma * E state)) = localTest n state := by
    have exponent : 3 * gamma * E state + -2 * gamma * E state = gamma * E state := by ring
    dsimp only [qn, localTest]
    rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, exponent]
  have traceCancel (n : ↥M.data.incidence.endEdges → ℕ) (state : Raw) :
      ENNReal.ofReal B * qn n state * ENNReal.ofReal (Real.exp (-gamma * E state)) =
        ENNReal.ofReal B * (D n).indicator (fun raw => allEdgeQ raw * compensation raw) state := by
    by_cases inside : state ∈ D n
    · have exponent : 3 * gamma * E state + -gamma * E state = 2 * gamma * E state := by ring
      simp only [qn, Set.indicator_of_mem inside, compensation]
      rw [← mul_assoc (ENNReal.ofReal B), mul_assoc (ENNReal.ofReal B * allEdgeQ state),
        ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, exponent, mul_assoc]
    · simp only [qn, Set.indicator_of_notMem inside, zero_mul, mul_zero]
  have eachSource (n : ↥M.data.incidence.endEdges → ℕ) :
      epsilonFactor * (∫⁻ state, localTest n state ∂sourceMeasure) ≤ originalRemainder n := by
    have bound := gaussian (qn n) (hqn n)
      (fun state nonzero => cutoff state (qnSupport n state nonzero))
    have leftEq : (∫⁻ state, qn n state * ENNReal.ofReal
        (Real.exp (-2 * gamma * E state)) ∂sourceMeasure) =
        ∫⁻ state, localTest n state ∂sourceMeasure := lintegral_congr (sourceCancel n)
    change epsilonFactor * (∫⁻ state, qn n state * ENNReal.ofReal
      (Real.exp (-2 * gamma * E state)) ∂sourceMeasure) ≤ _ at bound
    rw [leftEq] at bound
    refine bound.trans_eq ?_
    apply lintegral_congr
    intro omega
    apply lintegral_congr
    intro time
    apply lintegral_congr
    intro velocity
    apply congrArg (normalizedUnweightedTracePairing selection choices full d scales.epsilon
      ((terminalCoordinates selection d).symm
        (fun terminal => (time terminal, (omega terminal, velocity terminal)))))
    funext obs
    split_ifs
    · exact traceCancel n obs.2
    · rfl
  have sourceSum : (∫⁻ state, allEdgeQ state ∂sourceMeasure) ≤
      ∑' n : ↥M.data.incidence.endEdges → ℕ, w n * ∫⁻ state, localTest n state ∂sourceMeasure := by
    calc
      _ ≤ ∫⁻ state, ∑' n : ↥M.data.incidence.endEdges → ℕ, w n * localTest n state
          ∂sourceMeasure := by
        apply lintegral_mono_ae
        filter_upwards [ae_allEnd_energy_le_twice_bottom schedule
          M.wellFormed.linePathWellFormed presentations scales.epsilon] with state energyBound
        exact source_dyadic_majorant M.data.incidence gamma gammaPositive gammaUpper
          allEdgeQ state energyBound
      _ = _ := by
        rw [lintegral_tsum (fun n => ((hLocal n).const_mul (w n)).aemeasurable)]
        apply tsum_congr
        intro n
        exact lintegral_const_mul (w n) (hLocal n)
  have dyadicSource : epsilonFactor * (∫⁻ state, allEdgeQ state ∂sourceMeasure) ≤
      ∑' n : ↥M.data.incidence.endEdges → ℕ, w n * originalRemainder n := by
    calc
      _ ≤ epsilonFactor * ∑' n : ↥M.data.incidence.endEdges → ℕ,
          w n * ∫⁻ state, localTest n state ∂sourceMeasure := mul_le_mul' le_rfl sourceSum
      _ = ∑' n : ↥M.data.incidence.endEdges → ℕ,
          w n * (epsilonFactor * ∫⁻ state, localTest n state ∂sourceMeasure) := by
        rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro n
        exact mul_left_comm _ _ _
      _ ≤ _ := ENNReal.tsum_le_tsum (fun n => mul_le_mul' le_rfl (eachSource n))
  have eachNormal (n : ↥M.data.incidence.endEdges → ℕ)
      (omega : ↥selected → HardSphere.CollisionNormal d) :
      (∫⁻ time, ∫⁻ velocity, JB n omega time velocity ∂partnerMeasure ∂timeMeasure) ≤
        Ybound n * clockBound * (⨆ time, ⨆ velocity, J n omega time velocity) := by
    have radiusOne (edge : ↥M.data.incidence.endEdges) : 1 ≤ (2 : ℝ) ^ n edge :=
      one_le_pow₀ (by norm_num)
    obtain ⟨Y, _measurableY, _volumeY, volumeBound⟩ :=
      exists_literal_graph_le_volume_sup selection choices orientations incoming full
        d omega Cv |Real.log scales.epsilon| large logThreshold shapes
        (fun edge => (2 : ℝ) ^ n edge) radiusOne
    let outputName : Fin d × ↥selected ≃ Fin (d * selected.card) :=
      (Fintype.equivFin (Fin d × ↥selected)).trans
        (finCongr (by simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]))
    let T : Set (↥selected → ℝ) := {time | selectedClocks selection time ∈
      projectedDomain M.data.layers tau (Finset.univ \ selectedOriginalAtoms selection)}
    let V : Set (↥selected → Velocity d) := {velocity |
      WithLp.toLp 2 (fun i => velocity (outputName.symm i).2 (outputName.symm i).1) ∈ Y}
    have bound := volumeBound lowestPositive labels tau fA scales.epsilon initialLinks event
      presentations 1 compensation cutoff
    simp only [ENNReal.ofReal_one, one_mul] at bound
    change (∫⁻ time, ∫⁻ velocity, J n omega time velocity ∂partnerMeasure ∂timeMeasure) ≤
      Ybound n * volume (projectedDomain M.data.layers tau
        (Finset.univ \ selectedOriginalAtoms selection)) *
          (⨆ time ∈ T, ⨆ velocity ∈ V, J n omega time velocity) at bound
    have supLe : (⨆ time ∈ T, ⨆ velocity ∈ V, J n omega time velocity) ≤
        ⨆ time, ⨆ velocity, J n omega time velocity := by
      refine iSup_le (fun time => iSup_le (fun _ => iSup_le (fun velocity => iSup_le (fun _ => ?_))))
      exact le_iSup_of_le time (le_iSup _ velocity)
    have unbounded := bound.trans (mul_le_mul' le_rfl supLe)
    have scalar : (∫⁻ time, ∫⁻ velocity, JB n omega time velocity ∂partnerMeasure ∂timeMeasure) =
        ENNReal.ofReal B * (∫⁻ time, ∫⁻ velocity, J n omega time velocity ∂partnerMeasure ∂timeMeasure) := by
      calc
        _ = ∫⁻ time, ∫⁻ velocity, ENNReal.ofReal B * J n omega time velocity
            ∂partnerMeasure ∂timeMeasure := by
          apply lintegral_congr
          intro time
          apply lintegral_congr
          intro velocity
          exact graph_test_ofReal_mul selection choices orientations full d scales.epsilon B
            ((terminalCoordinates selection d).symm
              (fun terminal => (time terminal, (omega terminal, velocity terminal))))
            presentations ((D n).indicator (fun state => allEdgeQ state * compensation state))
        _ = ∫⁻ time, ENNReal.ofReal B * (∫⁻ velocity, J n omega time velocity ∂partnerMeasure)
            ∂timeMeasure := lintegral_congr (fun time =>
              lintegral_const_mul' (ENNReal.ofReal B) _ ENNReal.ofReal_ne_top)
        _ = _ := lintegral_const_mul' (ENNReal.ofReal B) _ ENNReal.ofReal_ne_top
    calc
      _ = ENNReal.ofReal B * (∫⁻ time, ∫⁻ velocity, J n omega time velocity
          ∂partnerMeasure ∂timeMeasure) := scalar
      _ ≤ ENNReal.ofReal B * (Ybound n * volume (projectedDomain M.data.layers tau
          (Finset.univ \ selectedOriginalAtoms selection)) *
            (⨆ time, ⨆ velocity, J n omega time velocity)) := mul_le_mul' le_rfl unbounded
      _ = Ybound n * (ENNReal.ofReal B * volume (projectedDomain M.data.layers tau
          (Finset.univ \ selectedOriginalAtoms selection))) *
            (⨆ time, ⨆ velocity, J n omega time velocity) := by ac_rfl
      _ ≤ _ := mul_le_mul' (mul_le_mul' le_rfl
        (clocks (Finset.univ \ selectedOriginalAtoms selection))) le_rfl
  have remainderBound (n : ↥M.data.incidence.endEdges → ℕ) : originalRemainder n ≤ remainder n :=
    lintegral_mono (eachNormal n)
  have sourcePairing :
      (∫⁻ input, originalQ input ∂schedule.definition73FullRegularAssociatedMeasure full
        M.wellFormed.linePathWellFormed presentations scales.epsilon) =
        ∫⁻ state, allEdgeQ state ∂sourceMeasure := by
    dsimp only [sourceMeasure]
    rw [← schedule.definition73FullRegularAssociatedMeasure_map_allEdge full
      M.wellFormed.linePathWellFormed presentations scales.epsilon,
      lintegral_map hQ sourceChart.measurable]
    apply lintegral_congr
    intro input
    exact congrArg originalQ (sourceChart.symm_apply_apply input).symm
  have actualSource : schedule.definition73FullRegularAssociatedLIntegral full
      M.wellFormed.linePathWellFormed presentations scales.epsilon originalQ =
        epsilonFactor * (∫⁻ state, allEdgeQ state ∂sourceMeasure) := by
    change epsilonFactor * (∫⁻ input, originalQ input
      ∂schedule.definition73FullRegularAssociatedMeasure full
        M.wellFormed.linePathWellFormed presentations scales.epsilon) = _
    rw [sourcePairing]
  have finalSum : schedule.definition73FullRegularAssociatedLIntegral full
      M.wellFormed.linePathWellFormed presentations scales.epsilon originalQ ≤
        ∑' n : ↥M.data.incidence.endEdges → ℕ, w n * remainder n :=
    actualSource.le.trans (dyadicSource.trans
      (ENNReal.tsum_le_tsum (fun n => mul_le_mul' le_rfl (remainderBound n))))
  exact ⟨finalSum, finalSum.trans
    (allEnd_tsum_product_gaussian_mul_le_pow_mul_iSup M.data.incidence gamma remainder)⟩

end

end Boltzmann.Molecule.ActualMixedLiteralDyadicClockVolume

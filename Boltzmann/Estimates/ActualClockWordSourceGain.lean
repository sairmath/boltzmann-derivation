module

public import Boltzmann.Estimates.ActualClockWordSectorGain
public import Boltzmann.Estimates.ActualCappedSourceSectorSum

/-!
# The complete actual clock-word product in the original source-sector sum

The SAME real-scale factory precedes every original spatial sector, finite
clock list and measurable event. All seven existing Selection constructors
are consumed by the actual native word estimate. The explicit terminal
box factor, original Gaussian/Y bounds, unnormalized sphere product and
earlier-P6.1 localization sum supply the remainder internally. No supplied
word-gain estimate, finite remainder, physical goodCount, uniform sharp
terminal cost or cap/uncovered-tail closure is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualClockWordSourceGain

open Classical MeasureTheory Boltzmann.Kinetic Boltzmann.Molecule Section10
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualNativeFreeSpine
open ActualMixedSelectedSpine ActualMixedSelectedSource ActualMixedSelectedTerminalMap
open ActualMixedUnweightedTrace ActualTerminalNamedAngularSource
open ActualMixedParameterReader ActualMixedParameterGraphMajorant
open ActualLiteralCapEvent ActualBottomSectorTrace ActualCappedSectorConsumer
open ActualBottomLocalizationWeights ActualEndDyadicSupremum
open ActualCappedSourceSectorIdentity ActualClockWordSectorGain
open ActualClockWindowDescent ActualClockWordProduct ActualOriginalClockHorizon
open scoped ENNReal BigOperators

noncomputable section

private theorem measurable_clock_event {d : ℕ} (data : MoleculeData)
    (epsilon : ℝ) (windows : List (ClockWindow data)) :
    MeasurableSet {input : Definition73RealAssociatedVariables d data.incidence |
      clockWindowsHold epsilon input.2 windows} := by
  induction windows with
  | nil => simp [clockWindowsHold]
  | cons window rest ih =>
      have one : MeasurableSet {input : Definition73RealAssociatedVariables d data.incidence |
          |input.2 window.1 - input.2 window.2.1| ≤ epsilon ^ window.2.2} :=
        measurableSet_le
          (((measurable_pi_apply window.1).comp measurable_snd).sub
            ((measurable_pi_apply window.2.1).comp measurable_snd)).abs measurable_const
      convert one.inter ih using 1
      ext input
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, clockWindowsHold, List.mem_cons,
        forall_eq_or_imp]

/-- The literal finite clock-window event in the original capped source
sum gains the complete actual native word product. One internally finite
remainder precedes all windows and events. The original factory inputs and
unselected elementary terminal hypotheses remain explicit. -/
theorem exists_original_clock_word_source_gain_bound {d : ℕ}
    (ctx : MainEstimateCommonContext d) (dimension : 2 ≤ d) (Cv : ℝ) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let A := c * (1 + 8 * (ctx.parameters.Gamma : ℝ))
    let epsilon0 := min
      (min (Real.exp (-((ctx.parameters.Gamma : ℝ) + 2)))
        (Real.exp (-max 3 (max (Real.exp ((2 * A) ^ 3 * (2 * (ctx.layerCount : ℝ)) ^ 2))
          (ctx.parameters.tau.1 : ℝ)⁻¹))))
      (Real.exp (-max 3 ((6 * Real.exp (2 * Real.pi)) ^ (9 * d))))
    let scales := RealScaleSequence.ofParameters d ctx.layerCount ctx.parameters.epsilon
    ctx.parameters.epsilon ≤ epsilon0 →
    ∀ (ell : PositiveCumulantLayerIndex ctx.layerCount) (M : LabeledMolecule)
      (lowest : M.data.layers.bounds.ellLo = 1)
      (_highest : M.data.layers.bounds.ellHi = ell.1)
      (_crossings : ∀ layer : AtomLayer M.data.layers.bounds,
        ((M.data.layers.linesCrossingAt layer).card : ℝ) ≤ scales.A layer.1)
      (_componentClusters : ∀ (layer : AtomLayer M.data.layers.bounds)
        (component : M.data.ExactLayerComponent layer),
        (M.data.exactLayerComponentClusterNumber layer component : ℝ) < scales.Lambda layer.1)
      (_clusterParticles : ∀ (layer : AtomLayer M.data.layers.bounds)
        (cluster : M.data.ExactLayerCluster layer),
        (M.data.exactLayerClusterParticleNumber layer cluster : ℝ) ≤ scales.Lambda layer.1)
      (_clusterRecollisions : ∀ (layer : AtomLayer M.data.layers.bounds)
        (cluster : M.data.ExactLayerCluster layer),
        M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster ≤
          (ctx.parameters.Gamma : ℤ))
      (_clauseC : M.data.ExactDefinition320ClauseC M.wellFormed)
      (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
      (gamma : ℝ) (_gammaLower : |Real.log ctx.parameters.epsilon|⁻¹ ≤ gamma)
      (_gammaUpper : gamma ≤ 1) (_comparison : 2 * gamma ≤ 2 * ctx.beta / 5)
      (_h61 : ∀ previous : ℕ, previous < ell.1 → CommonProposition61At ctx previous)
      (bolConstant horizonTime : ℝ)
      (gradientBound : ℝ → ℝ → ℝ → TimeDependentDensity d → Prop)
      (_standing : StandingBolBound ctx.beta bolConstant horizonTime ctx.solution gradientBound)
      (_horizon : ctx.time ctx.layerCount ≤ horizonTime)
      {tree : CutTree M.data M.wellFormed} (selection : Selection tree),
    ∀ (full : M.data.IsFull) (schedule : M.data.incidence.Definition73AtomLinearization)
      (_shapes : ∀ terminal, terminal ∉ selectedTerminalComponents selection →
        (terminalData _ terminal).incidence.PieceIsElementary Finset.univ Finset.univ ∨
          (terminalData _ terminal).incidence.atomCount = 0)
      (labels : NormalizedLineLabeling M.data.incidence)
      (initialLinks : AdmissibleInitialLinkFactor (d := d) M.wellFormed labels
        ctx.parameters.epsilon),
    let lowestPositive : 1 ≤ M.data.layers.bounds.ellLo := by omega
    let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
    let base := fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input full lowestPositive labels
        ctx.parameters.tau ctx.data.fA initialLinks) input)
    let L := |Real.log ctx.parameters.epsilon| ^ Cv
    ∃ bound : ℝ≥0∞, bound < ∞ ∧
      ∀ (windows : List (ClockWindow M.data))
        (event : Set (Definition73RealAssociatedVariables d M.data.incidence)),
      MeasurableSet event →
      let clockEvent : Set (Definition73RealAssociatedVariables d M.data.incidence) :=
        {input | clockWindowsHold ctx.parameters.epsilon input.2 windows}
      (∑' alpha : M.data.incidence.BottomEnd → (Fin d → ℤ),
        schedule.definition73FullRegularAssociatedLIntegral full
          M.wellFormed.linePathWellFormed presentations ctx.parameters.epsilon
          ((((event ∩ clockEvent) ∩ fullAllEdgeVelocityCap full d L) ∩
            chart ⁻¹' originalBottomCellSector ctx M.data lowestPositive alpha).indicator base)) ≤
        clockWordProduct selection d ctx.parameters.epsilon ctx.parameters.tau L windows * bound := by
  intro c A epsilon0 scales small ell M lowest highest crossings componentClusters
    clusterParticles clusterRecollisions clauseC presentations gamma gammaLower gammaUpper
    comparison h61 bolConstant horizonTime gradientBound standing horizon tree selection
    full schedule shapes labels initialLinks lowestPositive chart base L
  let C := Real.exp (64 * A ^ 3) * c
  let K : ℝ := ((2 * (((10 * d) ^ 2) ^ ctx.layerCount * (10 * d) + 1) + 1 : ℕ) : ℝ)
  let Cstar := max (max 0 Cv + 2) (K + 1)
  have original :=
    ActualMixedLiteralDyadicClockVolume.original_real_scale_literal_dyadic_clock_volume_bound
      d ctx.layerCount ctx.parameters.Gamma dimension ctx.parameters.tau Cv
  dsimp only at original
  obtain ⟨_constantOne, _exponentNonnegative, _epsilonPositive, factory⟩ := original
  obtain ⟨_B, _bOne, _clocks, word⟩ := factory scales rfl rfl
    ctx.parameters.epsilon_positive small ell M lowest highest crossings componentClusters
    clusterParticles clusterRecollisions clauseC presentations gamma gammaLower gammaUpper
  obtain ⟨choices, orientations, _incoming, word⟩ := word _ selection full schedule
  have gammaPositive : 0 < gamma :=
    (inv_pos.mpr (abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one
      ctx.parameters.epsilon_positive (ne_of_lt ctx.parameters.epsilon_lt_one)))).trans_le gammaLower
  have nonnegative : 0 ≤ L := Real.rpow_nonneg (abs_nonneg _) Cv
  let radius : M.data.incidence.Edge → ℝ := fun edge =>
    originalLineTubeRadius d M.data M.wellFormed.linePathWellFormed ctx.parameters.tau L
      (M.data.incidence.lineOfEdge edge)
  let tailBound := terminalBoxFactor selection d ctx.parameters.epsilon L full radius
  have tailFinite : tailBound < ∞ :=
    terminalBoxFactor_lt_top selection d ctx.parameters.epsilon L full radius
  let selected := selectedTerminalComponents selection
  let normals := Measure.pi (fun _ : ↥selected => HardSphere.collisionSphereMeasure d)
  let clockBound := ENNReal.ofReal
    (((Real.sqrt gamma)⁻¹ * C * (ctx.parameters.tau.1 : ℝ)) ^ M.data.incidence.atomCount *
      |Real.log ctx.parameters.epsilon| ^ (Cstar * ((M.definition71Rho : ℝ) +
        ((Finset.univ \ selectedOriginalAtoms selection).card : ℝ))))
  let Ybound := fun n : ↥M.data.incidence.endEdges → ℕ => ENNReal.ofReal
    (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^ M.data.incidence.atomCount *
      |Real.log ctx.parameters.epsilon| ^
        ((1 + 8 * (d : ℝ) * max 0 Cv) * ((Finset.univ \ selected).card : ℝ)) *
      ∏ edge : ↥M.data.incidence.endEdges, ((2 : ℝ) ^ n edge) ^ d)
  let p : ℝ≥0∞ := ∑' k : ℕ,
    ENNReal.ofReal (Real.exp (-(gamma / 16) * ((2 : ℝ) ^ k) ^ 2)) *
      ENNReal.ofReal (((2 : ℝ) ^ k) ^ d)
  have pFinite : p < ∞ := by
    apply lt_top_iff_ne_top.mpr
    have known := tsum_dyadicGaussian_mul_affine_pow_ne_top
      (theta := gamma / 16) (a := 1) (b := 0)
      (by positivity) (by norm_num) (by norm_num) d
    simpa only [one_mul, add_zero] using known
  let half := fun n : ↥M.data.incidence.endEdges → ℕ =>
    ∏ edge : ↥M.data.incidence.endEdges,
      ENNReal.ofReal (Real.exp (-(gamma / 16) * ((2 : ℝ) ^ n edge) ^ 2))
  let yBase : ℝ :=
    (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^ M.data.incidence.atomCount *
      |Real.log ctx.parameters.epsilon| ^
        ((1 + 8 * (d : ℝ) * max 0 Cv) * ((Finset.univ \ selected).card : ℝ)))
  have yNonnegative : 0 ≤ yBase := by dsimp only [yBase]; positivity
  have ySplit (n : ↥M.data.incidence.endEdges → ℕ) :
      Ybound n = ENNReal.ofReal yBase *
        ∏ edge : ↥M.data.incidence.endEdges, ENNReal.ofReal (((2 : ℝ) ^ n edge) ^ d) := by
    change ENNReal.ofReal (yBase * ∏ edge : ↥M.data.incidence.endEdges,
      ((2 : ℝ) ^ n edge) ^ d) = _
    rw [ENNReal.ofReal_mul yNonnegative,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity)]
  have polynomialBound (n : ↥M.data.incidence.endEdges → ℕ) :
      half n * Ybound n ≤ ENNReal.ofReal yBase * p ^ M.data.incidence.endEdges.card := by
    rw [ySplit]
    calc
      _ = ENNReal.ofReal yBase * ∏ edge : ↥M.data.incidence.endEdges,
          (ENNReal.ofReal (Real.exp (-(gamma / 16) * ((2 : ℝ) ^ n edge) ^ 2)) *
            ENNReal.ofReal (((2 : ℝ) ^ n edge) ^ d)) := by
        rw [Finset.prod_mul_distrib]
        dsimp only [half]
        ac_rfl
      _ ≤ ENNReal.ofReal yBase * ∏ _edge : ↥M.data.incidence.endEdges, p := by
        apply mul_le_mul' le_rfl
        apply Finset.prod_le_prod
        intro edge _member
        exact ENNReal.le_tsum (f := fun k : ℕ => ENNReal.ofReal (Real.exp (-(gamma / 16) * ((2 : ℝ) ^ k) ^ 2)) *
          ENNReal.ofReal (((2 : ℝ) ^ k) ^ d)) (n edge)
      _ = _ := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  have normalFinite : normals Set.univ < ∞ := by
    dsimp only [normals]
    exact measure_lt_top _ _
  let localBound := ENNReal.ofReal yBase * p ^ M.data.incidence.endEdges.card *
    clockBound * tailBound * normals Set.univ
  have localFinite : localBound < ∞ :=
    ENNReal.mul_lt_top
      (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top pFinite.ne))) ENNReal.ofReal_lt_top)
        tailFinite) normalFinite
  let mass := ∑' alpha : M.data.incidence.BottomEnd → (Fin d → ℤ),
    bottomLocalizationCoefficient ctx M.data lowestPositive alpha
  have massBound := tsum_bottomLocalizationCoefficient_le_of_earlier ctx M.data
    M.wellFormed lowestPositive ell.1 highest.le (Finset.mem_Icc.mp ell.2).2 h61
    bolConstant horizonTime gradientBound standing horizon
  have massFinite : mass < ∞ :=
    massBound.trans_lt (lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩)))
  let q := dyadicGaussianConstant gamma ^ M.data.incidence.endEdges.card
  have qFinite : q < ∞ :=
    lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top (dyadicGaussianConstant_ne_top gammaPositive))
  refine ⟨q * (mass * localBound), ENNReal.mul_lt_top qFinite
    (ENNReal.mul_lt_top massFinite localFinite), ?_⟩
  intro windows event eventMeasurable clockEvent
  let windowEvent := event ∩ clockEvent
  let factor := clockWordProduct selection d ctx.parameters.epsilon ctx.parameters.tau L windows
  have windowsMeasurable : MeasurableSet windowEvent :=
    eventMeasurable.inter (measurable_clock_event M.data ctx.parameters.epsilon windows)
  let sectorEvent := fun alpha : M.data.incidence.BottomEnd → (Fin d → ℤ) =>
    (windowEvent ∩ fullAllEdgeVelocityCap full d L) ∩
      chart ⁻¹' originalBottomCellSector ctx M.data lowestPositive alpha
  let J := fun (alpha : M.data.incidence.BottomEnd → (Fin d → ℤ))
      (n : ↥M.data.incidence.endEdges → ℕ) (omega : ↥selected → HardSphere.CollisionNormal d)
      (time : ↥selected → ℝ) (velocity : ↥selected → Velocity d) =>
    let theta := (terminalCoordinates selection d).symm
      (fun terminal => (time terminal, (omega terminal, velocity terminal)))
    normalizedUnweightedTracePairing selection choices full d ctx.parameters.epsilon theta
      (cappedSectorLiteralTest ctx M.data M.wellFormed full lowestPositive labels initialLinks
        alpha gamma selection choices orientations theta presentations windowEvent n L)
  let remainder := fun (alpha : M.data.incidence.BottomEnd → (Fin d → ℤ))
      (n : ↥M.data.incidence.endEdges → ℕ) =>
    ∫⁻ omega, Ybound n * clockBound * (⨆ time, ⨆ velocity, J alpha n omega time velocity) ∂normals
  have each (alpha : M.data.incidence.BottomEnd → (Fin d → ℤ))
      (n : ↥M.data.incidence.endEdges → ℕ) (omega : ↥selected → HardSphere.CollisionNormal d) :
      (⨆ time, ⨆ velocity, J alpha n omega time velocity) ≤
        bottomLocalizationCoefficient ctx M.data lowestPositive alpha * factor * tailBound := by
    refine iSup_le (fun time => iSup_le (fun velocity => ?_))
    exact capped_clock_word_sector_gain_bound ctx M.data M.wellFormed full lowestPositive
      labels initialLinks gamma comparison ell.1 highest.le (Finset.mem_Icc.mp ell.2).2
      h61 bolConstant horizonTime gradientBound standing horizon selection (by omega)
      ctx.parameters.epsilon_positive L nonnegative alpha windows choices orientations
      ((terminalCoordinates selection d).symm
        (fun terminal => (time terminal, (omega terminal, velocity terminal))))
      presentations event n
  have remainderBound (alpha : M.data.incidence.BottomEnd → (Fin d → ℤ))
      (n : ↥M.data.incidence.endEdges → ℕ) :
      remainder alpha n ≤ Ybound n * clockBound *
        (bottomLocalizationCoefficient ctx M.data lowestPositive alpha * factor * tailBound) *
          normals Set.univ := by
    calc
      _ ≤ ∫⁻ _omega, Ybound n * clockBound *
          (bottomLocalizationCoefficient ctx M.data lowestPositive alpha * factor * tailBound)
            ∂normals := lintegral_mono (fun omega => mul_le_mul' le_rfl (each alpha n omega))
      _ = _ := lintegral_const _
  have weighted (alpha : M.data.incidence.BottomEnd → (Fin d → ℤ))
      (n : ↥M.data.incidence.endEdges → ℕ) :
      half n * remainder alpha n ≤
        factor * bottomLocalizationCoefficient ctx M.data lowestPositive alpha * localBound := by
    calc
      _ ≤ half n * (Ybound n * clockBound *
          (bottomLocalizationCoefficient ctx M.data lowestPositive alpha * factor * tailBound) *
            normals Set.univ) := mul_le_mul' le_rfl (remainderBound alpha n)
      _ = (factor * bottomLocalizationCoefficient ctx M.data lowestPositive alpha) *
          ((half n * Ybound n) * clockBound * tailBound * normals Set.univ) := by ac_rfl
      _ ≤ _ := mul_le_mul' le_rfl
        (mul_le_mul' (mul_le_mul' (mul_le_mul' (polynomialBound n) le_rfl) le_rfl) le_rfl)
  have eachSource (alpha : M.data.incidence.BottomEnd → (Fin d → ℤ)) :
      schedule.definition73FullRegularAssociatedLIntegral full
        M.wellFormed.linePathWellFormed presentations ctx.parameters.epsilon
        ((sectorEvent alpha).indicator base) ≤
      q * (⨆ n : ↥M.data.incidence.endEdges → ℕ, half n * remainder alpha n) := by
    have measurableEvent : MeasurableSet (sectorEvent alpha) :=
      (windowsMeasurable.inter (measurableSet_fullAllEdgeVelocityCap full d L)).inter
        ((measurableSet_originalBottomCellSector ctx M.data lowestPositive alpha).preimage
          chart.measurable)
    have cutoff (state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence)
        (nonzero : (sectorEvent alpha).indicator base (chart.symm state) ≠ 0)
        (edge : M.data.incidence.Edge) : ‖(state.1 edge).2‖ ≤ L := by
      have member : chart.symm state ∈ sectorEvent alpha := by
        by_contra outside
        exact nonzero (Set.indicator_of_notMem outside _)
      have cap := member.1.2 edge
      change ‖((chart (chart.symm state)).1 edge).2‖ ≤ L at cap
      simpa only [chart.apply_symm_apply] using cap
    have sourceBound := (word shapes lowestPositive labels ctx.data.fA initialLinks
      (sectorEvent alpha) measurableEvent cutoff).2
    let originalJ := fun (n : ↥M.data.incidence.endEdges → ℕ)
        (omega : ↥selected → HardSphere.CollisionNormal d)
        (time : ↥selected → ℝ) (velocity : ↥selected → Velocity d) =>
      let theta := (terminalCoordinates selection d).symm
        (fun terminal => (time terminal, (omega terminal, velocity terminal)))
      normalizedUnweightedTracePairing selection choices full d ctx.parameters.epsilon theta
        (fun obs => if (parameterProjection selection d theta, obs.2) ∈
            readbackGraph selection choices orientations full d ctx.parameters.epsilon presentations
          then ({state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence |
            ∀ edge : ↥M.data.incidence.endEdges,
              ‖(state.1 edge.1).2‖ ≤ (2 : ℝ) ^ n edge}).indicator
            (fun state => (sectorEvent alpha).indicator base (chart.symm state) *
              ENNReal.ofReal (Real.exp (2 * gamma *
                ∑ bottom ∈ M.data.incidence.bottomEndEdges, ‖(state.1 bottom).2‖ ^ 2))) obs.2
          else 0)
    have sameJ : originalJ = J alpha := by
      funext n omega time velocity
      dsimp only [originalJ, J]
      apply congrArg (normalizedUnweightedTracePairing selection choices full d
        ctx.parameters.epsilon ((terminalCoordinates selection d).symm
          (fun terminal => (time terminal, (omega terminal, velocity terminal)))))
      exact original_capped_source_sector_test_eq ctx M.data M.wellFormed full lowestPositive
        labels initialLinks alpha gamma selection choices orientations
        ((terminalCoordinates selection d).symm
          (fun terminal => (time terminal, (omega terminal, velocity terminal))))
        presentations windowEvent n L
    change schedule.definition73FullRegularAssociatedLIntegral full
      M.wellFormed.linePathWellFormed presentations ctx.parameters.epsilon
      ((sectorEvent alpha).indicator base) ≤
      q * (⨆ n : ↥M.data.incidence.endEdges → ℕ, half n *
        (∫⁻ omega, Ybound n * clockBound *
          (⨆ time, ⨆ velocity, originalJ n omega time velocity) ∂normals)) at sourceBound
    rw [sameJ] at sourceBound
    exact sourceBound
  calc
    _ ≤ ∑' alpha : M.data.incidence.BottomEnd → (Fin d → ℤ),
        q * (factor * bottomLocalizationCoefficient ctx M.data lowestPositive alpha * localBound) :=
      ENNReal.tsum_le_tsum (fun alpha => (eachSource alpha).trans
        (mul_le_mul' le_rfl (iSup_le (weighted alpha))))
    _ = (q * factor * localBound) * mass := by
      calc
        _ = ∑' alpha : M.data.incidence.BottomEnd → (Fin d → ℤ),
            (q * factor * localBound) * bottomLocalizationCoefficient ctx M.data lowestPositive alpha :=
          tsum_congr (fun _ => by ac_rfl)
        _ = _ := ENNReal.tsum_mul_left
    _ = _ := by dsimp only [factor]; ac_rfl

end

end Boltzmann.Estimates.ActualClockWordSourceGain

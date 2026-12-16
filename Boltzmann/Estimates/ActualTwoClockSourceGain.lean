module

public import Boltzmann.Estimates.ActualTwoClockSectorGain
public import Boltzmann.Estimates.ActualCappedSourceSectorSum

/-!
# Two literal clock gains in the original capped source-sector sum

The original real-scale factory chooses one geometry before all sectors.
Its literal Y/clock bound is combined with the two actual normalKeep clock
gains, retaining the original source chart, initial links and epsilon.
The finite remainder is chosen before the later atom, both window exponents
and the measurable source event. No spatial coverage, cap removal, physical
goodness/count correspondence or sharp whole-word estimate is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualTwoClockSourceGain

open Classical MeasureTheory Boltzmann.Kinetic Boltzmann.Molecule Section10
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualNativeFreeSpine
open ActualMixedSelectedSpine ActualMixedSelectedSource ActualMixedSelectedTerminalMap
open ActualMixedUnweightedTrace ActualTerminalNamedAngularSource
open ActualMixedParameterReader ActualMixedParameterGraphMajorant
open ActualLiteralCapEvent ActualBottomSectorTrace ActualCappedSectorConsumer
open ActualBottomLocalizationWeights ActualEndDyadicSupremum
open ActualCappedSourceSectorIdentity ActualTwoClockSectorGain
open scoped ENNReal BigOperators

noncomputable section

private abbrev freeOutput {M N : MoleculeData} (deletion : ODeletion M N) : MoleculeData :=
  generalCutOutputData M deletion.sourceWellFormed
    (Finset.univ.erase deletion.site.atom) true

private abbrev normalThreeShape {M N : MoleculeData} (deletion : ODeletion M N) : Prop :=
  (generalCutOutputData M deletion.sourceWellFormed
    (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
      Finset.univ Finset.univ

/-- The sum of the actual original capped spatial-sector integrals, with
both literal original-clock windows, has the product of the exact two
native coefficients times one internally finite remainder. All factory
geometry and the remainder precede both exponents, the later atom and the
source event. Unselected terminal shapes are the original factory's ones. -/
theorem exists_original_two_normalKeep_clock_source_gain_bound {d : ℕ}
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
      {target secondTarget : MoleculeData} (first : ODeletion M.data target),
    let free₁ := freeOutput first
    ∀ (second : ODeletion free₁ secondTarget),
    let free₂ := freeOutput second
    ∀ (shape₁ : normalThreeShape first) (shape₂ : normalThreeShape second)
      (free : CutTree free₂ (generalCutOutputData_wellFormed free₁ second.sourceWellFormed
        (Finset.univ.erase second.site.atom) true)) (next : Selection free),
    let middle := Selection.normalKeep second shape₂ free next
    let selection := Selection.normalKeep first shape₁ _ middle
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
    let coefficient := fun upsilon : ℝ =>
      ENNReal.ofReal (2 * L) * ENNReal.ofReal (2 * ctx.parameters.epsilon ^ upsilon) *
        HardSphere.collisionSphereMeasure d Set.univ *
        volume (Metric.closedBall (0 : Velocity d) L)
    ∃ bound : ℝ≥0∞, bound < ∞ ∧
      ∀ (later : free₂.incidence.Atom) (upsilon₁ upsilon₂ : ℝ)
        (event : Set (Definition73RealAssociatedVariables d M.data.incidence)),
      MeasurableSet event →
      let j₁ := fun atom : free₁.incidence.Atom =>
        (generalCutOutputAtomEquiv M.data first.sourceWellFormed
          (Finset.univ.erase first.site.atom) true atom).val
      let j₂ := fun atom : free₂.incidence.Atom =>
        (generalCutOutputAtomEquiv free₁ second.sourceWellFormed
          (Finset.univ.erase second.site.atom) true atom).val
      let window₁ : Set (Definition73RealAssociatedVariables d M.data.incidence) :=
        {input | |input.2 first.site.atom - input.2 (j₁ second.site.atom)| ≤
          ctx.parameters.epsilon ^ upsilon₁}
      let window₂ : Set (Definition73RealAssociatedVariables d M.data.incidence) :=
        {input | |input.2 (j₁ second.site.atom) - input.2 (j₁ (j₂ later))| ≤
          ctx.parameters.epsilon ^ upsilon₂}
      (∑' alpha : M.data.incidence.BottomEnd → (Fin d → ℤ),
        schedule.definition73FullRegularAssociatedLIntegral full
          M.wellFormed.linePathWellFormed presentations ctx.parameters.epsilon
          (((((event ∩ window₁) ∩ window₂) ∩ fullAllEdgeVelocityCap full d L) ∩
            chart ⁻¹' originalBottomCellSector ctx M.data lowestPositive alpha).indicator base)) ≤
        (coefficient upsilon₁ * coefficient upsilon₂) * bound := by
  intro c A epsilon0 scales small ell M lowest highest crossings componentClusters
    clusterParticles clusterRecollisions clauseC presentations gamma gammaLower gammaUpper
    comparison h61 bolConstant horizonTime gradientBound standing horizon target secondTarget
    first free₁ second free₂ shape₁ shape₂ free next middle selection full schedule shapes
    labels initialLinks lowestPositive chart base L coefficient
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
  obtain ⟨tailBound, tailFinite, gain⟩ := exists_two_normalKeep_clock_sector_gain_bound
    first second ctx full lowestPositive labels initialLinks gamma comparison
    ell.1 highest.le (Finset.mem_Icc.mp ell.2).2 h61 bolConstant horizonTime gradientBound
    standing horizon shape₁ shape₂ free next (by omega) ctx.parameters.epsilon_positive L nonnegative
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
  intro later upsilon₁ upsilon₂ event eventMeasurable j₁ j₂ window₁ window₂
  let windows := (event ∩ window₁) ∩ window₂
  let factor := coefficient upsilon₁ * coefficient upsilon₂
  have firstMeasurable : MeasurableSet window₁ :=
    measurableSet_le
      (((measurable_pi_apply first.site.atom).comp measurable_snd).sub
        ((measurable_pi_apply (j₁ second.site.atom)).comp measurable_snd)).abs measurable_const
  have secondMeasurable : MeasurableSet window₂ :=
    measurableSet_le
      (((measurable_pi_apply (j₁ second.site.atom)).comp measurable_snd).sub
        ((measurable_pi_apply (j₁ (j₂ later))).comp measurable_snd)).abs measurable_const
  have windowsMeasurable : MeasurableSet windows :=
    (eventMeasurable.inter firstMeasurable).inter secondMeasurable
  let sectorEvent := fun alpha : M.data.incidence.BottomEnd → (Fin d → ℤ) =>
    (windows ∩ fullAllEdgeVelocityCap full d L) ∩
      chart ⁻¹' originalBottomCellSector ctx M.data lowestPositive alpha
  let J := fun (alpha : M.data.incidence.BottomEnd → (Fin d → ℤ))
      (n : ↥M.data.incidence.endEdges → ℕ) (omega : ↥selected → HardSphere.CollisionNormal d)
      (time : ↥selected → ℝ) (velocity : ↥selected → Velocity d) =>
    let theta := (terminalCoordinates selection d).symm
      (fun terminal => (time terminal, (omega terminal, velocity terminal)))
    normalizedUnweightedTracePairing selection choices full d ctx.parameters.epsilon theta
      (cappedSectorLiteralTest ctx M.data M.wellFormed full lowestPositive labels initialLinks
        alpha gamma selection choices orientations theta presentations windows n L)
  let remainder := fun (alpha : M.data.incidence.BottomEnd → (Fin d → ℤ))
      (n : ↥M.data.incidence.endEdges → ℕ) =>
    ∫⁻ omega, Ybound n * clockBound * (⨆ time, ⨆ velocity, J alpha n omega time velocity) ∂normals
  have each (alpha : M.data.incidence.BottomEnd → (Fin d → ℤ))
      (n : ↥M.data.incidence.endEdges → ℕ) (omega : ↥selected → HardSphere.CollisionNormal d) :
      (⨆ time, ⨆ velocity, J alpha n omega time velocity) ≤
        bottomLocalizationCoefficient ctx M.data lowestPositive alpha * factor * tailBound := by
    refine iSup_le (fun time => iSup_le (fun velocity => ?_))
    exact gain alpha choices orientations
      ((terminalCoordinates selection d).symm
        (fun terminal => (time terminal, (omega terminal, velocity terminal))))
      presentations event n later upsilon₁ upsilon₂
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
        presentations windows n L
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

end Boltzmann.Estimates.ActualTwoClockSourceGain

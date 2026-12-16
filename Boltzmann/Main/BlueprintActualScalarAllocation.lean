module

public import Boltzmann.Main.BlueprintTheoremOneContract
public import Boltzmann.Estimates.PageSixtyTwoCommonStepThreeLogRate
public import Boltzmann.Estimates.PageSixtyTwoCommonStepFourRate
public import Boltzmann.Estimates.PageSixtyTwoCommonStepFourLogRate
public import Boltzmann.Estimates.PageSixtyTwoFinalRateAbsorption

/-!
# The actual five-term scalar allocation at a fixed payment width

This is the scalar producer for `BlueprintActualTerminalProducers.scalarAllocation`.
It consumes the context-free page-62 logarithmic absorbers and the proved
fixed-width actual residual budget. The original parameter record, natural
terminal cap, physical tau and all five named budgets remain unchanged.
Dimension, layer count, Delta, beta, amplitude and C14 precede epsilon0;
the actual parameter slice and particle number vary afterward. No class rate,
native estimate or correlation bound is assumed or produced here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.BlueprintActualScalarAllocation

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Estimates
open Section6ActualResidualPaymentWidth
open scoped ENNReal BigOperators

noncomputable section

private theorem complement_card {s : ℕ} (H : PaperLabelSubset s) :
    Fintype.card {label : PaperParticleLabel s // label.1 ∉ H.1} = s - H.1.card := by
  let e : {label : PaperParticleLabel s // label.1 ∈ H.1} ≃ {n : ℕ // n ∈ H.1} :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun n => ⟨⟨n.1, (Finset.mem_powerset.mp H.2) n.2⟩, n.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_subtype_compl (fun label : PaperParticleLabel s => label.1 ∈ H.1),
    Fintype.card_congr (paperParticleLabelEquivFin s), Fintype.card_fin,
    Fintype.card_congr e, Fintype.card_coe]

private theorem initial_source_eq_base (d : ℕ) :
    initialLinkUpsilon d / 3 = mainEstimateBaseExponent d := by
  unfold initialLinkUpsilon mainEstimateBaseExponent
  rw [← Real.rpow_intCast]
  calc
    (3 : ℝ) ^ (((-(d : ℤ) - 1 : ℤ) : ℝ)) / 3 =
        (3 : ℝ) ^ (((-(d : ℤ) - 1 : ℤ) : ℝ) - 1) := by
      rw [Real.rpow_sub_one (by norm_num)]
    _ = _ := by
      congr 1
      push_cast
      ring

private theorem terminal_gap {d : ℕ} (parameters : Proposition325Parameters) (beta : ℝ) :
    blueprintOneParticleGap (d := d) parameters beta =
      (volume (Metric.closedBall (0 : Position d) (Real.sqrt (d : ℝ))) *
        gaussianMass (9 * beta / 20) d) *
        ENNReal.ofReal (parameters.epsilon ^ (9 / 10 * paperThetaZero d)) := by
  unfold blueprintOneParticleGap
  rw [layerBeta_last, layerTheta_last]
  ac_rfl

private theorem cumulant_binomial {d : ℕ} (parameters : Proposition325Parameters)
    (beta C14 : ℝ) (s : ℕ) :
    blueprintCumulantBudget (d := d) parameters beta C14 s ≤
      ENNReal.ofReal (parameters.epsilon ^ (initialLinkUpsilon d / 3)) *
        (1 + blueprintOneParticleGap (d := d) parameters beta +
          ENNReal.ofReal (parameters.epsilon ^ C14⁻¹)) ^ s := by
  calc
    _ = ∑ H ∈ Finset.univ.filter (fun H : PaperLabelSubset s => H.1.Nonempty),
        ENNReal.ofReal (parameters.epsilon ^
          (initialLinkUpsilon d / 3 + C14⁻¹ * (H.1.card : ℝ))) *
          (1 + blueprintOneParticleGap (d := d) parameters beta) ^
            Fintype.card {label : PaperParticleLabel s // label.1 ∉ H.1} := by
      unfold blueprintCumulantBudget
      apply Finset.sum_congr rfl
      intro H _
      rw [complement_card]
      congr 2
      ring
    _ ≤ _ := stepFourNonemptySubsetSum_le_binomial parameters.epsilon_positive _

private theorem overlap_log_majorant {d : ℕ} (parameters : Proposition325Parameters)
    (beta A : ℝ) (s : ℕ) (cap : s ≤ parameters.A parameters.L) :
    blueprintOverlapBudget (d := d) parameters beta A s ≤
      ((ENNReal.ofReal A * ENNReal.ofReal ((Real.pi / (2 * beta)) ^ ((d : ℝ) / 2))) *
        euclideanBallVolumeConstant d) *
        ENNReal.ofReal (|Real.log parameters.epsilon| ^ (2 : ℝ)) *
        ENNReal.ofReal (parameters.epsilon ^ (d : ℝ)) := by
  have capReal : (s : ℝ) ≤ |Real.log parameters.epsilon| :=
    (by exact_mod_cast cap : (s : ℝ) ≤ parameters.A parameters.L).trans
      parameters.A_terminal_cast_le_log
  have capENN : (s : ℝ≥0∞) ≤ ENNReal.ofReal |Real.log parameters.epsilon| := by
    simpa using ENNReal.ofReal_le_ofReal capReal
  have logPower : ENNReal.ofReal (|Real.log parameters.epsilon| ^ (2 : ℝ)) =
      ENNReal.ofReal |Real.log parameters.epsilon| ^ 2 := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
    exact ENNReal.rpow_natCast _ 2
  have epsilonPower : ENNReal.ofReal (parameters.epsilon ^ (d : ℝ)) =
      ENNReal.ofReal parameters.epsilon ^ d := by
    rw [← ENNReal.ofReal_rpow_of_pos parameters.epsilon_positive]
    exact ENNReal.rpow_natCast _ d
  rw [logPower, epsilonPower]
  calc
    _ = ((ENNReal.ofReal A * ENNReal.ofReal ((Real.pi / (2 * beta)) ^ ((d : ℝ) / 2))) *
        euclideanBallVolumeConstant d) * (s : ℝ≥0∞) ^ 2 *
          ENNReal.ofReal parameters.epsilon ^ d := by
      unfold blueprintOverlapBudget
      ac_rfl
    _ ≤ _ := by gcongr

/-- A fixed numerical Delta supplies the exact five-term scalar allocation
for every compatible actual parameter slice and every natural terminal cap. -/
theorem exists_pos_blueprintActualScalarAllocation_fixedPaymentWidth
    (d L : ℕ) (paymentWidth : PositiveLayerWidth) (beta A C14 : ℝ)
    (hd : 2 ≤ d) (positiveLayers : 1 ≤ L)
    (paymentSmall : (paymentWidth.1 : ℝ) < 1)
    (positiveBeta : 0 < beta) (positiveC14 : 0 < C14) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ parameters : Proposition325Parameters,
        parameters.DimensionCompatible d → parameters.L = L →
        parameters.epsilon ≤ epsilon0 →
        ∀ s : ℕ, s ≤ parameters.A parameters.L →
          ENNReal.ofReal (parameters.epsilon ^ mainEstimateBaseExponent d) +
            blueprintResidualBudget (d := d) parameters paymentWidth +
              blueprintCumulantBudget (d := d) parameters beta C14 s +
                blueprintTensorBudget (d := d) parameters beta s +
                  blueprintOverlapBudget (d := d) parameters beta A s ≤
                    ENNReal.ofReal (parameters.epsilon ^ paperTheta d) := by
  let rate : ℝ := 3 / 4 * paperThetaZero d
  let constant : ℝ≥0∞ := volume (Metric.closedBall (0 : Position d) (Real.sqrt (d : ℝ))) *
    gaussianMass (9 * beta / 20) d
  have constantFinite : constant ≠ ⊤ := ENNReal.mul_ne_top measure_closedBall_lt_top.ne
    (gaussianMass_ne_top (by nlinarith : 0 < 9 * beta / 20) d)
  have thetaPositive := paperThetaZero_pos d
  have sourcePositive : 0 < 9 / 10 * paperThetaZero d := mul_pos (by norm_num) thetaPositive
  have sourceGap : rate < 9 / 10 * paperThetaZero d := by dsimp [rate]; nlinarith
  have baseComparison : paperThetaZero d ≤ mainEstimateBaseExponent d := by
    unfold paperThetaZero mainEstimateBaseExponent
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith
  have baseGap : rate < initialLinkUpsilon d / 3 := by
    rw [initial_source_eq_base]
    dsimp [rate]
    linarith
  have dimensionGap : rate < (d : ℝ) := by
    have thetaSmall : paperThetaZero d < 1 := by
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have twoDimension : (2 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [rate]
    linarith
  have paperGap : paperThetaZero d / 2 < rate := by dsimp [rate]; linarith
  obtain ⟨epsilonResidual, residualPositive, residualBound⟩ :=
    exists_pos_actualResidualPaymentBudget_le_epsilonPower
      d L paymentWidth rate hd positiveLayers paymentSmall
  obtain ⟨epsilonTensor, tensorPositive, tensorBound⟩ :=
    exists_pos_terminalTensorLogCap_le_epsilonPower constant constantFinite sourcePositive sourceGap
  obtain ⟨epsilonCumulant, cumulantPositive, cumulantBound⟩ :=
    exists_pos_logCap_twoGapBinomial_le_epsilonPower constant 1 constantFinite ENNReal.one_ne_top
      sourcePositive (inv_pos.mpr positiveC14) baseGap
  let overlapConstant : ℝ≥0∞ :=
    (ENNReal.ofReal A * ENNReal.ofReal ((Real.pi / (2 * beta)) ^ ((d : ℝ) / 2))) *
      euclideanBallVolumeConstant d
  have overlapFinite : overlapConstant ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  obtain ⟨epsilonOverlap, overlapPositive, overlapBound⟩ :=
    exists_pos_ennreal_const_mul_absLog_rpow_mul_rpow_le_rpow
      overlapConstant overlapFinite 2 (d : ℝ) rate dimensionGap
  obtain ⟨epsilonSum, sumPositive, sumBound⟩ :=
    exists_pos_finalLayerAllocatedPowers_le_paperTheta d paperGap paperGap paperGap paperGap
  let epsilon0 : ℝ := min epsilonResidual
    (min epsilonTensor (min epsilonCumulant (min epsilonOverlap epsilonSum)))
  refine ⟨epsilon0, lt_min residualPositive
    (lt_min tensorPositive (lt_min cumulantPositive (lt_min overlapPositive sumPositive))), ?_⟩
  intro parameters compatible layers small s cap
  have smallResidual := small.trans (min_le_left _ _)
  have smallTensor := small.trans ((min_le_right _ _).trans (min_le_left _ _))
  have smallCumulant := small.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have smallOverlap := small.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have smallSum := small.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  have capReal : (s : ℝ) ≤ |Real.log parameters.epsilon| :=
    (by exact_mod_cast cap : (s : ℝ) ≤ parameters.A parameters.L).trans
      parameters.A_terminal_cast_le_log
  have residual : blueprintResidualBudget (d := d) parameters paymentWidth ≤
      ENNReal.ofReal (parameters.epsilon ^ rate) :=
    residualBound parameters compatible layers smallResidual
  have tensor : blueprintTensorBudget (d := d) parameters beta s ≤
      ENNReal.ofReal (parameters.epsilon ^ rate) := by
    simpa only [blueprintTensorBudget, terminal_gap, constant] using
      tensorBound parameters.epsilon parameters.epsilon_positive smallTensor s capReal
  have cumulant : blueprintCumulantBudget (d := d) parameters beta C14 s ≤
      ENNReal.ofReal (parameters.epsilon ^ rate) := by
    apply (cumulant_binomial parameters beta C14 s).trans
    simpa only [terminal_gap, constant, one_mul] using
      cumulantBound parameters.epsilon parameters.epsilon_positive smallCumulant s capReal
  have overlap : blueprintOverlapBudget (d := d) parameters beta A s ≤
      ENNReal.ofReal (parameters.epsilon ^ rate) :=
    (overlap_log_majorant parameters beta A s cap).trans
      (overlapBound parameters.epsilon parameters.epsilon_positive smallOverlap)
  calc
    _ ≤ ENNReal.ofReal (parameters.epsilon ^ mainEstimateBaseExponent d) +
        ENNReal.ofReal (parameters.epsilon ^ rate) +
          ENNReal.ofReal (parameters.epsilon ^ rate) +
            ENNReal.ofReal (parameters.epsilon ^ rate) +
              ENNReal.ofReal (parameters.epsilon ^ rate) := by
      exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl residual) cumulant) tensor) overlap
    _ ≤ _ := by
      simpa only [paperTheta_eq_paperThetaZero_div_two] using
        sumBound parameters.epsilon parameters.epsilon_positive smallSum

end

end Boltzmann.Main.BlueprintActualScalarAllocation

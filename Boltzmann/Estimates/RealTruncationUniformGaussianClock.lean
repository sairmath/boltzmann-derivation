module

public import Boltzmann.Estimates.RealTruncationGaussianClock
public import Boltzmann.Estimates.Section10RealScaleTruncationSize
public import Boltzmann.Estimates.ActualCrossingLogThreshold
public import Boltzmann.Estimates.ActualRhoLogAbsorption

/-!
# Uniform original real truncation Gaussian and clock estimates

The original exceptional-top source supplies the constructive common
prefactor, with the proved 2 Gamma cluster-rank cap. The already proved
original truncation atom bound supplies its logarithmic clock input.
Existing crossing-threshold and rho-loss absorption theorems yield one
uniform atom constant, logarithmic exponent and positive epsilon threshold.
They precede the actual scales, original molecule, all velocities and all
omitted original clocks. The same B controls both inequalities.

Only constants depending on the original fixed parameters occur. No top
B/D clause, regular-F membership, supplied size/count estimate, changed
rho or analytic conclusion is assumed. This is a Gaussian/clock supplier,
not the full geometric associated-integral estimate or Proposition 6.3.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RealTruncationUniformGaussianClock
open Classical MeasureTheory Section10
open scoped ENNReal BigOperators
noncomputable section

/-- Uniform constants for the SAME original truncation prefactor and its
whole family of omitted-clock bounds, using the original real scales. -/
theorem original_real_scale_common_prefactor
    (d layers Gamma : ℕ) (dimension : 2 ≤ d)
    (tau : PositiveLayerWidth) (Cv : ℝ) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let A := c * (1 + 8 * ((2 * Gamma : ℕ) : ℝ))
    let C := Real.exp (64 * A ^ 3) * c
    let K : ℝ := ((layers + (((10 * d) ^ 2) ^ layers * (1 + 20 * d) + 3) + 2 : ℕ) : ℝ)
    let Cstar := max (max 0 Cv + 2) (K + 1)
    let epsilon0 := min (Real.exp (-((Gamma : ℝ) + 2)))
      (Real.exp (-max 3 (max (Real.exp ((2 * A) ^ 3 * (2 * (layers : ℝ)) ^ 2))
        (tau.1 : ℝ)⁻¹)))
    1 ≤ C ∧ 0 ≤ Cstar ∧ 0 < epsilon0 ∧
      ∀ (scales : RealScaleSequence), scales.dimension = d → scales.layers = layers →
        0 < scales.epsilon → scales.epsilon ≤ epsilon0 →
        ∀ (ell : PositiveCumulantLayerIndex scales.layers) (M : LabeledMolecule),
          RealScaleTruncationFClauses scales Gamma ell M →
          ∀ (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
            (gamma : ℝ), |Real.log scales.epsilon|⁻¹ ≤ gamma → gamma ≤ 1 →
            ∃ B : ℝ, 1 ≤ B ∧
              (∀ velocity : M.data.incidence.Edge → Velocity d,
                (∀ edge, ‖velocity edge‖ ≤ |Real.log scales.epsilon| ^ Cv) →
                (∀ atom : M.data.incidence.Atom,
                  ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
                    ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
                    ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
                      ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2) →
                (∀ atom : M.data.incidence.Atom, M.data.incidence.atomKind atom = .O →
                  ∀ slot : Fin 2, velocity ((presentations atom).bottomEdgeAtSlot slot) =
                    velocity ((presentations atom).topEdgeAtSlot slot)) →
                (∏ atom : M.data.incidence.Atom,
                  (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
                    velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
                  B * Real.exp (gamma *
                    ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖velocity edge‖ ^ 2)) ∧
              ∀ omitted : Finset M.data.incidence.Atom,
                ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
                  M.data.layers tau omitted) ≤
                  ENNReal.ofReal (((Real.sqrt gamma)⁻¹ * C * (tau.1 : ℝ)) ^
                    M.data.incidence.atomCount * |Real.log scales.epsilon| ^
                      (Cstar * ((M.definition71Rho : ℝ) + (omitted.card : ℝ)))) := by
  let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
  let A := c * (1 + 8 * ((2 * Gamma : ℕ) : ℝ))
  let K : ℝ := ((layers + (((10 * d) ^ 2) ^ layers * (1 + 20 * d) + 3) + 2 : ℕ) : ℝ)
  have cOne : 1 ≤ c := by
    dsimp only [c]
    linarith [ActualAncestorWeightSummability.ancestorWeightConstant_nonneg]
  have aNonnegative : 0 ≤ A := mul_nonneg (zero_le_one.trans cOne) (by positivity)
  have expOne : 1 ≤ Real.exp (64 * A ^ 3) :=
    Real.one_le_exp (mul_nonneg (by norm_num) (pow_nonneg aNonnegative _))
  have kNonnegative : 0 ≤ K := Nat.cast_nonneg _
  dsimp only
  refine ⟨one_le_mul_of_one_le_of_one_le expOne cOne,
    (by have := le_max_right (max 0 Cv + 2) (K + 1); linarith),
    lt_min (Real.exp_pos _) (Real.exp_pos _), ?_⟩
  intro scales dimensionEq layersEq epsilonPositive epsilonSmall ell M source
    presentations gamma gammaLower gammaUpper
  let L := |Real.log scales.epsilon|
  have sourceSmall : (Gamma : ℝ) + 2 ≤ L := by
    have bound : scales.epsilon ≤ Real.exp (-((Gamma : ℝ) + 2)) :=
      epsilonSmall.trans (min_le_left _ _)
    have logBound := (Real.log_le_iff_le_exp epsilonPositive).mpr bound
    exact (by linarith : (Gamma : ℝ) + 2 ≤ -Real.log scales.epsilon).trans (neg_le_abs _)
  have clockSmall : scales.epsilon ≤ Real.exp
      (-max 3 (max (Real.exp ((2 * A) ^ 3 * (2 * (layers : ℝ)) ^ 2))
        (tau.1 : ℝ)⁻¹)) := epsilonSmall.trans (min_le_right _ _)
  have layerCount : Fintype.card (AtomLayer M.data.layers.bounds) ≤ layers := by
    change Fintype.card {n : ℕ // n ∈ Finset.Icc M.data.layers.bounds.ellLo
      M.data.layers.bounds.ellHi} ≤ layers
    rw [Fintype.card_coe, Nat.card_Icc, source.lowest, source.highest]
    have ellBound := (Finset.mem_Icc.mp ell.2).2
    omega
  have threshold := ActualCrossingLogThreshold.original_crossing_and_width_le_log_of_small
    A (tau.1 : ℝ) scales.epsilon aNonnegative
      (Fintype.card (AtomLayer M.data.layers.bounds)) layers layerCount
        epsilonPositive clockSmall
  have large : 3 ≤ L := threshold.1
  have lPositive : 0 < L := by linarith
  have oneLeL : 1 ≤ L := by linarith
  have gammaPositive : 0 < gamma := (inv_pos.mpr lPositive).trans_le gammaLower
  have dimensionLower : 1 ≤ scales.dimension := by omega
  have sizeEq : scales.sizeExponent =
      layers + (((10 * d) ^ 2) ^ layers * (1 + 20 * d) + 3) + 2 := by
    simp only [RealScaleSequence.sizeExponent, RealScaleSequence.layerExponent,
      RealScaleSequence.maximalExponent, dimensionEq, layersEq]
  have atomBound : (M.data.incidence.atomCount : ℝ) ≤ L ^ K := by
    have bound := realScaleTruncationF_atomCount_cast_le_log_pow
      scales dimensionLower Gamma sourceSmall ell M source
    rw [sizeEq] at bound
    simpa only [K, Real.rpow_natCast] using bound
  obtain ⟨B, bOne, velocities, clocks⟩ :=
    source.exists_gaussian_clock_prefactor presentations tau (L ^ Cv)
      (Real.rpow_nonneg lPositive.le Cv) gamma gammaPositive gammaUpper
  refine ⟨B, bOne, velocities d, ?_⟩
  intro omitted
  have estimate := clocks L K oneLeL kNonnegative atomBound threshold.2.2 omitted
  let G := Real.exp ((2 * A) ^ 3 /
    (1 / (2 * (Fintype.card (AtomLayer M.data.layers.bounds) : ℝ))) ^ 2)
  let scale := (Real.sqrt gamma)⁻¹ * Real.exp (64 * A ^ 3) * c * (tau.1 : ℝ)
  have scaleNonnegative : 0 ≤ scale := by
    dsimp only [scale]
    exact mul_nonneg (mul_nonneg (mul_nonneg
      (inv_nonneg.mpr (Real.sqrt_nonneg gamma)) (Real.exp_pos _).le)
        (zero_le_one.trans cOne)) (NNReal.coe_nonneg tau.1)
  have absorbed := ActualRhoLogAbsorption.residual_product_le_rho_omission_rpow
    L Cv K G M.definition71Rho M.definition71Rho M.definition71Rho omitted.card
      large (Real.exp_pos _).le threshold.2.1 le_rfl le_rfl
  calc
    _ ≤ ENNReal.ofReal ((1 + 2 * L ^ Cv) ^ M.definition71Rho *
        G ^ M.definition71Rho * scale ^ M.data.incidence.atomCount *
          L ^ ((K + 1) * (omitted.card : ℝ))) := estimate
    _ = ENNReal.ofReal (scale ^ M.data.incidence.atomCount *
        ((1 + 2 * L ^ Cv) ^ M.definition71Rho * G ^ M.definition71Rho *
          L ^ ((K + 1) * (omitted.card : ℝ)))) := by congr 1; ring
    _ ≤ ENNReal.ofReal (scale ^ M.data.incidence.atomCount *
        L ^ (max (max 0 Cv + 2) (K + 1) *
          ((M.definition71Rho : ℝ) + (omitted.card : ℝ)))) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left absorbed
        (pow_nonneg scaleNonnegative _))
    _ = _ := by
      dsimp only [scale, c, A, K, L]
      congr 3
      ring

end
end Boltzmann.Molecule.RealTruncationUniformGaussianClock

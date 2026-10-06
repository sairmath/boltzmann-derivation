module

public import Boltzmann.Estimates.ActualRhoGammaGaussianClock

/-!
# Point 3: the actual T input supplies the Gaussian and clock prefactor

Original exact T membership supplies every source clause used by the
existing Proposition 9.8 estimate. There is one physical layer, with its
original auxiliary forest and cluster recollision cap. No forest, product
estimate or projected-clock bound is added as an input. The prescribed
choice gamma = beta/(10^5 L) is used, and L*tau <= T absorbs its square-root
layer loss into the original time factor. This is the original, pre-split
velocity/clock estimate needed by the Section 14 subleading integral.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory
open scoped ENNReal BigOperators
noncomputable section

private def section14TSourceParameters (p : MoleculeData.Definition320TParameters) :
    MoleculeData.Definition320Parameters where
  ell := p.ell
  ell_positive := p.ell_positive
  L := p.L
  ell_le_L := p.ell_le_L
  particleCap _ := p.particleCap
  clusterCap _ := p.clusterCap
  recollisionCap := p.recollisionCap

private theorem exactT_layer_eq_top {p : MoleculeData.Definition320TParameters}
    {M : LabeledMolecule} (member : MoleculeData.ExactIsTRepresentative p M)
    (layer : AtomLayer M.data.layers.bounds) : layer = M.data.layers.bounds.top := by
  apply Subtype.ext
  change layer.val = M.data.layers.bounds.ellHi
  have lower := layer.lower_le
  have upper := layer.le_upper
  have same := member.1.trans member.2.1.symm
  omega

private theorem exactT_source_clauses {p : MoleculeData.Definition320TParameters}
    {M : LabeledMolecule} (member : MoleculeData.ExactIsTRepresentative p M) :
    (∀ layer : AtomLayer M.data.layers.bounds, MoleculeData.ExactDefinition320ClauseAAt
      (section14TSourceParameters p) M.data M.wellFormed layer) ∧
      M.data.ExactDefinition320ClauseC M.wellFormed := by
  refine ⟨?_, ?_, member.2.2.2.2.2.2.2⟩
  · intro layer
    rw [exactT_layer_eq_top member layer]
    exact member.2.2.2.2.1
  · intro layer
    rw [exactT_layer_eq_top member layer]
    exact member.2.2.2.2.2.2.1

private theorem subleading_clock_scale {L : ℕ} {beta T : ℝ}
    (tau : PositiveLayerWidth) (timeBudget : (L : ℝ) * (tau.1 : ℝ) ≤ T)
    (betaPositive : 0 < beta) :
    (tau.1 : ℝ) / Real.sqrt (beta / (100000 * (L : ℝ))) ≤
      Real.sqrt (100000 * T / beta) * Real.sqrt (tau.1 : ℝ) := by
  have timeNonnegative : 0 ≤ T :=
    (mul_nonneg (Nat.cast_nonneg _) (NNReal.coe_nonneg _)).trans timeBudget
  have inside : (tau.1 : ℝ) ^ 2 / (beta / (100000 * (L : ℝ))) ≤
      (100000 * T / beta) * (tau.1 : ℝ) := by
    calc
      _ = (100000 / beta) * (tau.1 : ℝ) * ((L : ℝ) * (tau.1 : ℝ)) := by field_simp
      _ ≤ (100000 / beta) * (tau.1 : ℝ) * T :=
        mul_le_mul_of_nonneg_left timeBudget (by positivity)
      _ = _ := by ring
  calc
    _ = Real.sqrt ((tau.1 : ℝ) ^ 2 / (beta / (100000 * (L : ℝ)))) := by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg _)]
    _ ≤ Real.sqrt ((100000 * T / beta) * (tau.1 : ℝ)) := Real.sqrt_le_sqrt inside
    _ = _ := Real.sqrt_mul (by positivity) _

/-- Actual T membership alone supplies the structural source hypotheses
for a common original velocity/clock prefactor. The prescribed gamma loss
is absorbed by L*tau <= T, retaining the original rho and omitted clocks. -/
theorem section14_exactT_subleading_velocity_clock
    (p : MoleculeData.Definition320TParameters) (M : LabeledMolecule)
    (member : MoleculeData.ExactIsTRepresentative p M)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {beta T : ℝ} (betaPositive : 0 < beta)
    (betaUpper : beta ≤ 100000 * (p.L : ℝ))
    (timeBudget : (p.L : ℝ) * (tau.1 : ℝ) ≤ T)
    (speed : ℝ) (speedNonnegative : 0 ≤ speed) :
    let gamma := beta / (100000 * (p.L : ℝ))
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let A := c * (1 + 8 * (p.recollisionCap : ℝ))
    let C := Real.exp (64 * A ^ 3) * c
    ∃ B : ℝ, 1 ≤ B ∧
      (∀ (d : ℕ) (velocity : M.data.incidence.Edge → Velocity d),
        (∀ edge, ‖velocity edge‖ ≤ speed) →
        (∀ atom : M.data.incidence.Atom,
          ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
              ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
            ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
              ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2) →
        (∀ atom : M.data.incidence.Atom, M.data.incidence.atomKind atom = .O → ∀ slot : Fin 2,
          velocity ((presentations atom).bottomEdgeAtSlot slot) =
            velocity ((presentations atom).topEdgeAtSlot slot)) →
        (∏ atom : M.data.incidence.Atom,
          (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
            velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
          B * Real.exp (gamma * ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖velocity edge‖ ^ 2)) ∧
      ∀ (scale K : ℝ), 1 ≤ scale → 0 ≤ K →
        (M.data.incidence.atomCount : ℝ) ≤ scale ^ K → (tau.1 : ℝ)⁻¹ ≤ scale →
        ∀ omitted : Finset M.data.incidence.Atom,
          ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
            M.data.layers tau omitted) ≤
            ENNReal.ofReal ((1 + 2 * speed) ^ M.definition71Rho *
              (Real.exp (32 * A ^ 3)) ^ M.definition71Rho *
              (C * Real.sqrt (100000 * T / beta) * Real.sqrt (tau.1 : ℝ)) ^ M.data.incidence.atomCount *
              scale ^ ((K + 1) * (omitted.card : ℝ))) := by
  dsimp only
  let gamma := beta / (100000 * (p.L : ℝ))
  let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
  let A := c * (1 + 8 * (p.recollisionCap : ℝ))
  let C := Real.exp (64 * A ^ 3) * c
  have layersPositive : (0 : ℝ) < p.L := by exact_mod_cast lt_of_lt_of_le p.ell_positive p.ell_le_L
  have gammaPositive : 0 < gamma := div_pos betaPositive (by positivity)
  have gammaUpper : gamma ≤ 1 := (div_le_one (by positivity)).mpr betaUpper
  have clauses := exactT_source_clauses member
  obtain ⟨B, bOne, velocityBound, clockBound⟩ :=
    ActualRhoGammaGaussianClock.exists_rho_gamma_gaussian_clock_prefactor M (section14TSourceParameters p)
      clauses.1 clauses.2 presentations tau speed speedNonnegative gamma gammaPositive gammaUpper
  have layerCard : Fintype.card (AtomLayer M.data.layers.bounds) = 1 := by
    letI : Unique (AtomLayer M.data.layers.bounds) :=
      ⟨⟨M.data.layers.bounds.top⟩, exactT_layer_eq_top member⟩
    exact Fintype.card_unique
  have cNonnegative : 0 ≤ c := by
    dsimp only [c]
    linarith [ActualAncestorWeightSummability.ancestorWeightConstant_nonneg]
  have constantNonnegative : 0 ≤ C := mul_nonneg (Real.exp_pos _).le cNonnegative
  have scaleBound : (Real.sqrt gamma)⁻¹ * C * (tau.1 : ℝ) ≤
      C * Real.sqrt (100000 * T / beta) * Real.sqrt (tau.1 : ℝ) := by
    calc
      _ = C * ((tau.1 : ℝ) / Real.sqrt gamma) := by ring
      _ ≤ C * (Real.sqrt (100000 * T / beta) * Real.sqrt (tau.1 : ℝ)) :=
        mul_le_mul_of_nonneg_left (subleading_clock_scale tau timeBudget betaPositive) constantNonnegative
      _ = _ := by ring
  refine ⟨B, bOne, velocityBound, ?_⟩
  intro scale K scaleOne kNonnegative atomBound inverseWidth omitted
  have clocks := clockBound scale K scaleOne kNonnegative atomBound inverseWidth omitted
  dsimp only [section14TSourceParameters] at clocks
  rw [layerCard] at clocks
  have crossing : (2 * A) ^ 3 / (1 / (2 * (1 : ℝ))) ^ 2 = 32 * A ^ 3 := by ring
  have normalized : ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
      M.data.layers tau omitted) ≤ ENNReal.ofReal
    ((1 + 2 * speed) ^ M.definition71Rho * Real.exp ((2 * A) ^ 3 / (1 / (2 * (1 : ℝ))) ^ 2) ^ M.definition71Rho *
      ((Real.sqrt gamma)⁻¹ * C * (tau.1 : ℝ)) ^ M.data.incidence.atomCount *
      scale ^ ((K + 1) * (omitted.card : ℝ))) := by
    simpa only [gamma, C, A, c, Nat.cast_one, mul_assoc] using clocks
  rw [crossing] at normalized
  exact normalized.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) scaleBound _)
      (mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg (Real.exp_pos _).le _)))
    (Real.rpow_nonneg (zero_le_one.trans scaleOne) _)))

end
end Boltzmann.Molecule

module

public import Boltzmann.Estimates.Section14TreeClassRootIntegrable
public import Boltzmann.Estimates.Section14TreeClassInputBound
public import Boltzmann.Estimates.GaussianCollisionMoment

/-! # Proposition 14.4: an actual Gaussian majorant for physical class-root sums -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Kinetic
open scoped ENNReal InnerProductSpace
noncomputable section

private theorem treeConstantNonnegative (d : ℕ) (T beta : ℝ) : 0 ≤ section14FirstLayerTreeConstant d T beta := by
  have ancestor := ActualAncestorWeightSummability.ancestorWeightConstant_nonneg
  unfold section14FirstLayerTreeConstant Estimates.section14FirstLayerSpatialConstant
  positivity

/-- The original physical positive collision flux with its time cutoff
and incoming-pair Gaussian. This majorizes the actual root integrands
for the infinite-sum interchange in P14.4, then P6.1/Theorem1. -/
def section14RootGaussianIntegrand {d : ℕ} (b time : ℝ) (rootPhase : PhasePoint d)
    (parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d)) : ℝ :=
  if parameters.1 ∈ Set.Ioo 0 time then
    max ⟪rootPhase.2 - parameters.2.2, (parameters.2.1 : Velocity d)⟫_ℝ 0 *
      Real.exp (-b * ‖rootPhase.2‖ ^ 2) * Real.exp (-b * ‖parameters.2.2‖ ^ 2)
  else 0

private theorem pairGaussian {d : ℕ} (b : ℝ) (kind : AtomKind) (rootPhase : PhasePoint d)
    (parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d)) :
    Real.exp (-b * ‖(section14BoltzmannBranchPair kind rootPhase parameters).1.2‖ ^ 2) *
      Real.exp (-b * ‖(section14BoltzmannBranchPair kind rootPhase parameters).2.2‖ ^ 2) =
        Real.exp (-b * ‖rootPhase.2‖ ^ 2) * Real.exp (-b * ‖parameters.2.2‖ ^ 2) := by
  cases kind with
  | O => rfl
  | C =>
      change Real.exp (-b * ‖HardSphere.postVelocity rootPhase.2 parameters.2.2 parameters.2.1‖ ^ 2) *
        Real.exp (-b * ‖HardSphere.postPartnerVelocity rootPhase.2 parameters.2.2 parameters.2.1‖ ^ 2) = _
      rw [← Real.exp_add, ← Real.exp_add, ← mul_add, ← mul_add,
        HardSphere.postCollision_energy _ _ _ (HardSphere.CollisionNormal.norm_coe parameters.2.1)]

variable {d L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
  (largeLayers : beta ≤ 40 * (L : ℝ)) (tau : PositiveLayerWidth) {T : ℝ}
  (timeBudget : (L : ℝ) * (tau.val : ℝ) ≤ T)
  (previous : ℕ) (inRange : previous + 1 ≤ L) (time : ℝ)
  (input : PhasePoint d → ℝ) (measurable : Measurable input)
  (spatial : ∀ velocity, Continuous (fun position : Position d => input (position, velocity)))
  (finite : bolNormReal (Boltzmann.layerBeta L beta previous) input ≠ ⊤)

local notation "H" => ENNReal.toReal (bolNormReal (Boltzmann.layerBeta L beta previous) input)
local notation "K" => section14FirstLayerTreeConstant d T beta * Real.sqrt (tau.val : ℝ)
local notation "sigma" => section14IntermediateBeta L beta previous

include hd positiveLayers betaPositive largeLayers timeBudget inRange measurable spatial finite

/-- Empty input branches and occupied original tree classes obey the same
order-dependent Gaussian bound, produced from the existing input norm
and actual (14.19) tree estimate. -/
theorem section14TreeBranchSignedInput_abs_bound (branch : Section14TreeBranchClass) (rootPhase : PhasePoint d) :
    |section14TreeBranchSignedInput branch tau time input rootPhase| ≤
      K ^ section14TreeBranchOrder branch * H ^ (section14TreeBranchOrder branch + 1) *
        Real.exp (-sigma * ‖rootPhase.2‖ ^ 2) := by
  cases branch with
  | none =>
      have envelope := Estimates.section14_input_abs_gaussian (Boltzmann.layerBeta L beta previous) input finite rootPhase
      have decay := Boltzmann.layerBeta_anti (L := L) (Nat.le_succ previous) betaPositive.le
      have sigmaLe : sigma ≤ Boltzmann.layerBeta L beta previous := by
        unfold section14IntermediateBeta
        linarith
      have gaussian : Real.exp (-Boltzmann.layerBeta L beta previous * ‖rootPhase.2‖ ^ 2) ≤
          Real.exp (-sigma * ‖rootPhase.2‖ ^ 2) := by
        apply Real.exp_le_exp.mpr
        nlinarith [sq_nonneg ‖rootPhase.2‖]
      simpa only [section14TreeBranchSignedInput, section14TreeBranchOrder, pow_zero, zero_add, pow_one, one_mul] using
        envelope.trans (mul_le_mul_of_nonneg_left gaussian ENNReal.toReal_nonneg)
  | some branch =>
      exact section14TreeClassSignedInput_abs_bound branch.2 hd positiveLayers betaPositive largeLayers tau timeBudget
        previous inRange time input measurable spatial finite rootPhase

/-- Each actual order-(n+1) class-root integrand is dominated by one
integrable incoming Gaussian times K^n H^(n+2). The exact child-order
identity and physical energy conservation produce this bound. -/
theorem section14TreeClassRootIntegrand_abs_bound {n : ℕ} (treeClass : Section14DescendantTreeClass (n + 1))
    (rootPhase : PhasePoint d) (parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d)) :
    |section14TreeRootClassIntegrand (section14TreeClassRootSplit treeClass) tau time input rootPhase parameters| ≤
      (K ^ n * H ^ (n + 2)) * section14RootGaussianIntegrand sigma time rootPhase parameters := by
  let split := section14TreeClassRootSplit treeClass
  let pair := section14BoltzmannBranchPair split.1 rootPhase parameters
  let a := section14TreeBranchOrder split.2.1
  let b := section14TreeBranchOrder split.2.2
  have order : a + b = n := by
    have total := section14TreeClassRootSplit_order treeClass
    change n + 1 = 1 + a + b at total
    omega
  have signAbs : |(if split.1 = .O then -1 else 1 : ℝ)| = 1 := by split_ifs <;> norm_num
  by_cases member : parameters.1 ∈ Set.Ioo 0 time
  · have first := section14TreeBranchSignedInput_abs_bound hd positiveLayers betaPositive largeLayers tau timeBudget previous
        inRange parameters.1 input measurable spatial finite split.2.1 pair.1
    have second := section14TreeBranchSignedInput_abs_bound hd positiveLayers betaPositive largeLayers tau timeBudget previous
        inRange parameters.1 input measurable spatial finite split.2.2 pair.2
    have kNonnegative : 0 ≤ K := mul_nonneg (treeConstantNonnegative d T beta) (Real.sqrt_nonneg _)
    have product := mul_le_mul first second (abs_nonneg _) (by positivity)
    have bound := mul_le_mul_of_nonneg_left product
      (le_max_right ⟪rootPhase.2 - parameters.2.2, (parameters.2.1 : Velocity d)⟫_ℝ 0)
    change |(if split.1 = .O then -1 else 1 : ℝ) * _ * _| ≤ _
    simp only [section14RootGaussianIntegrand, ite_eq_left member, abs_mul,
      signAbs, one_mul, abs_of_nonneg (le_max_right ⟪rootPhase.2 - parameters.2.2, (parameters.2.1 : Velocity d)⟫_ℝ (0 : ℝ))]
    apply bound.trans_eq
    have powers : (K ^ a * H ^ (a + 1)) * (K ^ b * H ^ (b + 1)) = K ^ n * H ^ (n + 2) := by
      rw [← order]
      simp only [pow_add, pow_one, pow_two]
      ring
    calc
      _ = ((K ^ a * H ^ (a + 1)) * (K ^ b * H ^ (b + 1))) *
          (max ⟪rootPhase.2 - parameters.2.2, (parameters.2.1 : Velocity d)⟫_ℝ 0 *
            (Real.exp (-sigma * ‖pair.1.2‖ ^ 2) * Real.exp (-sigma * ‖pair.2.2‖ ^ 2))) := by ring
      _ = _ := by rw [powers, pairGaussian]; ring
  · simp only [section14TreeRootClassIntegrand, section14RootGaussianIntegrand, ite_eq_right member, mul_zero, abs_zero, le_refl]

end
end Boltzmann.Molecule

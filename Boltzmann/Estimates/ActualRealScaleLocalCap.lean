module

public import Boltzmann.Molecule.Section10.RealScaleSource

/-!
# A uniform local component cap from the literal real source scales

Locked paper, printed14,31,90--94: (1.32), Definition3.20(1a),(1c),
and the componentwise use of (9.97)--(9.103). The original real recurrence
is evaluated BEFORE taking ceilings used as auxiliary cardinality caps.
No floor-before-power replacement or total-molecule size bound is used.

The clause-A transport below uses only its four original real inequalities.
It does not invoke the full regular-F adapter, whose hypotheses also include
(1b) and (1d). Clause (1c) is unchanged by the auxiliary numerical caps.

Write q = ((10*d)^2)^layers*(10*d)+1. The proved real-scale bound gives
ceil(Lambda_k) <= |log epsilon|^q. When Gamma+2 <= |log epsilon|, the actual
local cap ceil(Lambda_k)^2*(1+Gamma)+ceil(Lambda_k) is therefore bounded by
|log epsilon|^(2*q+1), uniformly over all k <= layers. The explicit exponent
and positive epsilon threshold are chosen before the real scale sequence,
epsilon and molecule. Only the threshold depends on Gamma.

This supplies the scalar input to the local-block clock consumer; it does
not assert a global atom bound or the full Proposition9.8 conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualRealScaleLocalCap

open Section10

noncomputable section

/-- Only the four literal real inequalities of clause (1a) are required
to pass to the existing auxiliary ceiling parameters. -/
theorem exactClauseA_of_real_scale_inequalities
    (scales : RealScaleSequence) (Gamma : ℕ)
    (ell : PositiveCumulantLayerIndex scales.layers)
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (crossings : ((data.layers.linesCrossingAt layer).card : ℝ) ≤ scales.A layer.1)
    (componentClusters : ∀ component : data.ExactLayerComponent layer,
      (data.exactLayerComponentClusterNumber layer component : ℝ) < scales.Lambda layer.1)
    (clusterParticles : ∀ cluster : data.ExactLayerCluster layer,
      (data.exactLayerClusterParticleNumber layer cluster : ℝ) ≤ scales.Lambda layer.1)
    (clusterRecollisions : ∀ cluster : data.ExactLayerCluster layer,
      data.exactLayerClusterRecollisionNumber wellFormed layer cluster ≤ (Gamma : ℤ)) :
    MoleculeData.ExactDefinition320ClauseAAt
      (scales.ceilParameters Gamma ell) data wellFormed layer := by
  refine ⟨?_, ?_, ?_⟩
  · have upper := crossings.trans (Nat.le_ceil (scales.A layer.1))
    exact_mod_cast upper
  · intro component
    exact Nat.lt_ceil.mpr (componentClusters component)
  · intro cluster
    refine ⟨?_, clusterRecollisions cluster⟩
    have upper := (clusterParticles cluster).trans
      (Nat.le_ceil (scales.Lambda layer.1))
    exact_mod_cast upper

/-- The connected-component cardinality cap has one uniform real
logarithmic exponent, without a particle-count or total-atom bound. -/
theorem ceil_local_cap_le_log_power
    (scales : RealScaleSequence) (dimension : 1 ≤ scales.dimension)
    (Gamma : ℕ) (small : (Gamma : ℝ) + 2 ≤ |Real.log scales.epsilon|)
    {k : ℕ} (index : k ≤ scales.layers) :
    ((⌈scales.Lambda k⌉₊ ^ 2 * (1 + Gamma) + ⌈scales.Lambda k⌉₊ : ℕ) : ℝ) ≤
      |Real.log scales.epsilon| ^
        ((2 * (scales.maximalExponent * (10 * scales.dimension) + 1) + 1 : ℕ) : ℝ) := by
  have gammaNonnegative : 0 ≤ (Gamma : ℝ) := Nat.cast_nonneg _
  have large : 2 ≤ |Real.log scales.epsilon| := by linarith
  have oneLe : 1 ≤ |Real.log scales.epsilon| := by linarith
  let q := scales.maximalExponent * (10 * scales.dimension) + 1
  have capBound : (⌈scales.Lambda k⌉₊ : ℝ) ≤ |Real.log scales.epsilon| ^ q :=
    scales.ceil_Lambda_cast_le_log_pow dimension large index
  have powerOne : 1 ≤ |Real.log scales.epsilon| ^ q := one_le_pow₀ oneLe
  have squareBound : (⌈scales.Lambda k⌉₊ : ℝ) ^ 2 ≤
      (|Real.log scales.epsilon| ^ q) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) capBound 2
  have linearBound : (⌈scales.Lambda k⌉₊ : ℝ) ≤
      (|Real.log scales.epsilon| ^ q) ^ 2 := capBound.trans (by nlinarith)
  have multiplied := mul_le_mul_of_nonneg_right squareBound
    (by positivity : 0 ≤ 1 + (Gamma : ℝ))
  rw [Real.rpow_natCast]
  calc
    _ = (⌈scales.Lambda k⌉₊ : ℝ) ^ 2 * (1 + (Gamma : ℝ)) +
        (⌈scales.Lambda k⌉₊ : ℝ) := by
      push_cast
      rfl
    _ ≤ (|Real.log scales.epsilon| ^ q) ^ 2 * ((Gamma : ℝ) + 2) := by
      nlinarith
    _ ≤ (|Real.log scales.epsilon| ^ q) ^ 2 * |Real.log scales.epsilon| :=
      mul_le_mul_of_nonneg_left small (sq_nonneg _)
    _ = _ := by
      rw [← pow_mul, ← pow_succ]
      congr 1
      dsimp only [q]
      omega

/-- The explicit exponent depends only on fixed d and layers; the positive
threshold depends only on Gamma. Both precede every literal real scale
sequence, epsilon, layer index and molecule to which the cap is applied. -/
theorem uniform_real_scale_local_cap
    (d layers Gamma : ℕ) (dimension : 1 ≤ d) :
    let K : ℝ := ((2 * (((10 * d) ^ 2) ^ layers * (10 * d) + 1) + 1 : ℕ) : ℝ)
    let epsilon0 := Real.exp (-((Gamma : ℝ) + 2))
    0 ≤ K ∧ 0 < epsilon0 ∧
      ∀ (scales : RealScaleSequence), scales.dimension = d → scales.layers = layers →
        0 < scales.epsilon → scales.epsilon ≤ epsilon0 →
        ∀ (ell : PositiveCumulantLayerIndex scales.layers) (k : ℕ), k ≤ scales.layers →
          (((scales.ceilParameters Gamma ell).clusterCap k ^ 2 *
              (1 + (scales.ceilParameters Gamma ell).recollisionCap) +
              (scales.ceilParameters Gamma ell).clusterCap k : ℕ) : ℝ) ≤
            |Real.log scales.epsilon| ^ K := by
  dsimp only
  refine ⟨Nat.cast_nonneg _, Real.exp_pos _, ?_⟩
  intro scales dimensionEq layersEq positive epsilonSmall ell k index
  have logarithm : Real.log scales.epsilon ≤ -((Gamma : ℝ) + 2) :=
    (Real.log_le_iff_le_exp positive).mpr epsilonSmall
  have small : (Gamma : ℝ) + 2 ≤ |Real.log scales.epsilon| :=
    (by linarith : (Gamma : ℝ) + 2 ≤ -Real.log scales.epsilon).trans (neg_le_abs _)
  have bound := ceil_local_cap_le_log_power scales
    (by simpa only [dimensionEq] using dimension) Gamma small index
  simpa only [RealScaleSequence.ceilParameters, RealScaleSequence.maximalExponent,
    dimensionEq, layersEq] using bound

end

end Boltzmann.Molecule.ActualRealScaleLocalCap

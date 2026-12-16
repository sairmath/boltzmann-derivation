module

public import Boltzmann.Main.Proposition63SmallWidth

/-!
# The layer width available to a small-width Proposition 6.3 producer

Locked arXiv:2408.07818v3: Definition 1.6 (`tau = t_fin / L` with
`t_fin ≤ T`) and the proof of Proposition 6.3 in Section 15 (printed
pp. 178–179), which needs `tau` small depending on `d, T, beta, A, B`.

`CoveredP63ContextualProducerSmallWidth` lets the producer fix a layer
threshold `L0` after `T, beta, A, B0`; every block it must handle has
`parameters.L = L ≥ L0` and the horizon `L tau ≤ T`. This module records what
that gives the producer.

## What is proved

* `tau_le_div_of_horizon`: `tau ≤ T / L0` at every admitted block.
* `tau_le_of_ceil_le_layers`: with `L0 = ⌈T / widthMax⌉₊ + 1`, every admitted
  block has `tau ≤ widthMax`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.Proposition63SmallWidth

open Boltzmann.Molecule Boltzmann.Estimates BlueprintNativeLayerRecursion
open scoped NNReal

/-- **The width bound available to a small-width producer.** A block with
`L0 ≤ parameters.L`, `1 ≤ L0` and the horizon `L tau ≤ T` has `tau ≤ T / L0`. -/
theorem tau_le_div_of_horizon {parameters : Proposition325Parameters} {T : ℝ} {L0 : ℕ}
    (positiveL0 : 1 ≤ L0) (layers : L0 ≤ parameters.L)
    (horizon : nativeGridTime parameters parameters.L ≤ T) :
    (parameters.tau.1 : ℝ) ≤ T / L0 := by
  have positive : (0 : ℝ) < L0 := by exact_mod_cast positiveL0
  have grid : nativeGridTime parameters parameters.L =
      (parameters.L : ℝ) * (parameters.tau.1 : ℝ) := by
    simp [nativeGridTime]
  rw [le_div_iff₀ positive]
  calc (parameters.tau.1 : ℝ) * L0 = L0 * parameters.tau.1 := mul_comm _ _
    _ ≤ parameters.L * parameters.tau.1 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast layers) (NNReal.coe_nonneg _)
    _ = nativeGridTime parameters parameters.L := grid.symm
    _ ≤ T := horizon

/-- With the threshold `L0 = ⌈T / widthMax⌉₊ + 1`, every admitted block has
`tau ≤ widthMax`: a producer that needs `tau ≤ widthMax(d, T, beta, A, B0)`
takes this `L0`. -/
theorem tau_le_of_ceil_le_layers {parameters : Proposition325Parameters}
    {T widthMax : ℝ} (positiveWidth : 0 < widthMax)
    (layers : ⌈T / widthMax⌉₊ + 1 ≤ parameters.L)
    (horizon : nativeGridTime parameters parameters.L ≤ T) :
    (parameters.tau.1 : ℝ) ≤ widthMax := by
  have positive : (0 : ℝ) < ((⌈T / widthMax⌉₊ + 1 : ℕ) : ℝ) := by positivity
  refine (tau_le_div_of_horizon (Nat.le_add_left 1 _) layers horizon).trans ?_
  rw [div_le_iff₀ positive]
  have hceil : T / widthMax ≤ (⌈T / widthMax⌉₊ : ℝ) := Nat.le_ceil _
  calc T ≤ (⌈T / widthMax⌉₊ : ℝ) * widthMax := (div_le_iff₀ positiveWidth).mp hceil
    _ ≤ (⌈T / widthMax⌉₊ : ℝ) * widthMax + widthMax := le_add_of_nonneg_right positiveWidth.le
    _ = widthMax * ((⌈T / widthMax⌉₊ + 1 : ℕ) : ℝ) := by push_cast; ring

end Boltzmann.Main.Proposition63SmallWidth

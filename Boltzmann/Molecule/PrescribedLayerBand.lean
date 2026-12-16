module

public import Boltzmann.Molecule.AssociatedTransport

/-!
# The author-corrected layer count in Definition 3.17

At positive time the number of physical layers is the unique positive n
such that (n-1) tau < t <= n tau. In particular a positive grid time k tau
belongs to layer k. The separate zero-time convention has index zero.
The event windows themselves remain closed; this half-open partition only
determines their number and the start of the final window.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open scoped NNReal

/-- The positive physical-layer count, including an unfinished first layer. -/
def InPrescribedPositiveLayerBand (n : ℕ) (tau terminal : ℝ≥0) : Prop :=
  1 ≤ n ∧ ((n - 1 : ℕ) : ℝ≥0) * tau < terminal ∧ terminal ≤ (n : ℝ≥0) * tau

/-- Zero is reserved for zero time; every positive time has its physical
layer count from the author-corrected Footnote 6. -/
def InPrescribedLayerBand (n : ℕ) (tau terminal : ℝ≥0) : Prop :=
  (n = 0 ∧ terminal = 0) ∨ InPrescribedPositiveLayerBand n tau terminal

namespace InPrescribedPositiveLayerBand
variable {n m : ℕ} {tau terminal : ℝ≥0}

/-- A positive-layer band has a strictly positive terminal time. -/
theorem terminal_pos (band : InPrescribedPositiveLayerBand n tau terminal) :
    0 < terminal := lt_of_le_of_lt zero_le band.2.1

/-- A positive grid time has exactly the displayed number of layers. -/
theorem of_grid (positive : 1 ≤ n) (width : 0 < tau) :
    InPrescribedPositiveLayerBand n tau ((n : ℝ≥0) * tau) := by
  refine ⟨positive, ?_, le_rfl⟩
  apply mul_lt_mul_of_pos_right _ width
  exact_mod_cast (show n - 1 < n by omega)

/-- Distinct positive indices cannot describe the same query. -/
theorem unique (left : InPrescribedPositiveLayerBand n tau terminal)
    (right : InPrescribedPositiveLayerBand m tau terminal) : n = m := by
  have notLess {a b : ℕ} (aBand : InPrescribedPositiveLayerBand a tau terminal)
      (bBand : InPrescribedPositiveLayerBand b tau terminal) : ¬ a < b := by
    intro less
    have bound : a ≤ b - 1 := by omega
    have boundReal : (a : ℝ≥0) ≤ ((b - 1 : ℕ) : ℝ≥0) := by exact_mod_cast bound
    exact (not_lt_of_ge (aBand.2.2.trans
      (mul_le_mul_of_nonneg_right boundReal zero_le))) bBand.2.1
  exact Nat.le_antisymm (Nat.le_of_not_gt (notLess right left))
    (Nat.le_of_not_gt (notLess left right))

/-- The ceiling gives the corrected band for every positive query. -/
theorem ceil (tau terminal : ℝ≥0) (width : 0 < tau) (positive : 0 < terminal) :
    InPrescribedPositiveLayerBand ⌈terminal / tau⌉₊ tau terminal := by
  have indexPositive : 0 < ⌈terminal / tau⌉₊ := Nat.ceil_pos.mpr (div_pos positive width)
  refine ⟨indexPositive, ?_, ?_⟩
  · apply (lt_div_iff₀ width).mp
    exact Nat.lt_ceil.mp (show ⌈terminal / tau⌉₊ - 1 < ⌈terminal / tau⌉₊ by omega)
  · exact (div_le_iff₀ width).mp (Nat.le_ceil (terminal / tau))

end InPrescribedPositiveLayerBand

namespace InPrescribedLayerBand
variable {n m : ℕ} {tau terminal : ℝ≥0}

/-- Positive physical indices use the positive band, never the zero-time branch. -/
theorem positive_of_index_pos (band : InPrescribedLayerBand n tau terminal)
    (positive : 1 ≤ n) : InPrescribedPositiveLayerBand n tau terminal := by
  rcases band with zero | band
  · omega
  · exact band

/-- Every physical prefix ends no later than its final grid endpoint. -/
theorem upper (band : InPrescribedLayerBand n tau terminal) :
    terminal ≤ (n : ℝ≥0) * tau := by
  rcases band with ⟨rfl, rfl⟩ | band
  · simp
  · exact band.2.2

/-- A positive physical index has positive terminal time, even in the first layer. -/
theorem terminal_pos (band : InPrescribedLayerBand n tau terminal) (positive : 1 ≤ n) :
    0 < terminal := (band.positive_of_index_pos positive).terminal_pos

/-- Index zero occurs exactly at zero time for an admissible band. -/
theorem index_eq_zero_iff (band : InPrescribedLayerBand n tau terminal) :
    n = 0 ↔ terminal = 0 := by
  rcases band with ⟨rfl, rfl⟩ | band
  · simp
  · have positive := band.terminal_pos
    constructor <;> intro zero <;> simp_all [InPrescribedPositiveLayerBand]

/-- The zero-time branch contains no positive history. -/
theorem zero_iff : InPrescribedLayerBand 0 tau terminal ↔ terminal = 0 := by
  constructor
  · intro band
    exact band.index_eq_zero_iff.mp rfl
  · intro zero
    exact Or.inl ⟨rfl, zero⟩

/-- The corrected prefix index is unique, including at every grid time and at zero. -/
theorem unique (left : InPrescribedLayerBand n tau terminal)
    (right : InPrescribedLayerBand m tau terminal) : n = m := by
  rcases left with ⟨rfl, rfl⟩ | left
  · exact (right.index_eq_zero_iff.mpr rfl).symm
  · rcases right with ⟨rfl, zero⟩ | right
    · have positive := left.terminal_pos
      simp [zero] at positive
    · exact left.unique right

/-- Positive grid points belong to their own physical layer. -/
theorem of_grid (positive : 1 ≤ n) (width : 0 < tau) :
    InPrescribedLayerBand n tau ((n : ℝ≥0) * tau) :=
  Or.inr (InPrescribedPositiveLayerBand.of_grid positive width)

/-- Before and at the first grid endpoint, positive queries have one layer. -/
theorem of_first (positive : 0 < terminal) (bounded : terminal ≤ tau) :
    InPrescribedLayerBand 1 tau terminal := by
  exact Or.inr ⟨le_rfl, by simpa using positive, by simpa using bounded⟩

/-- Every band at a positive first-layer query has index one. -/
theorem index_eq_one (band : InPrescribedLayerBand n tau terminal)
    (positive : 0 < terminal) (bounded : terminal ≤ tau) : n = 1 :=
  band.unique (of_first positive bounded)

/-- At positive width the ceiling supplies an admissible prefix index for all times. -/
theorem ceil (tau terminal : ℝ≥0) (width : 0 < tau) :
    InPrescribedLayerBand ⌈terminal / tau⌉₊ tau terminal := by
  by_cases zero : terminal = 0
  · simp [zero, InPrescribedLayerBand]
  · exact Or.inr (InPrescribedPositiveLayerBand.ceil tau terminal width
      (bot_lt_iff_ne_bot.mpr zero))

/-- Read back the unique physical count as the ceiling of elapsed layers. -/
theorem index_eq_ceil (band : InPrescribedLayerBand n tau terminal) (width : 0 < tau) :
    n = ⌈terminal / tau⌉₊ := band.unique (ceil tau terminal width)

end InPrescribedLayerBand
end Boltzmann.Molecule

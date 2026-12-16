module

public import Boltzmann.Estimates.ContractiveBoxImageCover
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Anisotropic input boxes under an L2 contraction

Locked paper, printed95, quantitative last paragraph of Proposition9.9.
The original coordinate widths are retained. Each translated input box is
covered by the explicitly constructed finite grid with coordinate indices
0,...,ceil(width). We apply the actual Euclidean contraction-image cover to
each grid box and take their finite union, without assuming a cover or a
cardinality estimate.

The first endpoint retains the exact rounding product. For every width at
least one, ceil(width)+1 <= 3*width, yielding C^(F+G) times the ORIGINAL
width product, with the dimension-independent C=3*exp(2*pi). A phase box of
radius X has coordinate widths 2*X; its fixed numerical factors can thus
be absorbed into the same kind of dimension-exponential constant. No dyadic
rounding of X or replacement of the Euclidean L2 contraction by a sup-norm
contraction is used. Empty source/target coordinate types are included.

-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace Boltzmann.Estimates.AnisotropicContractionImageCover

/-- A finite translated unit-box cover with its literal ceiling product.
Widths may be any real numbers; negative widths make the input box empty.
All choices of output boxes precede the input point. -/
theorem exists_rounded_unit_box_cover (F G : ℕ)
    (P : EuclideanSpace ℝ (Fin G) →L[ℝ] EuclideanSpace ℝ (Fin F))
    (contractive : ‖P‖ ≤ 1) (corner : EuclideanSpace ℝ (Fin G))
    (width : Fin G → ℝ) :
    ∃ boxes : Finset (Fin F → ℝ),
      (boxes.card : ℝ) ≤ Real.exp (2 * Real.pi) ^ (F + G) *
        ∏ i, ((Nat.ceil (width i) : ℝ) + 1) ∧
      ∀ x : EuclideanSpace ℝ (Fin G),
        (∀ i, corner i ≤ x i ∧ x i ≤ corner i + width i) →
        ∃ lower ∈ boxes, ∀ j, lower j ≤ (P x) j ∧ (P x) j < lower j + 1 := by
  classical
  let grid : Finset (Fin G → ℕ) :=
    Fintype.piFinset (fun i => Finset.range (Nat.ceil (width i) + 1))
  let gridCorner (k : Fin G → ℕ) : EuclideanSpace ℝ (Fin G) :=
    WithLp.toLp 2 (fun i => corner i + (k i : ℝ))
  have unitCover (k : Fin G → ℕ) :=
    ContractiveBoxImageCover.exists_unit_box_cover_of_l2_contraction
      F G P contractive (gridCorner k)
  choose cells cellCount cellCover using unitCover
  let translated (k : Fin G → ℕ) : Finset (Fin F → ℝ) :=
    (cells k).image (fun z j => (P (gridCorner k)) j + (z j : ℝ))
  let boxes : Finset (Fin F → ℝ) := grid.biUnion translated
  have gridCard : (grid.card : ℝ) = ∏ i, ((Nat.ceil (width i) : ℝ) + 1) := by
    dsimp only [grid]
    rw [Fintype.card_piFinset]
    simp only [Finset.card_range, Nat.cast_prod, Nat.cast_add, Nat.cast_one]
  have countNatural : boxes.card ≤ ∑ k ∈ grid, (cells k).card := by
    calc
      boxes.card ≤ ∑ k ∈ grid, (translated k).card := Finset.card_biUnion_le
      _ ≤ ∑ k ∈ grid, (cells k).card :=
        Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
  have countReal : (boxes.card : ℝ) ≤ ∑ k ∈ grid, ((cells k).card : ℝ) := by
    exact_mod_cast countNatural
  refine ⟨boxes, ?_, ?_⟩
  · calc
      (boxes.card : ℝ) ≤ ∑ k ∈ grid, ((cells k).card : ℝ) := countReal
      _ ≤ ∑ _k ∈ grid, Real.exp (2 * Real.pi) ^ (F + G) :=
        Finset.sum_le_sum (fun k _ => cellCount k)
      _ = (grid.card : ℝ) * Real.exp (2 * Real.pi) ^ (F + G) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ = Real.exp (2 * Real.pi) ^ (F + G) *
          ∏ i, ((Nat.ceil (width i) : ℝ) + 1) := by
        rw [gridCard]
        ring
  · intro x inBox
    let k : Fin G → ℕ := fun i => Nat.floor (x i - corner i)
    have kInGrid : k ∈ grid := by
      apply Fintype.mem_piFinset.mpr
      intro i
      apply Finset.mem_range.mpr
      have floorBound : Nat.floor (x i - corner i) ≤ Nat.ceil (width i) :=
        (Nat.floor_mono (by linarith [(inBox i).2])).trans (Nat.floor_le_ceil _)
      exact Nat.lt_succ_of_le floorBound
    have inUnitBox : ∀ i, gridCorner k i ≤ x i ∧ x i ≤ gridCorner k i + 1 := by
      intro i
      have nonnegative : 0 ≤ x i - corner i := by linarith [(inBox i).1]
      have floorLower := Nat.floor_le nonnegative
      have floorUpper := Nat.lt_floor_add_one (x i - corner i)
      change corner i + (Nat.floor (x i - corner i) : ℝ) ≤ x i ∧
        x i ≤ corner i + (Nat.floor (x i - corner i) : ℝ) + 1
      constructor <;> linarith
    obtain ⟨z, zInCells, imageBounds⟩ := cellCover k x inUnitBox
    refine ⟨(fun j => (P (gridCorner k)) j + (z j : ℝ)), ?_, imageBounds⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨k, kInGrid, ?_⟩
    exact Finset.mem_image.mpr ⟨z, zInCells, rfl⟩

/-- For original coordinate widths at least one, the rounding loss is
uniformly dimension-exponential. The count keeps the actual product of
those widths, including the empty product when G=0. -/
theorem exists_anisotropic_unit_box_cover_of_l2_contraction (F G : ℕ)
    (P : EuclideanSpace ℝ (Fin G) →L[ℝ] EuclideanSpace ℝ (Fin F))
    (contractive : ‖P‖ ≤ 1) (corner : EuclideanSpace ℝ (Fin G))
    (width : Fin G → ℝ) (widthOne : ∀ i, 1 ≤ width i) :
    ∃ boxes : Finset (Fin F → ℝ),
      (boxes.card : ℝ) ≤ (3 * Real.exp (2 * Real.pi)) ^ (F + G) * ∏ i, width i ∧
      ∀ x : EuclideanSpace ℝ (Fin G),
        (∀ i, corner i ≤ x i ∧ x i ≤ corner i + width i) →
        ∃ lower ∈ boxes, ∀ j, lower j ≤ (P x) j ∧ (P x) j < lower j + 1 := by
  obtain ⟨boxes, roundedCount, cover⟩ :=
    exists_rounded_unit_box_cover F G P contractive corner width
  have rounding (i : Fin G) : (Nat.ceil (width i) : ℝ) + 1 ≤ 3 * width i := by
    have ceilBound := Nat.ceil_lt_add_one (zero_le_one.trans (widthOne i))
    linarith [widthOne i]
  have productBound : (∏ i, ((Nat.ceil (width i) : ℝ) + 1)) ≤
      3 ^ G * ∏ i, width i := by
    calc
      (∏ i, ((Nat.ceil (width i) : ℝ) + 1)) ≤ ∏ i, 3 * width i := by
        apply Finset.prod_le_prod₀
        · intro i _
          positivity
        · intro i _
          exact rounding i
      _ = 3 ^ G * ∏ i, width i := by
        rw [Finset.prod_mul_distrib]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have widthProductNonnegative : 0 ≤ ∏ i, width i :=
    Finset.prod_nonneg (fun i _ => zero_le_one.trans (widthOne i))
  refine ⟨boxes, roundedCount.trans ?_, cover⟩
  calc
    Real.exp (2 * Real.pi) ^ (F + G) * ∏ i, ((Nat.ceil (width i) : ℝ) + 1)
        ≤ Real.exp (2 * Real.pi) ^ (F + G) * (3 ^ G * ∏ i, width i) :=
      mul_le_mul_of_nonneg_left productBound (pow_nonneg (Real.exp_pos _).le _)
    _ ≤ Real.exp (2 * Real.pi) ^ (F + G) * (3 ^ (F + G) * ∏ i, width i) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Real.exp_pos _).le _)
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega : G ≤ F + G))
        widthProductNonnegative
    _ = (3 * Real.exp (2 * Real.pi)) ^ (F + G) * ∏ i, width i := by
      rw [mul_pow]
      ring

end Boltzmann.Estimates.AnisotropicContractionImageCover

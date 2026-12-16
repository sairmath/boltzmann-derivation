module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Fintype.Pi

/-!
# Quantitative unit-box cover of a Euclidean contraction image

Locked paper, printed95, final paragraph of Proposition9.9. The source and
target linear spaces carry their genuine Euclidean L2 norms. The covering
boxes are coordinate unit boxes, not metric balls for the product sup norm.

The dimension-uniform count is proved directly: disjoint integer unit cells
meeting the squared-radius-G Euclidean ball lie in squared-radius-2(F+G).
The product Gaussian exp(-pi*sum x_i^2) has total integral one, so that enlarged
ball has volume at most exp(2*pi*(F+G)). Thus C=exp(2*pi) works in every pair
of dimensions. This is the paper's volume step without a separate Gamma
lower bound. Zero-dimensional products are included throughout; no positive
dimension, injectivity, or surjectivity premise is used.

-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace Boltzmann.Estimates.ContractiveBoxImageCover

private theorem gaussian_sum_lintegral_eq_one (F : ℕ) :
    (∫⁻ x : Fin F → ℝ,
      ENNReal.ofReal (Real.exp (-Real.pi * ∑ i, (x i) ^ 2))) = 1 := by
  have integrable : Integrable (fun x : Fin F → ℝ =>
      ∏ i, Real.exp (-Real.pi * (x i) ^ 2)) :=
    Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_sq Real.pi_pos)
  have integral : (∫ x : Fin F → ℝ,
      ∏ i, Real.exp (-Real.pi * (x i) ^ 2)) = 1 := by
    rw [integral_fintype_prod_volume_eq_prod
      (fun (_ : Fin F) (x : ℝ) => Real.exp (-Real.pi * x ^ 2))]
    simp only [integral_gaussian, div_self Real.pi_ne_zero, Real.sqrt_one,
      Finset.prod_const_one]
  have pointwise (x : Fin F → ℝ) :
      Real.exp (-Real.pi * ∑ i, (x i) ^ 2) =
        ∏ i, Real.exp (-Real.pi * (x i) ^ 2) := by
    rw [Finset.mul_sum, Real.exp_sum]
  simp_rw [pointwise]
  rw [← ofReal_integral_eq_lintegral_ofReal integrable
    (Filter.Eventually.of_forall (fun _ => Finset.prod_nonneg (fun _ _ =>
      (Real.exp_pos _).le))), integral, ENNReal.ofReal_one]

/-- A dimension-uniform Gaussian majorant for an ordinary Euclidean ball,
written in its original real coordinates. The squared-radius parameter may
be negative, in which case the set is empty. -/
theorem volume_sum_sq_sublevel_le (F : ℕ) (T : ℝ) :
    volume {x : Fin F → ℝ | ∑ i, (x i) ^ 2 ≤ T} ≤
      ENNReal.ofReal (Real.exp (Real.pi * T)) := by
  let region : Set (Fin F → ℝ) := {x | ∑ i, (x i) ^ 2 ≤ T}
  have measurableRegion : MeasurableSet region := by
    exact measurableSet_le (by fun_prop) measurable_const
  have majorant (x : Fin F → ℝ) :
      region.indicator (fun _ => (1 : ℝ≥0∞)) x ≤
        ENNReal.ofReal (Real.exp (Real.pi * T)) *
          ENNReal.ofReal (Real.exp (-Real.pi * ∑ i, (x i) ^ 2)) := by
    by_cases member : x ∈ region
    · rw [Set.indicator_of_mem member, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      have exponent : 0 ≤ Real.pi * T + (-Real.pi * ∑ i, (x i) ^ 2) := by
        have bound : ∑ i, (x i) ^ 2 ≤ T := member
        have nonnegative := mul_nonneg Real.pi_pos.le (sub_nonneg.mpr bound)
        nlinarith only [nonnegative]
      have bound := Real.one_le_exp_iff.mpr exponent
      rw [Real.exp_add] at bound
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal bound
    · rw [Set.indicator_of_notMem member]
      exact zero_le
  have integralBound := lintegral_mono (μ := (volume : Measure (Fin F → ℝ))) majorant
  rw [lintegral_indicator_const measurableRegion, one_mul,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    gaussian_sum_lintegral_eq_one, mul_one] at integralBound
  exact integralBound

private def unitCell {F : ℕ} (z : Fin F → ℤ) : Set (Fin F → ℝ) :=
  Set.pi Set.univ (fun i => Set.Ico (z i : ℝ) ((z i : ℝ) + 1))

private theorem unitCell_mem_iff {F : ℕ} (z : Fin F → ℤ) (x : Fin F → ℝ) :
    x ∈ unitCell z ↔ ∀ i, (z i : ℝ) ≤ x i ∧ x i < (z i : ℝ) + 1 := by
  simp only [unitCell, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ico]

/-- Any finite family of integer unit cells meeting the Euclidean ball of
squared radius G has at most C^(F+G) members, with C=exp(2*pi). This counts
the actual cells, using disjointness and their scalar-one product volumes. -/
theorem card_unit_cells_meeting_ball_le (F G : ℕ) (cells : Finset (Fin F → ℤ))
    (meets : ∀ z ∈ cells, ∃ y : Fin F → ℝ,
      (∑ i, (y i) ^ 2) ≤ (G : ℝ) ∧
        ∀ i, (z i : ℝ) ≤ y i ∧ y i < (z i : ℝ) + 1) :
    (cells.card : ℝ) ≤ Real.exp (2 * Real.pi) ^ (F + G) := by
  classical
  have measurableCell (z : Fin F → ℤ) : MeasurableSet (unitCell z) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Ico)
  have volumeCell (z : Fin F → ℤ) : volume (unitCell z) = 1 := by
    rw [unitCell, Real.volume_pi_Ico]
    simp
  have disjointCells : Set.PairwiseDisjoint (↑cells : Set (Fin F → ℤ)) unitCell := by
    intro z _ w _ different
    apply Set.disjoint_left.mpr
    intro x xz xw
    apply different
    funext i
    exact (Int.floor_eq_iff.mpr ((unitCell_mem_iff z x).mp xz i)).symm.trans
      (Int.floor_eq_iff.mpr ((unitCell_mem_iff w x).mp xw i))
  have unionVolume : volume (⋃ z ∈ cells, unitCell z) = (cells.card : ℝ≥0∞) := by
    rw [measure_biUnion_finset disjointCells (fun z _ => measurableCell z)]
    simp only [volumeCell, Finset.sum_const, nsmul_eq_mul, mul_one]
  have unionSubset : (⋃ z ∈ cells, unitCell z) ⊆
      {x : Fin F → ℝ | ∑ i, (x i) ^ 2 ≤ 2 * ((F : ℝ) + (G : ℝ))} := by
    intro x member
    rcases Set.mem_iUnion.mp member with ⟨z, member⟩
    rcases Set.mem_iUnion.mp member with ⟨zcells, xz⟩
    obtain ⟨y, ybound, yz⟩ := meets z zcells
    have coordinates (i : Fin F) : (x i) ^ 2 ≤ 2 * (y i) ^ 2 + 2 := by
      obtain ⟨xlo, xhi⟩ := (unitCell_mem_iff z x).mp xz i
      obtain ⟨ylo, yhi⟩ := yz i
      have left : 0 ≤ 1 - (x i - y i) := by linarith
      have right : 0 ≤ 1 + (x i - y i) := by linarith
      nlinarith [mul_nonneg left right, sq_nonneg (x i - 2 * y i)]
    calc
      (∑ i, (x i) ^ 2) ≤ ∑ i, (2 * (y i) ^ 2 + 2) :=
        Finset.sum_le_sum (fun i _ => coordinates i)
      _ = 2 * (∑ i, (y i) ^ 2) + 2 * (F : ℝ) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      _ ≤ 2 * ((F : ℝ) + (G : ℝ)) := by linarith
  have measureBound := (measure_mono unionSubset).trans
    (volume_sum_sq_sublevel_le F (2 * ((F : ℝ) + (G : ℝ))))
  rw [unionVolume] at measureBound
  have realBound := ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le measureBound
  have exponential : Real.exp (Real.pi * (2 * ((F : ℝ) + (G : ℝ)))) =
      Real.exp (2 * Real.pi) ^ (F + G) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  simpa only [ENNReal.toReal_natCast, exponential] using realBound

private theorem exists_cells_covering_sum_sq_ball (F G : ℕ) :
    ∃ cells : Finset (Fin F → ℤ),
      (∀ z ∈ cells, ∃ y : Fin F → ℝ, (∑ i, (y i) ^ 2) ≤ (G : ℝ) ∧
        ∀ i, (z i : ℝ) ≤ y i ∧ y i < (z i : ℝ) + 1) ∧
      ∀ y : Fin F → ℝ, (∑ i, (y i) ^ 2) ≤ (G : ℝ) →
        ∃ z ∈ cells, ∀ i, (z i : ℝ) ≤ y i ∧ y i < (z i : ℝ) + 1 := by
  classical
  let bounded : Finset (Fin F → ℤ) := Fintype.piFinset
    (fun _ => Finset.Icc (-(G : ℤ) - 2) ((G : ℤ) + 2))
  let cells := bounded.filter (fun z => ∃ y : Fin F → ℝ,
    (∑ i, (y i) ^ 2) ≤ (G : ℝ) ∧
      ∀ i, (z i : ℝ) ≤ y i ∧ y i < (z i : ℝ) + 1)
  refine ⟨cells, ?_, ?_⟩
  · intro z member
    exact (Finset.mem_filter.mp member).2
  · intro y ybound
    let z : Fin F → ℤ := fun i => ⌊y i⌋
    have coordinates (i : Fin F) : (z i : ℝ) ≤ y i ∧ y i < (z i : ℝ) + 1 :=
      ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
    have zbounded : z ∈ bounded := by
      apply Fintype.mem_piFinset.mpr
      intro i
      have square : (y i) ^ 2 ≤ (G : ℝ) :=
        (Finset.single_le_sum (f := fun j : Fin F => (y j) ^ 2)
          (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)).trans ybound
      have dimensionNonnegative : 0 ≤ (G : ℝ) := Nat.cast_nonneg G
      have lower : -(G : ℝ) - 2 ≤ y i := by
        nlinarith [sq_nonneg (y i + 1)]
      have upper : y i < (G : ℝ) + 3 := by
        nlinarith [sq_nonneg (y i - 1)]
      apply Finset.mem_Icc.mpr
      constructor
      · apply Int.le_floor.mpr
        norm_num only [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat]
        exact lower
      · apply Int.floor_le_iff.mpr
        norm_num only [Int.cast_add, Int.cast_natCast, Int.cast_ofNat]
        linarith
    exact ⟨z, Finset.mem_filter.mpr ⟨zbounded, y, ybound, coordinates⟩, coordinates⟩

/-- Every image of a closed coordinate unit box under an L2 linear
contraction is covered by at most (exp(2*pi))^(F+G) translated half-open unit
boxes. The finite family is chosen before the point of the input box.
This statement includes F=0 and G=0 without exceptional hypotheses. -/
theorem exists_unit_box_cover_of_l2_contraction (F G : ℕ)
    (P : EuclideanSpace ℝ (Fin G) →L[ℝ] EuclideanSpace ℝ (Fin F))
    (contractive : ‖P‖ ≤ 1) (corner : EuclideanSpace ℝ (Fin G)) :
    ∃ cells : Finset (Fin F → ℤ),
      (cells.card : ℝ) ≤ Real.exp (2 * Real.pi) ^ (F + G) ∧
      ∀ x : EuclideanSpace ℝ (Fin G),
        (∀ i, corner i ≤ x i ∧ x i ≤ corner i + 1) →
        ∃ z ∈ cells, ∀ j,
          (P corner) j + (z j : ℝ) ≤ (P x) j ∧
            (P x) j < (P corner) j + (z j : ℝ) + 1 := by
  obtain ⟨cells, meets, covers⟩ := exists_cells_covering_sum_sq_ball F G
  refine ⟨cells, card_unit_cells_meeting_ball_le F G cells meets, ?_⟩
  intro x xbox
  have inputSquared : ‖x - corner‖ ^ 2 ≤ (G : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      (∑ i, ((x - corner) i) ^ 2) ≤ ∑ _i : Fin G, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        obtain ⟨lower, upper⟩ := xbox i
        change (x i - corner i) ^ 2 ≤ 1
        have nonnegative : 0 ≤ x i - corner i := by linarith
        have leOne : x i - corner i ≤ 1 := by linarith
        simpa only [one_pow] using (sq_le_sq₀ nonnegative zero_le_one).mpr leOne
      _ = (G : ℝ) := by simp
  have contraction : ‖P (x - corner)‖ ≤ ‖x - corner‖ := by
    calc
      ‖P (x - corner)‖ ≤ ‖P‖ * ‖x - corner‖ := P.le_opNorm _
      _ ≤ 1 * ‖x - corner‖ := mul_le_mul_of_nonneg_right contractive (norm_nonneg _)
      _ = ‖x - corner‖ := one_mul _
  have outputSquared : ∑ j, ((P (x - corner)) j) ^ 2 ≤ (G : ℝ) := by
    rw [← EuclideanSpace.real_norm_sq_eq]
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr contraction).trans inputSquared
  obtain ⟨z, zcells, coordinates⟩ := covers (fun j => (P (x - corner)) j) outputSquared
  refine ⟨z, zcells, ?_⟩
  intro j
  have coordinate := coordinates j
  have mapCoordinate : (P (x - corner)) j = (P x) j - (P corner) j := by
    exact congrArg (fun y : EuclideanSpace ℝ (Fin F) => y j) (map_sub P x corner)
  rw [mapCoordinate] at coordinate
  constructor <;> linarith [coordinate.1, coordinate.2]

end Boltzmann.Estimates.ContractiveBoxImageCover

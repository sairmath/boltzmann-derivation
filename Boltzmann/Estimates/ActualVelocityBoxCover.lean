module

public import Boltzmann.Estimates.AnisotropicContractionImageCover
public import Boltzmann.Estimates.ActualVelocityCoordinateBudget

/-!
# Actual tagged velocity-input boxes for Proposition 9.9


The source coordinates are original ends PLUS a tagged copy of every edge
of every unselected terminal component. These are not identified with the
paper's union G. The target has d coordinates per selected component. The
displayed Euclidean contraction is the remaining exploration-map premise;
neither its construction nor the selected normal-{3} orientation is claimed
here. Positive selected atom count and elementary-or-empty unselected shape
are the only structural facts needed for this quantitative application.

We construct the finite target unit-box family before the input vector.
Its count keeps the ORIGINAL anisotropic end radii. All unselected edges,
including empty components, are charged to the literal complement count K.
The fixed dimensional factor is absorbed using the proved 5dN+9dK budget.
Thus C(d)^N times L^((1+8d max(0,Cv))K) suffices, without a global component
count assumption. Zero dimensions, zero atoms and empty products are kept.
No input cover, width-product identity or cardinal bound is assumed.
-/

@[expose] public section

set_option autoImplicit false

namespace Boltzmann.Molecule.ActualVelocityBoxCover

open Classical ActualProfileCutTree ActualCutTreeFinalComponentOrder
open scoped BigOperators

noncomputable section

private theorem tagged_radius_product {E B : Type*} [Fintype E] [Fintype B]
    (d : ℕ) (X : E → ℝ) (s : ℝ)
    (name : (Fin d × (E ⊕ B)) ≃ Fin (Fintype.card (Fin d × (E ⊕ B)))) :
    (∏ i, Sum.elim X (fun _ : B => s) (name.symm i).2) =
      (∏ e, X e ^ d) * s ^ (d * Fintype.card B) := by
  calc
    _ = ∏ z : Fin d × (E ⊕ B), Sum.elim X (fun _ : B => s) z.2 :=
      name.symm.prod_comp (fun z => Sum.elim X (fun _ : B => s) z.2)
    _ = ((∏ e, X e) * s ^ Fintype.card B) ^ d := by
      rw [Fintype.prod_prod_type]
      simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = _ := by rw [mul_pow, ← Finset.prod_pow, ← pow_mul, Nat.mul_comm]

/-- A finite unit-box family for every explicitly contractive map on the
actual tagged input coordinates. Constants and threshold precede the
molecule; the chosen boxes precede all concrete velocity-coordinate values.
The radius conditions use the original end names and every bad-edge name,
with no assertion that tagged repeated labels are distinct original edges. -/
theorem exists_actual_tagged_velocity_box_cover
    (d : ℕ) (Cv L : ℝ) (large : 3 ≤ L)
    (threshold : (6 * Real.exp (2 * Real.pi)) ^ (9 * d) ≤ L)
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (selected : Finset (TerminalComponent tree))
    (positive : ∀ terminal ∈ selected,
      0 < (terminalData tree terminal).incidence.atomCount)
    (shapes : ∀ terminal : TerminalComponent tree, terminal ∉ selected →
      (terminalData tree terminal).incidence.PieceIsElementary Finset.univ Finset.univ ∨
        (terminalData tree terminal).incidence.atomCount = 0)
    (X : ↥data.incidence.endEdges → ℝ) (radiusOne : ∀ e, 1 ≤ X e) :
    let Bad := Σ terminal : ↥(Finset.univ \ selected),
      (terminalData tree terminal.1).incidence.Edge
    let Input := Fin d × (↥data.incidence.endEdges ⊕ Bad)
    let name := Fintype.equivFin Input
    ∀ P : EuclideanSpace ℝ (Fin (Fintype.card Input)) →L[ℝ]
        EuclideanSpace ℝ (Fin (d * selected.card)), ‖P‖ ≤ 1 →
      ∃ boxes : Finset (Fin (d * selected.card) → ℝ),
        (boxes.card : ℝ) ≤
          ((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^ data.incidence.atomCount *
            L ^ ((1 + 8 * (d : ℝ) * max 0 Cv) * ((Finset.univ \ selected).card : ℝ)) *
            ∏ e : ↥data.incidence.endEdges, X e ^ d ∧
        ∀ x : EuclideanSpace ℝ (Fin (Fintype.card Input)),
          (∀ z : Input, |x (name z)| ≤ Sum.elim X (fun _ : Bad => L ^ Cv) z.2) →
          ∃ lower ∈ boxes, ∀ j, lower j ≤ (P x) j ∧ (P x) j < lower j + 1 := by
  classical
  dsimp only
  intro P contractive
  let Bad := Σ terminal : ↥(Finset.univ \ selected),
    (terminalData tree terminal.1).incidence.Edge
  let Input := Fin d × (↥data.incidence.endEdges ⊕ Bad)
  let name := Fintype.equivFin Input
  let F := d * selected.card
  let G := Fintype.card Input
  let K := (Finset.univ \ selected).card
  let c := 6 * Real.exp (2 * Real.pi)
  let speed := L ^ (max 0 Cv)
  let radius (i : Fin G) := Sum.elim X (fun _ : Bad => speed) (name.symm i).2
  let corner : EuclideanSpace ℝ (Fin G) := WithLp.toLp 2 (fun i => -radius i)
  have oneL : 1 ≤ L := by linarith
  have positiveL : 0 < L := by linarith
  have oneSpeed : 1 ≤ speed := Real.one_le_rpow oneL (le_max_left _ _)
  have oneC : 1 ≤ c := by
    have expOne : 1 ≤ Real.exp (2 * Real.pi) :=
      Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num) Real.pi_pos.le)
    dsimp only [c]
    linarith [expOne]
  have oneRadius (i : Fin G) : 1 ≤ radius i := by
    change 1 ≤ Sum.elim X (fun _ : Bad => speed) (name.symm i).2
    rcases (name.symm i).2 with e | e
    · exact radiusOne e
    · exact oneSpeed
  have badCard : Fintype.card Bad =
      ∑ terminal ∈ Finset.univ \ selected,
        (terminalData tree terminal).incidence.edgeCount := by
    simp only [Bad, Fintype.card_sigma, Identity.card]
    exact Finset.sum_coe_sort (Finset.univ \ selected)
      (fun terminal => (terminalData tree terminal).incidence.edgeCount)
  have dimension : F + G = d * (selected.card + data.incidence.endEdges.card +
      ∑ terminal ∈ Finset.univ \ selected,
        (terminalData tree terminal).incidence.edgeCount) := by
    dsimp only [F, G, Input]
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum, Fintype.card_coe, badCard]
    ring
  have radiusProduct : (∏ i : Fin G, radius i) =
      (∏ e : ↥data.incidence.endEdges, X e ^ d) * speed ^ (d * Fintype.card Bad) :=
    tagged_radius_product d X speed name
  have radiusProductNonnegative : 0 ≤ ∏ i : Fin G, radius i :=
    Finset.prod_nonneg (fun i _ => zero_le_one.trans (oneRadius i))
  have endProductNonnegative : 0 ≤ ∏ e : ↥data.incidence.endEdges, X e ^ d :=
    Finset.prod_nonneg (fun e _ => pow_nonneg (zero_le_one.trans (radiusOne e)) d)
  obtain ⟨boxes, count, cover⟩ :=
    Estimates.AnisotropicContractionImageCover.exists_anisotropic_unit_box_cover_of_l2_contraction
      F G P contractive corner (fun i => 2 * radius i) (fun i => by linarith [oneRadius i])
  have countRadius : (boxes.card : ℝ) ≤ c ^ (F + G) * ∏ i : Fin G, radius i := by
    calc
      _ ≤ (3 * Real.exp (2 * Real.pi)) ^ (F + G) *
          (2 ^ G * ∏ i : Fin G, radius i) := by
        simpa only [Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin] using count
      _ ≤ (3 * Real.exp (2 * Real.pi)) ^ (F + G) *
          (2 ^ (F + G) * ∏ i : Fin G, radius i) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : G ≤ F + G))
          radiusProductNonnegative
      _ = ((3 * Real.exp (2 * Real.pi)) * 2) ^ (F + G) *
          ∏ i : Fin G, radius i := by
        rw [mul_pow (3 * Real.exp (2 * Real.pi)) 2]
        exact (mul_assoc _ _ _).symm
      _ = _ := by
        have base : (3 * Real.exp (2 * Real.pi)) * 2 = c := by dsimp only [c]; ring
        rw [base]
  have dimensionalLoss : c ^ (F + G) ≤
      (c ^ (5 * d)) ^ data.incidence.atomCount * L ^ K := by
    rw [dimension]
    exact ActualVelocityCoordinateBudget.coordinate_exponential_le_original_loss
      tree selected positive shapes d c L oneC threshold
  have badBudget : Fintype.card Bad ≤ 8 * K := by
    rw [badCard]
    exact ActualElementaryEdgeCap.sum_unselected_terminal_edgeCount_le_eight_mul
      tree selected shapes
  have badReal : ((Fintype.card Bad : ℕ) : ℝ) ≤ 8 * (K : ℝ) := by
    exact_mod_cast badBudget
  have logarithmicLoss : L ^ K * speed ^ (d * Fintype.card Bad) ≤
      L ^ ((1 + 8 * (d : ℝ) * max 0 Cv) * (K : ℝ)) := by
    dsimp only [speed]
    rw [← Real.rpow_mul_natCast positiveL.le (max 0 Cv),
      ← Real.rpow_natCast L K, ← Real.rpow_add positiveL]
    apply Real.rpow_le_rpow_of_exponent_le oneL
    have loss := mul_le_mul_of_nonneg_left badReal
      (mul_nonneg (Nat.cast_nonneg d) (le_max_left 0 Cv))
    push_cast
    nlinarith only [loss]
  refine ⟨boxes, ?_, ?_⟩
  · calc
      (boxes.card : ℝ) ≤ c ^ (F + G) *
          ((∏ e : ↥data.incidence.endEdges, X e ^ d) *
            speed ^ (d * Fintype.card Bad)) := by rwa [radiusProduct] at countRadius
      _ ≤ ((c ^ (5 * d)) ^ data.incidence.atomCount * L ^ K) *
          ((∏ e : ↥data.incidence.endEdges, X e ^ d) *
            speed ^ (d * Fintype.card Bad)) :=
        mul_le_mul_of_nonneg_right dimensionalLoss
          (mul_nonneg endProductNonnegative (pow_nonneg (zero_le_one.trans oneSpeed) _))
      _ = (c ^ (5 * d)) ^ data.incidence.atomCount *
          (L ^ K * speed ^ (d * Fintype.card Bad)) *
            ∏ e : ↥data.incidence.endEdges, X e ^ d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left logarithmicLoss (by positivity)) endProductNonnegative
  · intro x bounds
    apply cover x
    intro i
    have original := bounds (name.symm i)
    rw [name.apply_symm_apply] at original
    change |x i| ≤ Sum.elim X (fun _ : Bad => L ^ Cv) (name.symm i).2 at original
    have enlarged : |x i| ≤ radius i := by
      change |x i| ≤ Sum.elim X (fun _ : Bad => speed) (name.symm i).2
      cases side : (name.symm i).2 with
      | inl e => simpa only [side, Sum.elim_inl] using original
      | inr e =>
        simp only [side, Sum.elim_inr] at original
        exact original.trans
          (Real.rpow_le_rpow_of_exponent_le oneL (le_max_right 0 Cv))
    have both := abs_le.mp enlarged
    change -radius i ≤ x i ∧ x i ≤ -radius i + 2 * radius i
    constructor <;> linarith [both.1, both.2]

end

end Boltzmann.Molecule.ActualVelocityBoxCover

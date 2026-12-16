module

public import Boltzmann.Molecule.Cutting.ToyGoodness

/-!
# A quantitative obstruction to `{33B}` goodness under velocity scaling

The exact existing exponent is `upsilon = 1 / 3^(d+1)`. Thus a positive
far factor `q = epsilon^upsilon` obeys `q^(3^(d+1)) = epsilon`.
If `q` is bounded by a time gap `delta <= 1` and all candidate end-velocity
gaps are at most `G * epsilon`, the two conditions of (9.48) are incompatible
when `G * delta^2 < 1`.

The application extracts the actual same-atom end ports and distinct atom
pair from the existing goodness predicate and evaluates their support-wide
inequalities at a supplied supported reader. It neither constructs that
reader nor identifies any input function's support. In particular it does
not exclude general regular states or make a claim about a whole molecule's
physical realization.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

private theorem scaling_upsilon_eq_inv (d : ℕ) :
    initialLinkUpsilon d = ((3 ^ (d + 1) : ℕ) : ℝ)⁻¹ := by
  have hexponent : -(d : ℤ) - 1 = -((d + 1 : ℕ) : ℤ) := by omega
  unfold initialLinkUpsilon
  rw [hexponent, zpow_neg, zpow_natCast]
  norm_cast

private theorem scaling_farFactor_pow (d : ℕ) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) :
    initialLinkFarFactor d epsilon ^ (3 ^ (d + 1)) = epsilon := by
  rw [initialLinkFarFactor, scaling_upsilon_eq_inv]
  exact Real.rpow_inv_natCast_pow hepsilon.le (by positivity)

/-- The literal far factor cannot satisfy both scaled (9.48) bounds under
the displayed strict numerical obstruction, in any natural dimension. -/
theorem toy_initialLinkFarFactor_scaling_incompatible (d : ℕ)
    {epsilon delta G : ℝ} (hepsilon : 0 < epsilon)
    (hdelta : 0 ≤ delta) (hG : 0 ≤ G) (hdelta_one : delta ≤ 1)
    (hsmall : G * delta ^ 2 < 1)
    (htime : initialLinkFarFactor d epsilon ≤ delta)
    (hvelocity : initialLinkFarFactor d epsilon ≤ G * epsilon) : False := by
  let q := initialLinkFarFactor d epsilon
  have hq : 0 < q := initialLinkFarFactor_pos hepsilon
  have hq_one : q ≤ 1 := htime.trans hdelta_one
  have hk : 3 ≤ 3 ^ (d + 1) := Nat.le_self_pow (by omega) 3
  have hepsilon_cube : epsilon ≤ q ^ 3 := by
    rw [← scaling_farFactor_pow d hepsilon]
    exact pow_le_pow_of_le_one hq.le hq_one hk
  have hsquare : q ^ 2 ≤ delta ^ 2 := by nlinarith
  have hbound : q ≤ q * (G * delta ^ 2) := calc
    q ≤ G * epsilon := hvelocity
    _ ≤ G * q ^ 3 := mul_le_mul_of_nonneg_left hepsilon_cube hG
    _ = q * (G * q ^ 2) := by ring
    _ ≤ q * (G * delta ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsquare hG) hq.le
  have hstrict : q * (G * delta ^ 2) < q := by
    simpa using mul_lt_mul_of_pos_left hsmall hq
  exact (lt_irrefl q) (hbound.trans_lt hstrict)

namespace RawIncidence

variable {M : RawIncidence}

/-- A supported reader with these bounds prevents actual `{33B}` goodness.
The velocity hypothesis concerns only distinct actual end edges at the
same original atom; no different edge or port witnesses are substituted. -/
theorem toy_not_goodThirtyThreeB_of_scaling
    {d : ℕ} {epsilon delta G : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    {S A : Finset M.Atom}
    (z : Definition73AllEdgeRealAssociatedVariables d M) (hz : z ∈ support)
    (hepsilon : 0 < epsilon) (hdelta : 0 ≤ delta) (hG : 0 ≤ G)
    (hdelta_one : delta ≤ 1) (hsmall : G * delta ^ 2 < 1)
    (htime : ∀ m ∈ A, ∀ n ∈ A, m ≠ n → |z.2 m - z.2 n| ≤ delta)
    (hvelocity : ∀ a ∈ A, ∀ p q : M.Port,
      M.portAtom p = a → M.portAtom q = a → M.portEdge p ≠ M.portEdge q →
      (∃ status, M.piecePortForm S A p = .nonemptyEnd status) →
      (∃ status, M.piecePortForm S A q = .nonemptyEnd status) →
      dist (z.1 (M.portEdge p)).2 (z.1 (M.portEdge q)).2 ≤ G * epsilon) :
    ¬ M.ToyGoodThirtyThreeB d epsilon support S A := by
  classical
  rintro ⟨_, m, n, hmn, hA, _, _, a, ha, p, q, hp, hq, hpq,
    hpe, hqe, hv, ht⟩
  have hm : m ∈ A := by rw [hA]; simp
  have hn : n ∈ A := by rw [hA]; simp
  exact toy_initialLinkFarFactor_scaling_incompatible d hepsilon hdelta hG
    hdelta_one hsmall ((ht z hz).trans (htime m hm n hn hmn))
    ((hv z hz).trans (hvelocity a ha p q hp hq hpq hpe hqe))

/-- On an actual `{33B}` shape, the same obstruction rules out the full
good-`{33}` predicate, since its `{33A}` alternative is structurally excluded. -/
theorem toy_not_goodThirtyThree_of_B_scaling
    {layers : LayerData M} {d : ℕ} {epsilon delta G : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    {S A : Finset M.Atom} (hB : M.PieceIsThirtyThreeB S A)
    (z : Definition73AllEdgeRealAssociatedVariables d M) (hz : z ∈ support)
    (hepsilon : 0 < epsilon) (hdelta : 0 ≤ delta) (hG : 0 ≤ G)
    (hdelta_one : delta ≤ 1) (hsmall : G * delta ^ 2 < 1)
    (htime : ∀ m ∈ A, ∀ n ∈ A, m ≠ n → |z.2 m - z.2 n| ≤ delta)
    (hvelocity : ∀ a ∈ A, ∀ p q : M.Port,
      M.portAtom p = a → M.portAtom q = a → M.portEdge p ≠ M.portEdge q →
      (∃ status, M.piecePortForm S A p = .nonemptyEnd status) →
      (∃ status, M.piecePortForm S A q = .nonemptyEnd status) →
      dist (z.1 (M.portEdge p)).2 (z.1 (M.portEdge q)).2 ≤ G * epsilon) :
    ¬ M.ToyGoodThirtyThree layers d epsilon support S A := by
  rintro (hgood | hgood)
  · exact hB.2 hgood.1
  · exact toy_not_goodThirtyThreeB_of_scaling z hz hepsilon hdelta hG
      hdelta_one hsmall htime hvelocity hgood

/-- In particular, a time-gap bound `11/18` and end-velocity bound
`2 * epsilon` cannot meet (9.48): `2 * (11/18)^2 = 121/162 < 1`. -/
theorem toy_not_goodThirtyThree_of_B_scaling_two
    {layers : LayerData M} {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    {S A : Finset M.Atom} (hB : M.PieceIsThirtyThreeB S A)
    (z : Definition73AllEdgeRealAssociatedVariables d M) (hz : z ∈ support)
    (hepsilon : 0 < epsilon)
    (htime : ∀ m ∈ A, ∀ n ∈ A, m ≠ n → |z.2 m - z.2 n| ≤ (11 / 18 : ℝ))
    (hvelocity : ∀ a ∈ A, ∀ p q : M.Port,
      M.portAtom p = a → M.portAtom q = a → M.portEdge p ≠ M.portEdge q →
      (∃ status, M.piecePortForm S A p = .nonemptyEnd status) →
      (∃ status, M.piecePortForm S A q = .nonemptyEnd status) →
      dist (z.1 (M.portEdge p)).2 (z.1 (M.portEdge q)).2 ≤ 2 * epsilon) :
    ¬ M.ToyGoodThirtyThree layers d epsilon support S A := by
  exact toy_not_goodThirtyThree_of_B_scaling hB z hz hepsilon
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) htime hvelocity

end RawIncidence
end Boltzmann.Molecule

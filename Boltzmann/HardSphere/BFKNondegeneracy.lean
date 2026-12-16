module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Nondegeneracy of the hard-sphere collision cylinders

This is Lemma 1 of the supplied `latex/BFK.tex`. The ambient configuration
space carries the Euclidean product norm. An arbitrary simple graph specifies
the chosen unordered particle pairs. The proof contracts each connected
component about one of its vertices. The deliberately nonoptimal constant
depends only on the number of particles.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere.BFK

open scoped NNReal

/-- The genuine Euclidean configuration space of `N` particles in `ℝᵈ`. -/
abbrev Configuration (N d : ℕ) := PiLp 2 (fun _ : Fin N => EuclideanSpace ℝ (Fin d))

/-- The closed collision cylinder associated with a particle pair. -/
def cylinder {N d : ℕ} (i j : Fin N) : Set (Configuration N d) :=
  {x | ‖x i - x j‖ ≤ 1}

/-- The intersection of all collision cylinders selected by a graph. -/
def cylinderIntersection {N d : ℕ} (G : SimpleGraph (Fin N)) : Set (Configuration N d) :=
  {x | ∀ i j, G.Adj i j → x ∈ cylinder i j}

private theorem cylinder_nonempty {N d : ℕ} (i j : Fin N) :
    (cylinder (d := d) i j).Nonempty := by
  exact ⟨0, by simp [cylinder]⟩

private theorem norm_pair_le {N d : ℕ} (y z : Configuration N d) (i j : Fin N)
    (hz : z ∈ cylinder i j) : ‖y i - y j‖ ≤ 1 + 2 * dist y z := by
  have hi : ‖y i - z i‖ ≤ dist y z := by
    simpa [dist_eq_norm] using PiLp.norm_apply_le (y - z) i
  have hj : ‖z j - y j‖ ≤ dist y z := by
    simpa [dist_eq_norm, norm_sub_rev] using PiLp.norm_apply_le (y - z) j
  have heq : y i - y j = (y i - z i) + (z i - z j) + (z j - y j) := by abel
  rw [heq]
  have htri : ‖(y i - z i) + (z i - z j) + (z j - y j)‖ ≤
      ‖y i - z i‖ + ‖z i - z j‖ + ‖z j - y j‖ := norm_add₃_le
  dsimp [cylinder] at hz
  linarith

/-- Each pair distance is controlled by distance to its collision cylinder. -/
theorem pair_norm_le_one_add_two_infDist {N d : ℕ}
    (y : Configuration N d) (i j : Fin N) :
    ‖y i - y j‖ ≤ 1 + 2 * Metric.infDist y (cylinder i j) := by
  have h : (‖y i - y j‖ - 1) / 2 ≤ Metric.infDist y (cylinder i j) := by
    apply (Metric.le_infDist (cylinder_nonempty i j)).2
    intro z hz
    have := norm_pair_le y z i j hz
    linarith
  linarith

private theorem walk_norm_le {N d : ℕ} (G : SimpleGraph (Fin N))
    (y : Configuration N d) {R : ℝ}
    (hedge : ∀ i j, G.Adj i j → ‖y i - y j‖ ≤ R)
    {i j : Fin N} (p : G.Walk i j) : ‖y i - y j‖ ≤ p.length * R := by
  induction p with
  | nil => simp
  | @cons i k j hik p ih =>
      have h : ‖y i - y j‖ ≤ ‖y i - y k‖ + ‖y k - y j‖ := by
        simpa only [dist_eq_norm] using dist_triangle (y i) (y k) (y j)
      have he := hedge i k hik
      simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
      nlinarith

private theorem reachable_norm_le {N d : ℕ} (G : SimpleGraph (Fin N))
    (y : Configuration N d) {R : ℝ} (hR : 0 ≤ R)
    (hedge : ∀ i j, G.Adj i j → ‖y i - y j‖ ≤ R)
    {i j : Fin N} (hij : G.Reachable i j) : ‖y i - y j‖ ≤ (N : ℝ) * R := by
  obtain ⟨p, hp⟩ := hij.exists_isPath
  refine (walk_norm_le G y hedge p).trans ?_
  apply mul_le_mul_of_nonneg_right _ hR
  exact_mod_cast Nat.le_of_lt (by simpa using hp.length_lt)

private theorem configuration_norm_le {N d : ℕ} (x : Configuration N d) {R : ℝ}
    (hR : 0 ≤ R) (hx : ∀ i, ‖x i‖ ≤ R) : ‖x‖ ≤ (N + 1 : ℝ) * R := by
  have hsq : ‖x‖ ^ 2 ≤ (N : ℝ) * R ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      ∑ i : Fin N, ‖x i‖ ^ 2 ≤ ∑ _i : Fin N, R ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        exact pow_le_pow_left₀ (norm_nonneg _) (hx i) 2
      _ = (N : ℝ) * R ^ 2 := by simp
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hN2 : (N : ℝ) ≤ (N + 1 : ℝ) ^ 2 := by nlinarith
  have hm := mul_le_mul_of_nonneg_right hN2 (sq_nonneg R)
  have hpos : 0 ≤ (N + 1 : ℝ) * R := mul_nonneg (by positivity) hR
  nlinarith [norm_nonneg x]

/-- Connected-component contraction produces a point in every selected cylinder,
with an explicit Euclidean displacement bound. The empty graph and `N = 0`
are included. -/
theorem exists_mem_cylinderIntersection_dist_le {N d : ℕ}
    (G : SimpleGraph (Fin N)) (y : Configuration N d) {δ : ℝ} (hδ : 0 ≤ δ)
    (hedge : ∀ i j, G.Adj i j → Metric.infDist y (cylinder i j) ≤ δ) :
    ∃ z ∈ cylinderIntersection G, dist y z ≤ 2 * (N + 1 : ℝ) ^ 2 * δ := by
  classical
  let R : ℝ := 1 + 2 * δ
  have hR : 0 < R := by dsimp [R]; linarith
  have hpair : ∀ i j, G.Adj i j → ‖y i - y j‖ ≤ R := by
    intro i j hij
    have := pair_norm_le_one_add_two_infDist y i j
    have := hedge i j hij
    dsimp [R]
    linarith
  let root : Fin N → Fin N := fun i => (G.connectedComponentMk i).out
  have hroot : ∀ i, G.Reachable i (root i) := by
    intro i
    apply SimpleGraph.ConnectedComponent.exact
    exact (Quot.out_eq (G.connectedComponentMk i)).symm
  have hroot_eq : ∀ i j, G.Adj i j → root i = root j := by
    intro i j hij
    exact congrArg Quot.out (SimpleGraph.ConnectedComponent.sound hij.reachable)
  let z : Configuration N d := WithLp.toLp 2
    (fun i => y (root i) + R⁻¹ • (y i - y (root i)))
  have hz : z ∈ cylinderIntersection G := by
    intro i j hij
    have heq : z i - z j = R⁻¹ • (y i - y j) := by
      change (y (root i) + R⁻¹ • (y i - y (root i))) -
        (y (root j) + R⁻¹ • (y j - y (root j))) = _
      rw [hroot_eq i j hij]
      module
    change ‖z i - z j‖ ≤ 1
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    calc
      R⁻¹ * ‖y i - y j‖ ≤ R⁻¹ * R :=
        mul_le_mul_of_nonneg_left (hpair i j hij) (le_of_lt (inv_pos.mpr hR))
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hR)
  have hcoord : ∀ i, ‖(y - z) i‖ ≤ 2 * (N : ℝ) * δ := by
    intro i
    have hd := reachable_norm_le G y (le_of_lt hR) hpair (hroot i)
    have heq : (y - z) i = (2 * δ / R) • (y i - y (root i)) := by
      change y i - (y (root i) + R⁻¹ • (y i - y (root i))) = _
      have he : (1 : ℝ) - R⁻¹ = 2 * δ / R := by
        dsimp [R]
        field_simp
        ring
      rw [← he]
      module
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      2 * δ / R * ‖y i - y (root i)‖ ≤ 2 * δ / R * ((N : ℝ) * R) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
      _ = 2 * (N : ℝ) * δ := by field_simp
  refine ⟨z, hz, ?_⟩
  rw [dist_eq_norm]
  have hn := configuration_norm_le (y - z) (by positivity) hcoord
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hb : (N + 1 : ℝ) * (2 * (N : ℝ) * δ) ≤ 2 * (N + 1 : ℝ) ^ 2 * δ := by
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ N + 1) hδ]
  exact hn.trans hb

/-- BFK nondegeneracy in upper-bound form, for every subset of unordered pairs. -/
theorem infDist_cylinderIntersection_le {N d : ℕ}
    (G : SimpleGraph (Fin N)) (y : Configuration N d) {δ : ℝ} (hδ : 0 ≤ δ)
    (hedge : ∀ i j, G.Adj i j → Metric.infDist y (cylinder i j) ≤ δ) :
    Metric.infDist y (cylinderIntersection G) ≤ 2 * (N + 1 : ℝ) ^ 2 * δ := by
  obtain ⟨z, hz, hd⟩ := exists_mem_cylinderIntersection_dist_le G y hδ hedge
  exact (Metric.infDist_le_dist_of_mem hz).trans hd

/-- The maximum of the distances to the selected cylinders; the value for an
empty edge set is zero. Each unordered edge appears twice, which does not
change a maximum. -/
def maxCylinderDistance {N d : ℕ} (G : SimpleGraph (Fin N))
    (y : Configuration N d) : ℝ≥0 := by
  classical
  exact Finset.univ.sup (fun ij : Fin N × Fin N =>
    if G.Adj ij.1 ij.2 then Metric.infNndist y (cylinder ij.1 ij.2) else 0)

/-- Every selected cylinder distance is bounded by the finite maximum. -/
theorem infDist_cylinder_le_max {N d : ℕ} (G : SimpleGraph (Fin N))
    (y : Configuration N d) (i j : Fin N) (hij : G.Adj i j) :
    Metric.infDist y (cylinder i j) ≤ (maxCylinderDistance G y : ℝ) := by
  classical
  have h : Metric.infNndist y (cylinder i j) ≤ maxCylinderDistance G y := by
    unfold maxCylinderDistance
    simpa only [ite_eq_left hij] using
      (Finset.le_sup (f := fun ij : Fin N × Fin N =>
        if G.Adj ij.1 ij.2 then Metric.infNndist y (cylinder ij.1 ij.2) else 0)
        (Finset.mem_univ (i, j)))
  exact_mod_cast h

/-- The source nondegeneracy inequality with the uniform explicit constant
`c = (2 (N + 1)²)⁻¹`. No connectedness or nonempty edge set is required. -/
theorem cylinder_nondegeneracy {N d : ℕ} (G : SimpleGraph (Fin N))
    (y : Configuration N d) :
    (2 * (N + 1 : ℝ) ^ 2)⁻¹ * Metric.infDist y (cylinderIntersection G) ≤
      (maxCylinderDistance G y : ℝ) := by
  have hedge : ∀ i j, G.Adj i j →
      Metric.infDist y (cylinder i j) ≤ (maxCylinderDistance G y : ℝ) := by
    intro i j hij
    exact infDist_cylinder_le_max G y i j hij
  have h := infDist_cylinderIntersection_le G y (NNReal.coe_nonneg _) hedge
  have hC : 0 < 2 * (N + 1 : ℝ) ^ 2 := by positivity
  rw [inv_mul_eq_div, div_le_iff₀ hC]
  nlinarith

/-- Lemma 1 of `BFK.tex`: one strictly positive constant works simultaneously
for every edge subset and every Euclidean configuration. -/
theorem exists_cylinder_nondegeneracy_constant (N d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (G : SimpleGraph (Fin N)) (y : Configuration N d),
      c * Metric.infDist y (cylinderIntersection G) ≤ (maxCylinderDistance G y : ℝ) := by
  refine ⟨(2 * (N + 1 : ℝ) ^ 2)⁻¹, by positivity, ?_⟩
  exact cylinder_nondegeneracy

private theorem exists_strict_coordinate_contraction {N d : ℕ}
    (G : SimpleGraph (Fin N)) (y : Configuration N d) {δ : ℝ} (hδ : 0 < δ)
    (hedge : ∀ i j, G.Adj i j → Metric.infDist y (cylinder i j) ≤ δ) :
    ∃ z ∈ cylinderIntersection (d := d) G,
      (∀ i j, G.Adj i j → ‖z i - z j‖ < 1) ∧
      (∀ i, ‖(y - z) i‖ ≤ 4 * (N : ℝ) * δ) := by
  classical
  let R : ℝ := 1 + 4 * δ
  have hR : 0 < R := by dsimp [R]; linarith
  have hpair : ∀ i j, G.Adj i j → ‖y i - y j‖ < R := by
    intro i j hij
    have := pair_norm_le_one_add_two_infDist y i j
    have := hedge i j hij
    dsimp [R]
    linarith
  let root : Fin N → Fin N := fun i => (G.connectedComponentMk i).out
  have hroot : ∀ i, G.Reachable i (root i) := by
    intro i
    apply SimpleGraph.ConnectedComponent.exact
    exact (Quot.out_eq (G.connectedComponentMk i)).symm
  have hroot_eq : ∀ i j, G.Adj i j → root i = root j := by
    intro i j hij
    exact congrArg Quot.out (SimpleGraph.ConnectedComponent.sound hij.reachable)
  let z : Configuration N d := WithLp.toLp 2
    (fun i => y (root i) + R⁻¹ • (y i - y (root i)))
  have hz : ∀ i j, G.Adj i j → ‖z i - z j‖ < 1 := by
    intro i j hij
    have heq : z i - z j = R⁻¹ • (y i - y j) := by
      change (y (root i) + R⁻¹ • (y i - y (root i))) -
        (y (root j) + R⁻¹ • (y j - y (root j))) = _
      rw [hroot_eq i j hij]
      module
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    calc
      R⁻¹ * ‖y i - y j‖ < R⁻¹ * R := mul_lt_mul_of_pos_left (hpair i j hij) (by positivity)
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hR)
  have hcoord : ∀ i, ‖(y - z) i‖ ≤ 4 * (N : ℝ) * δ := by
    intro i
    have hd := reachable_norm_le G y (le_of_lt hR)
      (fun i j hij => (hpair i j hij).le) (hroot i)
    have heq : (y - z) i = (4 * δ / R) • (y i - y (root i)) := by
      change y i - (y (root i) + R⁻¹ • (y i - y (root i))) = _
      have he : (1 : ℝ) - R⁻¹ = 4 * δ / R := by
        dsimp [R]
        field_simp
        ring
      rw [← he]
      module
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      4 * δ / R * ‖y i - y (root i)‖ ≤ 4 * δ / R * ((N : ℝ) * R) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
      _ = 4 * (N : ℝ) * δ := by field_simp
  exact ⟨z, fun i j hij => (hz i j hij).le, hz, hcoord⟩

/-- A strictly positive cylinder-distance bound also produces a point in
the strict common interior. Contracting by `(1 + 4 δ)⁻¹`, instead of
`(1 + 2 δ)⁻¹`, retains a uniform distance estimate and gives strict supporting
separation for all actual collisions. -/
theorem exists_strict_cylinderIntersection_dist_le {N d : ℕ}
    (G : SimpleGraph (Fin N)) (y : Configuration N d) {δ : ℝ} (hδ : 0 < δ)
    (hedge : ∀ i j, G.Adj i j → Metric.infDist y (cylinder i j) ≤ δ) :
    ∃ z ∈ cylinderIntersection G,
      (∀ i j, G.Adj i j → ‖z i - z j‖ < 1) ∧
      dist y z ≤ 4 * (N + 1 : ℝ) ^ 2 * δ := by
  obtain ⟨z, hz, hstrict, hcoord⟩ := exists_strict_coordinate_contraction G y hδ hedge
  refine ⟨z, hz, hstrict, ?_⟩
  rw [dist_eq_norm]
  have hn := configuration_norm_le (y - z) (by positivity) hcoord
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hb : (N + 1 : ℝ) * (4 * (N : ℝ) * δ) ≤ 4 * (N + 1 : ℝ) ^ 2 * δ := by
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ N + 1) hδ.le]
  exact hn.trans hb

private theorem configuration_norm_le_sqrt {N d : ℕ} (x : Configuration N d)
    {R : ℝ} (hR : 0 ≤ R) (hx : ∀ i, ‖x i‖ ≤ R) :
    ‖x‖ ≤ Real.sqrt N * R := by
  have hsq : ‖x‖ ^ 2 ≤ (N : ℝ) * R ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      ∑ i : Fin N, ‖x i‖ ^ 2 ≤ ∑ _i : Fin N, R ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        exact pow_le_pow_left₀ (norm_nonneg _) (hx i) 2
      _ = (N : ℝ) * R ^ 2 := by simp
  have hsqrt : (Real.sqrt (N : ℝ)) ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg _)
  have he : (Real.sqrt (N : ℝ) * R) ^ 2 = (N : ℝ) * R ^ 2 := by
    rw [mul_pow, hsqrt]
  have hp : 0 ≤ Real.sqrt (N : ℝ) * R := mul_nonneg (Real.sqrt_nonneg _) hR
  nlinarith [norm_nonneg x]

/-- The Euclidean square-sum gives the sharper strict-intersection constant
`4 N √N`, retaining the source's `N^(3/2)` scale. -/
theorem exists_strict_cylinderIntersection_dist_le_sqrt {N d : ℕ}
    (G : SimpleGraph (Fin N)) (y : Configuration N d) {δ : ℝ} (hδ : 0 < δ)
    (hedge : ∀ i j, G.Adj i j → Metric.infDist y (cylinder i j) ≤ δ) :
    ∃ z ∈ cylinderIntersection G,
      (∀ i j, G.Adj i j → ‖z i - z j‖ < 1) ∧
      dist y z ≤ 4 * (N : ℝ) * Real.sqrt N * δ := by
  obtain ⟨z, hz, hstrict, hcoord⟩ := exists_strict_coordinate_contraction G y hδ hedge
  refine ⟨z, hz, hstrict, ?_⟩
  rw [dist_eq_norm]
  have hn := configuration_norm_le_sqrt (y - z) (by positivity) hcoord
  convert hn using 1
  ring

end Boltzmann.HardSphere.BFK

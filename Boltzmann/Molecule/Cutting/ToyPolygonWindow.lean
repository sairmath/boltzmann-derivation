module

public import Boltzmann.Molecule.Cutting.ToyPolygonTimes

/-!
# Original polygon crossing times in the two-layer window

The principal angle is an explicit function of the sum of the original
labels modulo the original even particle number. Periodicity transports
the already-proved literal crossing formula to this angle. Every crossing
of distinct original labels is then classified against the physical time
window; no pairing or atom correspondence is inferred from a count.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

/-- Explicit principal representative of the original pair-sum residue.
The half-step offset stays literal, and subtraction is in the real numbers. -/
def toyPolygonPrincipalAngle (m : ℕ) (residue : Fin (2 * m + 2)) : ℝ :=
  if residue.val ≤ m + 1 then
    ((residue.val : ℝ) - 1 / 2) * (Real.pi / (2 * m + 2))
  else ((residue.val : ℝ) - 1 / 2 - (2 * m + 2)) * (Real.pi / (2 * m + 2))

/-- The explicit original-residue angle lies strictly between the tangent
poles. This bound does not require a distinct-pair assumption. -/
theorem toyPolygonPrincipalAngle_mem_Ioo (m : ℕ) (hm : 2 ≤ m)
    (residue : Fin (2 * m + 2)) :
    toyPolygonPrincipalAngle m residue ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  let alpha : ℝ := Real.pi / (2 * m + 2)
  have hN : (0 : ℝ) < 2 * m + 2 := by positivity
  have ha : 0 < alpha := div_pos Real.pi_pos hN
  have hscale : (2 * (m : ℝ) + 2) * alpha = Real.pi := by
    dsimp [alpha]
    field_simp
  have hrzero : (0 : ℝ) ≤ residue.val := by positivity
  have hrlt : (residue.val : ℝ) < 2 * m + 2 := by exact_mod_cast residue.isLt
  have hmreal : (2 : ℝ) ≤ m := by exact_mod_cast hm
  unfold toyPolygonPrincipalAngle
  split_ifs with hcut
  · have hrle : (residue.val : ℝ) ≤ m + 1 := by exact_mod_cast hcut
    change -(Real.pi / 2) < ((residue.val : ℝ) - 1 / 2) * alpha ∧
      ((residue.val : ℝ) - 1 / 2) * alpha < Real.pi / 2
    constructor <;> nlinarith
  · have hrge : (m : ℝ) + 2 ≤ residue.val := by exact_mod_cast (show m + 2 ≤ residue.val by omega)
    have hrle : (residue.val : ℝ) ≤ 2 * m + 1 := by
      exact_mod_cast (show residue.val ≤ 2 * m + 1 by omega)
    change -(Real.pi / 2) < ((residue.val : ℝ) - 1 / 2 - (2 * m + 2)) * alpha ∧
      ((residue.val : ℝ) - 1 / 2 - (2 * m + 2)) * alpha < Real.pi / 2
    constructor <;> nlinarith

/-- The mean angle of the same original labels has exactly the tangent
of their explicit principal residue; no relabeling is performed. -/
theorem toy_polygon_mean_tan_eq_principal (m : ℕ)
    (first second : Fin (2 * m + 2)) :
    Real.tan (((2 * (first.val : ℝ) - 1 / 2) * (Real.pi / (2 * m + 2)) +
      (2 * (second.val : ℝ) - 1 / 2) * (Real.pi / (2 * m + 2))) / 2) =
      Real.tan (toyPolygonPrincipalAngle m
        ⟨(first.val + second.val) % (2 * m + 2), Nat.mod_lt _ (by omega)⟩) := by
  let alpha : ℝ := Real.pi / (2 * m + 2)
  let residue : Fin (2 * m + 2) :=
    ⟨(first.val + second.val) % (2 * m + 2), Nat.mod_lt _ (by omega)⟩
  let quotient := (first.val + second.val) / (2 * m + 2)
  have hN : (0 : ℝ) < 2 * m + 2 := by positivity
  have hscale : (2 * (m : ℝ) + 2) * alpha = Real.pi := by
    dsimp [alpha]
    field_simp
  have hsum : (first.val : ℝ) + second.val =
      (2 * (m : ℝ) + 2) * quotient + residue.val := by
    exact_mod_cast (Nat.div_add_mod (first.val + second.val) (2 * m + 2)).symm
  have hmean : ((2 * (first.val : ℝ) - 1 / 2) * alpha +
      (2 * (second.val : ℝ) - 1 / 2) * alpha) / 2 =
      ((residue.val : ℝ) - 1 / 2) * alpha + quotient * Real.pi := by
    calc
      _ = ((first.val : ℝ) + second.val - 1 / 2) * alpha := by ring
      _ = ((residue.val : ℝ) - 1 / 2) * alpha +
          quotient * ((2 * (m : ℝ) + 2) * alpha) := by rw [hsum]; ring
      _ = _ := by rw [hscale]
  change Real.tan (((2 * (first.val : ℝ) - 1 / 2) * alpha +
      (2 * (second.val : ℝ) - 1 / 2) * alpha) / 2) =
    Real.tan (toyPolygonPrincipalAngle m residue)
  rw [hmean, Real.tan_add_nat_mul_pi]
  unfold toyPolygonPrincipalAngle
  split_ifs
  · rfl
  · have hangle : ((residue.val : ℝ) - 1 / 2 - (2 * m + 2)) * alpha =
        ((residue.val : ℝ) - 1 / 2) * alpha - Real.pi := by
      rw [← hscale]
      ring
    change Real.tan (((residue.val : ℝ) - 1 / 2) * alpha) =
      Real.tan (((residue.val : ℝ) - 1 / 2 - (2 * m + 2)) * alpha)
    rw [hangle, Real.tan_sub_pi]

/-- The literal original affine pair time uses the explicit principal
residue. Distinct labels and positive tau discharge the original denominator
and tangent-pole conditions through the existing polygon time theorem. -/
theorem toy_polygon_crossingTime_eq_principal (m : ℕ) (hm : 2 ≤ m)
    (tau : ℝ) (htau : 0 < tau) (first second : Fin (2 * m + 2))
    (hne : first ≠ second) :
    let angle := fun label : Fin (2 * m + 2) =>
      (2 * (label.val : ℝ) - 1 / 2) * (Real.pi / (2 * m + 2))
    let c := Real.tan (2 * (Real.pi / (2 * m + 2)))
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    toyAffineCrossingTime X V first second =
      tau * (1 + Real.tan (toyPolygonPrincipalAngle m
        ⟨(first.val + second.val) % (2 * m + 2), Nat.mod_lt _ (by omega)⟩) / c) := by
  have heven : Even (2 * m + 2) := ⟨m + 1, by omega⟩
  have h := toy_polygon_crossingTime_eq (2 * m + 2) heven (by omega)
    tau htau first second hne
  dsimp only at h ⊢
  push_cast at h
  rw [toy_polygon_mean_tan_eq_principal] at h
  exact h

private theorem toy_principal_small_window (m : ℕ) (hm : 2 ≤ m)
    (residue : Fin (2 * m + 2)) :
    (toyPolygonPrincipalAngle m residue ∈
        Set.Icc (-(2 * (Real.pi / (2 * m + 2)))) (2 * (Real.pi / (2 * m + 2))) →
      residue.val = 2 * m + 1 ∨ residue.val = 0 ∨ residue.val = 1 ∨ residue.val = 2) ∧
    ((residue.val = 2 * m + 1 ∨ residue.val = 0 ∨ residue.val = 1 ∨ residue.val = 2) →
      toyPolygonPrincipalAngle m residue ∈
        Set.Ioo (-(2 * (Real.pi / (2 * m + 2)))) (2 * (Real.pi / (2 * m + 2)))) := by
  let alpha : ℝ := Real.pi / (2 * m + 2)
  have ha : 0 < alpha := div_pos Real.pi_pos (by positivity)
  have hbound := residue.isLt
  by_cases hcut : residue.val ≤ m + 1
  · rw [toyPolygonPrincipalAngle, ite_eq_left hcut]
    constructor
    · intro h
      have hle : (residue.val : ℝ) - 1 / 2 ≤ 2 :=
        (mul_le_mul_iff_left₀ ha).mp h.2
      have hrlt : (residue.val : ℝ) < 3 := by linarith
      have hrltNat : residue.val < 3 := by exact_mod_cast hrlt
      omega
    · intro h
      rcases h with hlast | hzero | hone | htwo
      · omega
      · rw [hzero]
        norm_num only [Nat.cast_zero]
        change -(2 * alpha) < -(1 / 2 : ℝ) * alpha ∧
          -(1 / 2 : ℝ) * alpha < 2 * alpha
        constructor <;> nlinarith
      · rw [hone]
        norm_num only [Nat.cast_one]
        change -(2 * alpha) < (1 / 2 : ℝ) * alpha ∧
          (1 / 2 : ℝ) * alpha < 2 * alpha
        constructor <;> nlinarith
      · rw [htwo]
        change -(2 * alpha) < ((2 : ℝ) - 1 / 2) * alpha ∧
          ((2 : ℝ) - 1 / 2) * alpha < 2 * alpha
        constructor <;> nlinarith
  · rw [toyPolygonPrincipalAngle, ite_eq_right hcut]
    constructor
    · intro h
      have hlow : (-2 : ℝ) * alpha ≤
          ((residue.val : ℝ) - 1 / 2 - (2 * m + 2)) * alpha := by
        simpa only [neg_mul] using h.1
      have hle := (mul_le_mul_iff_left₀ ha).mp hlow
      have hrgt : (2 * (m : ℝ)) < residue.val := by linarith
      have hrgtNat : 2 * m < residue.val := by exact_mod_cast hrgt
      omega
    · intro h
      rcases h with hlast | hzero | hone | htwo
      · rw [hlast]
        push_cast
        change -(2 * alpha) < ((2 * (m : ℝ) + 1) - 1 / 2 - (2 * m + 2)) * alpha ∧
          ((2 * (m : ℝ) + 1) - 1 / 2 - (2 * m + 2)) * alpha < 2 * alpha
        constructor <;> nlinarith
      · omega
      · omega
      · omega

private theorem toy_tangent_time_window (alpha tau beta : ℝ)
    (ha : 0 < alpha) (habound : 2 * alpha < Real.pi / 2) (htau : 0 < tau)
    (hbeta : beta ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (tau * (1 + Real.tan beta / Real.tan (2 * alpha)) ∈ Set.Icc 0 (2 * tau) ↔
      beta ∈ Set.Icc (-(2 * alpha)) (2 * alpha)) ∧
    (tau * (1 + Real.tan beta / Real.tan (2 * alpha)) ∈ Set.Ioo 0 (2 * tau) ↔
      beta ∈ Set.Ioo (-(2 * alpha)) (2 * alpha)) := by
  have hc : 0 < Real.tan (2 * alpha) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) habound
  let F := fun x : ℝ => tau * (1 + Real.tan x / Real.tan (2 * alpha))
  have hmono : StrictMonoOn F (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
    intro x hx y hy hxy
    apply mul_lt_mul_of_pos_left _ htau
    linarith [div_lt_div_of_pos_right (Real.strictMonoOn_tan hx hy hxy) hc]
  have hminus : -(2 * alpha) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_pos]
  have hplus : 2 * alpha ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_pos]
  have hleft : F (-(2 * alpha)) = 0 := by
    simp [F, Real.tan_neg, hc.ne']
  have hright : F (2 * alpha) = 2 * tau := by
    dsimp [F]
    rw [div_self hc.ne']
    ring
  constructor
  · change 0 ≤ F beta ∧ F beta ≤ 2 * tau ↔ _
    rw [← hleft, ← hright, hmono.le_iff_le hminus hbeta, hmono.le_iff_le hbeta hplus]
    rfl
  · change 0 < F beta ∧ F beta < 2 * tau ↔ _
    rw [← hleft, ← hright, hmono.lt_iff_lt hminus hbeta, hmono.lt_iff_lt hbeta hplus]
    rfl

private theorem toy_polygon_angle_scale (m : ℕ) (hm : 2 ≤ m) :
    0 < Real.pi / (2 * m + 2) ∧ 2 * (Real.pi / (2 * m + 2)) < Real.pi / 2 := by
  have hN : (0 : ℝ) < 2 * m + 2 := by positivity
  have hmreal : (2 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨div_pos Real.pi_pos hN, ?_⟩
  rw [← mul_div_assoc, div_lt_iff₀ hN]
  nlinarith [Real.pi_pos]

/-- Every original distinct pair crosses in the closed two-layer window
exactly for the four displayed original sum residues. The initial and final
times are tested against the literal affine crossing time. -/
theorem toy_polygon_crossingTime_mem_Icc_iff (m : ℕ) (hm : 2 ≤ m)
    (tau : ℝ) (htau : 0 < tau) (first second : Fin (2 * m + 2))
    (hne : first ≠ second) :
    let angle := fun label : Fin (2 * m + 2) =>
      (2 * (label.val : ℝ) - 1 / 2) * (Real.pi / (2 * m + 2))
    let c := Real.tan (2 * (Real.pi / (2 * m + 2)))
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    toyAffineCrossingTime X V first second ∈ Set.Icc 0 (2 * tau) ↔
      (first.val + second.val) % (2 * m + 2) = 2 * m + 1 ∨
      (first.val + second.val) % (2 * m + 2) = 0 ∨
      (first.val + second.val) % (2 * m + 2) = 1 ∨
      (first.val + second.val) % (2 * m + 2) = 2 := by
  dsimp only
  rw [toy_polygon_crossingTime_eq_principal m hm tau htau first second hne]
  let residue : Fin (2 * m + 2) :=
    ⟨(first.val + second.val) % (2 * m + 2), Nat.mod_lt _ (by omega)⟩
  have hscale := toy_polygon_angle_scale m hm
  rw [(toy_tangent_time_window _ tau (toyPolygonPrincipalAngle m residue)
    hscale.1 hscale.2 htau (toyPolygonPrincipalAngle_mem_Ioo m hm residue)).1]
  have hsmall := toy_principal_small_window m hm residue
  exact ⟨hsmall.1, fun h => Set.Ioo_subset_Icc_self (hsmall.2 h)⟩

/-- The same four original residues give strict interior times, so the
classification introduces no events at either physical window endpoint. -/
theorem toy_polygon_crossingTime_mem_Ioo_iff (m : ℕ) (hm : 2 ≤ m)
    (tau : ℝ) (htau : 0 < tau) (first second : Fin (2 * m + 2))
    (hne : first ≠ second) :
    let angle := fun label : Fin (2 * m + 2) =>
      (2 * (label.val : ℝ) - 1 / 2) * (Real.pi / (2 * m + 2))
    let c := Real.tan (2 * (Real.pi / (2 * m + 2)))
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    toyAffineCrossingTime X V first second ∈ Set.Ioo 0 (2 * tau) ↔
      (first.val + second.val) % (2 * m + 2) = 2 * m + 1 ∨
      (first.val + second.val) % (2 * m + 2) = 0 ∨
      (first.val + second.val) % (2 * m + 2) = 1 ∨
      (first.val + second.val) % (2 * m + 2) = 2 := by
  dsimp only
  rw [toy_polygon_crossingTime_eq_principal m hm tau htau first second hne]
  let residue : Fin (2 * m + 2) :=
    ⟨(first.val + second.val) % (2 * m + 2), Nat.mod_lt _ (by omega)⟩
  have hscale := toy_polygon_angle_scale m hm
  rw [(toy_tangent_time_window _ tau (toyPolygonPrincipalAngle m residue)
    hscale.1 hscale.2 htau (toyPolygonPrincipalAngle_mem_Ioo m hm residue)).2]
  have hsmall := toy_principal_small_window m hm residue
  exact ⟨fun h => hsmall.1 (Set.Ioo_subset_Icc_self h), hsmall.2⟩

end

end Boltzmann.Molecule

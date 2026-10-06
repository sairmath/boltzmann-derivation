module

public import Boltzmann.HardSphere.SphereMeasure
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# A perpendicular relative-velocity volume bound

Locked source: arXiv:2408.07818v3,
Proposition 9.2 proof, the perpendicular case of (9.21), printed page 78.

For each fixed actual unit normal, a reflection provides orthogonal
coordinates. We rotate the integrated velocity itself, not the relative
velocity: the distinguished coordinate lies in [-R,R], and the remaining
coordinates lie in intervals of radius delta centered at the rotated fixed
velocity. The coordinate-box volume is exactly (2R)*(2delta)^(d-1).
Both the reflection and the Euclidean-to-Pi identification preserve the
ordinary Lebesgue measure, with no Jacobian or normalization coefficient.

The fixed velocity is arbitrary. No measurable choice of a rotation in
the unit normal, fixed-velocity norm bound, positive radius, source law or
singular-AE transfer is assumed. The formula holds in every positive
dimension, including d=1 where it gives no perpendicular gain; the paper
consumer needs d>=2. Zero R and zero delta are retained literally.
This is only a finite-dimensional volume lemma, not the full source bound,
the position/tube cases, unrestricted Delta or Proposition 9.2 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.PerpendicularVelocityVolume

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

/-- The bounded-velocity part of a translated perpendicular cylinder lies
in an orthogonal box with one length 2R and d-1 lengths 2delta. The bound
is uniform in the fixed incoming velocity and the actual unit normal. -/
theorem volume_perpendicular_velocity_le
    {d : ℕ} (hd : 0 < d) (omega : CollisionNormal d) (v₁ : Velocity d)
    (R delta : ℝ) (_hR : 0 ≤ R) (_hdelta : 0 ≤ delta) :
    volume {v₂ : Velocity d | ‖v₂‖ ≤ R ∧
      ‖(v₁ - v₂) - (⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ) •
        (omega : Velocity d)‖ ≤ delta} ≤
      ENNReal.ofReal (2 * R) * ENNReal.ofReal (2 * delta) ^ (d - 1) := by
  classical
  let i : Fin d := ⟨0, hd⟩
  let e : Velocity d := EuclideanSpace.single i (1 : ℝ)
  have he : ‖e‖ = ‖(omega : Velocity d)‖ := by
    simp only [e, PiLp.norm_single, Real.norm_eq_abs, abs_one, CollisionNormal.norm_coe]
  let A : Velocity d ≃ₗᵢ[ℝ] Velocity d :=
    Submodule.reflection (Submodule.span ℝ {e - (omega : Velocity d)})ᗮ
  have hAe : A e = (omega : Velocity d) := Submodule.reflection_sub he
  have hAomega : A.symm (omega : Velocity d) = e := by
    calc
      _ = A.symm (A e) := congrArg A.symm hAe.symm
      _ = e := A.symm_apply_apply e
  have transverse_coordinate (v₂ : Velocity d) (j : Fin d) (hj : j ≠ i) :
      (A.symm ((v₁ - v₂) - (⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ) •
        (omega : Velocity d))) j = (A.symm v₁) j - (A.symm v₂) j := by
    rw [LinearIsometryEquiv.map_sub, LinearIsometryEquiv.map_smul,
      LinearIsometryEquiv.map_sub, hAomega]
    simp only [PiLp.sub_apply, PiLp.smul_apply, e,
      PiLp.single_eq_of_ne 2 hj, smul_zero, sub_zero]
  let T : Velocity d → (Fin d → ℝ) := fun v₂ => WithLp.ofLp (A.symm v₂)
  let lower : Fin d → ℝ := fun j => if j = i then -R else (A.symm v₁) j - delta
  let upper : Fin d → ℝ := fun j => if j = i then R else (A.symm v₁) j + delta
  have preserving : MeasurePreserving T
      (volume : Measure (Velocity d)) (volume : Measure (Fin d → ℝ)) :=
    (PiLp.volume_preserving_ofLp (Fin d)).comp A.symm.measurePreserving
  have contained :
      {v₂ : Velocity d | ‖v₂‖ ≤ R ∧
        ‖(v₁ - v₂) - (⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ) •
          (omega : Velocity d)‖ ≤ delta} ⊆ T ⁻¹' Set.Icc lower upper := by
    intro v₂ hv₂
    have longitudinal : |(A.symm v₂) i| ≤ R := by
      simpa only [Real.norm_eq_abs] using
        (PiLp.norm_apply_le (A.symm v₂) i).trans
          ((A.symm.norm_map v₂).le.trans hv₂.1)
    have coordinates (j : Fin d) : lower j ≤ T v₂ j ∧ T v₂ j ≤ upper j := by
      by_cases hj : j = i
      · subst j
        simpa only [lower, upper, ite_eq_left rfl, T] using abs_le.mp longitudinal
      · have transverse : |(A.symm v₁) j - (A.symm v₂) j| ≤ delta := by
          simpa only [transverse_coordinate v₂ j hj, Real.norm_eq_abs] using
            (PiLp.norm_apply_le
              (A.symm ((v₁ - v₂) - (⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ) •
                (omega : Velocity d))) j).trans
              ((A.symm.norm_map _).le.trans hv₂.2)
        simp only [lower, upper, ite_eq_right hj, T]
        change (A.symm v₁) j - delta ≤ (A.symm v₂) j ∧
          (A.symm v₂) j ≤ (A.symm v₁) j + delta
        obtain ⟨left, right⟩ := abs_le.mp transverse
        constructor <;> linarith
    exact ⟨fun j => (coordinates j).1, fun j => (coordinates j).2⟩
  have principal_length : upper i - lower i = 2 * R := by
    simp only [upper, lower, ite_eq_left rfl]
    ring
  have transverse_product :
      (∏ j ∈ Finset.univ.erase i, ENNReal.ofReal (upper j - lower j)) =
        ENNReal.ofReal (2 * delta) ^ (d - 1) := by
    calc
      _ = ∏ _j ∈ Finset.univ.erase i, ENNReal.ofReal (2 * delta) := by
        apply Finset.prod_congr rfl
        intro j hj
        have different : j ≠ i := (Finset.mem_erase.mp hj).1
        congr 1
        simp only [upper, lower, ite_eq_right different]
        ring
      _ = _ := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i)]
        simp only [Finset.card_univ, Fintype.card_fin]
  calc
    _ ≤ volume (T ⁻¹' Set.Icc lower upper) := measure_mono contained
    _ = volume (Set.Icc lower upper) :=
      preserving.measure_preimage measurableSet_Icc.nullMeasurableSet
    _ = ∏ j : Fin d, ENNReal.ofReal (upper j - lower j) := Real.volume_Icc_pi
    _ = ENNReal.ofReal (2 * R) * ENNReal.ofReal (2 * delta) ^ (d - 1) := by
      rw [← Finset.mul_prod_erase Finset.univ
        (fun j => ENNReal.ofReal (upper j - lower j)) (Finset.mem_univ i),
        principal_length, transverse_product]

end

end Boltzmann.HardSphere.PerpendicularVelocityVolume

module

public import Boltzmann.HardSphere.SphereMeasure
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Uniform volume of a translated normal-velocity slab

Locked arXiv:2408.07818v3, complete Proposition9.2
proof printed77--78, the position-tube reduction following (9.21).

An external spatial center produces a SHIFTED normal-component constraint,
not necessarily a small normal relative velocity. Rotate the integrated
velocity with a genuine volume-preserving reflection. Its normal coordinate
lies in an interval centered at inner(v1,omega)-alpha of length2delta;
every other coordinate lies in [-R,R]. The center is arbitrary and the
volume is at most (2delta)*(2R)^(d-1), including zero radii and d=1.

This is an actual ambient volume lemma, not an assumed source law or an
AE restriction to a singular fiber. It does NOT bound the collision flux
by delta: a shifted slab does not imply that bound. Original speed support,
signed-time decomposition and an actual-source integral proof remain needed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.TranslatedNormalSlabVolume

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

/-- A translated normal slab intersected with the integrated-velocity ball
has a center-independent volume bound, without any bound on fixed v1. -/
theorem volume_shifted_normal_velocity_le
    {d : ℕ} (hd : 0 < d) (omega : CollisionNormal d) (v₁ : Velocity d)
    (alpha R delta : ℝ) (_hR : 0 ≤ R) (_hdelta : 0 ≤ delta) :
    volume {v₂ : Velocity d | ‖v₂‖ ≤ R ∧
      |⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ - alpha| ≤ delta} ≤
      ENNReal.ofReal (2 * delta) * ENNReal.ofReal (2 * R) ^ (d - 1) := by
  classical
  let i : Fin d := ⟨0, hd⟩
  let e : Velocity d := EuclideanSpace.single i (1 : ℝ)
  have he : ‖e‖ = ‖(omega : Velocity d)‖ := by
    simp only [e, PiLp.norm_single, Real.norm_eq_abs, abs_one, CollisionNormal.norm_coe]
  let A : Velocity d ≃ₗᵢ[ℝ] Velocity d :=
    Submodule.reflection (Submodule.span ℝ {e - (omega : Velocity d)})ᗮ
  have hAe : A e = (omega : Velocity d) := Submodule.reflection_sub he
  have coordinate (v : Velocity d) :
      (A.symm v) i = ⟪v, (omega : Velocity d)⟫_ℝ := by
    calc
      _ = ⟪A.symm v, e⟫_ℝ := by
        simp only [e, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
      _ = ⟪A (A.symm v), A e⟫_ℝ := (A.inner_map_map (A.symm v) e).symm
      _ = _ := by rw [A.apply_symm_apply, hAe]
  let T : Velocity d → (Fin d → ℝ) := fun v₂ => WithLp.ofLp (A.symm v₂)
  let center := ⟪v₁, (omega : Velocity d)⟫_ℝ - alpha
  let lower : Fin d → ℝ := fun j => if j = i then center - delta else -R
  let upper : Fin d → ℝ := fun j => if j = i then center + delta else R
  have preserving : MeasurePreserving T
      (volume : Measure (Velocity d)) (volume : Measure (Fin d → ℝ)) :=
    (PiLp.volume_preserving_ofLp (Fin d)).comp A.symm.measurePreserving
  have contained :
      {v₂ : Velocity d | ‖v₂‖ ≤ R ∧
        |⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ - alpha| ≤ delta} ⊆
        T ⁻¹' Set.Icc lower upper := by
    intro v₂ hv₂
    have slab : |⟪v₁, (omega : Velocity d)⟫_ℝ - (A.symm v₂) i - alpha| ≤ delta := by
      rw [coordinate]
      simpa only [inner_sub_left] using hv₂.2
    have coordinates (j : Fin d) : lower j ≤ T v₂ j ∧ T v₂ j ≤ upper j := by
      by_cases hj : j = i
      · subst j
        simp only [lower, upper, ite_eq_left rfl, T]
        change center - delta ≤ (A.symm v₂) i ∧ (A.symm v₂) i ≤ center + delta
        dsimp only [center]
        obtain ⟨left, right⟩ := abs_le.mp slab
        constructor <;> linarith
      · have bounded : |(A.symm v₂) j| ≤ R := by
          simpa only [Real.norm_eq_abs] using
            (PiLp.norm_apply_le (A.symm v₂) j).trans
              ((A.symm.norm_map v₂).le.trans hv₂.1)
        simpa only [lower, upper, ite_eq_right hj, T] using abs_le.mp bounded
    exact ⟨fun j => (coordinates j).1, fun j => (coordinates j).2⟩
  have principal_length : upper i - lower i = 2 * delta := by
    simp only [upper, lower, ite_eq_left rfl]
    ring
  have transverse_product :
      (∏ j ∈ Finset.univ.erase i, ENNReal.ofReal (upper j - lower j)) =
        ENNReal.ofReal (2 * R) ^ (d - 1) := by
    calc
      _ = ∏ _j ∈ Finset.univ.erase i, ENNReal.ofReal (2 * R) := by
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
    _ = ENNReal.ofReal (2 * delta) * ENNReal.ofReal (2 * R) ^ (d - 1) := by
      rw [← Finset.mul_prod_erase Finset.univ
        (fun j => ENNReal.ofReal (upper j - lower j)) (Finset.mem_univ i),
        principal_length, transverse_product]

end

end Boltzmann.HardSphere.TranslatedNormalSlabVolume

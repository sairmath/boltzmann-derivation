module

public import Boltzmann.HardSphere.SphereMeasure
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Scalar unit-normal coordinate null-set pullback at fixed incoming velocity

Source: locked arXiv:2408.07818v3, complete Appendix A, printed pages
188--189, the collision-velocity null-set boundary. A fixed actual unit
normal determines a genuine orthogonal coordinate. Its existence proves
that the velocity dimension is positive before a coordinate is chosen.

Reflection sends a coordinate unit vector to that normal. The actual
volume-preserving orthogonal map, PiLp volume identification, and
quasi-measure-preserving coordinate evaluation pull back every real
Lebesgue-AE predicate. Translation then yields the relative coordinate
at every fixed incoming velocity. No velocity-pair AE statement is
restricted to a fixed fiber, and no measurability of the predicate is
needed beyond its AE hypothesis. There is no density or regularity premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- Every real Lebesgue-AE predicate pulls back through the scalar coordinate
of a fixed actual unit normal. The unit normal itself rules out dimension zero. -/
theorem ae_inner_unitNormal_of_ae
    (ω : Boltzmann.HardSphere.CollisionNormal d) {P : ℝ → Prop}
    (hP : ∀ᵐ a : ℝ ∂volume, P a) :
    ∀ᵐ u : Boltzmann.Velocity d ∂volume,
      P (inner ℝ u (ω : Boltzmann.Velocity d)) := by
  classical
  have hd : d ≠ 0 := by
    intro hzero
    subst d
    have hz : (ω : Boltzmann.Velocity 0) = 0 := Subsingleton.elim _ _
    have hnorm := Boltzmann.HardSphere.CollisionNormal.norm_coe ω
    norm_num [hz] at hnorm
  let i : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
  let e : Boltzmann.Velocity d := EuclideanSpace.single i (1 : ℝ)
  have he : ‖e‖ = ‖(ω : Boltzmann.Velocity d)‖ := by
    simp only [e, PiLp.norm_single, Real.norm_eq_abs, abs_one,
      Boltzmann.HardSphere.CollisionNormal.norm_coe]
  let R : Boltzmann.Velocity d ≃ₗᵢ[ℝ] Boltzmann.Velocity d :=
    Submodule.reflection (Submodule.span ℝ {e - (ω : Boltzmann.Velocity d)})ᗮ
  have hRe : R e = (ω : Boltzmann.Velocity d) := Submodule.reflection_sub he
  have hcoordinate (u : Boltzmann.Velocity d) :
      (R.symm u) i = inner ℝ u (ω : Boltzmann.Velocity d) := by
    calc
      (R.symm u) i = inner ℝ (R.symm u) e := by
        simp only [e, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
      _ = inner ℝ (R (R.symm u)) (R e) := (R.inner_map_map (R.symm u) e).symm
      _ = _ := by rw [R.apply_symm_apply, hRe]
  have hpi : ∀ᵐ u : Fin d → ℝ ∂volume, P (u i) :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin d ↦ (volume : Measure ℝ)) i).ae hP
  have heuc := (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae hpi
  have hrotated := R.symm.measurePreserving.quasiMeasurePreserving.ae heuc
  filter_upwards [hrotated] with u hu
  simpa only [hcoordinate] using hu

/-- At every fixed incoming velocity, the actual relative scalar coordinate
pulls back real null sets by translation and the unit-normal coordinate map. -/
theorem ae_inner_sub_unitNormal_of_ae
    (v : Boltzmann.Velocity d) (ω : Boltzmann.HardSphere.CollisionNormal d)
    {P : ℝ → Prop} (hP : ∀ᵐ a : ℝ ∂volume, P a) :
    ∀ᵐ v₁ : Boltzmann.Velocity d ∂volume,
      P (inner ℝ (v₁ - v) (ω : Boltzmann.Velocity d)) := by
  have translated := (measurePreserving_add_right
    (volume : Measure (Boltzmann.Velocity d)) (-v)).quasiMeasurePreserving.ae
      (ae_inner_unitNormal_of_ae ω hP)
  simpa only [sub_eq_add_neg] using translated

end

end Boltzmann.Kinetic

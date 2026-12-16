module

public import Boltzmann.HardSphere.SphereMeasure
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# A measurable family of normal reflections



Locked source: arXiv:2408.07818v3, Proposition 9.3(2), printed page 80,
the normal/perpendicular coordinates between (9.31) and (9.32).

An explicit reflection sends a fixed reference unit normal to each actual
normal. Its rational formula is defined at every normal, including the
reference normal, where it is the identity. Joint measurability follows
from this total formula; continuity at the reference normal is not claimed.
The restricted map preserves the intrinsic native volumes of the two
perpendicular subspaces. These are not ambient measures restricted to
hyperplanes. No collision-source identity or conditional measure law is
asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.MeasurableNormalReflection

open MeasureTheory

noncomputable section

variable {d : ℕ}

/-- A literal coordinate reference normal, with no choice of a basis or
normal depending on a measure parameter. -/
def referenceNormal (hd : 0 < d) : CollisionNormal d :=
  ⟨EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), by
    rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single]
    norm_num⟩

/-- Reflection in the hyperplane perpendicular to the difference of the
reference and target normals. The zero-difference case is included. -/
def normalReflection (omega0 omega : CollisionNormal d) :
    Velocity d ≃ₗᵢ[ℝ] Velocity d :=
  Submodule.reflection
    (Submodule.span ℝ {(omega0 : Velocity d) - (omega : Velocity d)})ᗮ

/-- The explicit all-point formula uses ordinary total real division. -/
theorem normalReflection_apply (omega0 omega : CollisionNormal d)
    (u : Velocity d) :
    normalReflection omega0 omega u =
      u - ((2 : ℝ) * (inner ℝ ((omega0 : Velocity d) - (omega : Velocity d)) u /
        ‖(omega0 : Velocity d) - (omega : Velocity d)‖ ^ 2)) •
          ((omega0 : Velocity d) - (omega : Velocity d)) := by
  unfold normalReflection
  rw [Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply, neg_sub]
  simp only [RCLike.ofReal_real_eq_id, id_eq, two_smul, two_mul, add_smul]

/-- At the reference normal the total reflection is the identity. -/
theorem normalReflection_self (omega0 : CollisionNormal d) (u : Velocity d) :
    normalReflection omega0 omega0 u = u := by
  simp [normalReflection_apply]

/-- Equal unit norms give the exact image of the reference normal. -/
theorem normalReflection_reference (omega0 omega : CollisionNormal d) :
    normalReflection omega0 omega (omega0 : Velocity d) =
      (omega : Velocity d) := by
  apply Submodule.reflection_sub
  simp only [CollisionNormal.norm_coe]

/-- The same reflection is its own inverse, also at the reference normal. -/
theorem normalReflection_involutive (omega0 omega : CollisionNormal d)
    (u : Velocity d) :
    normalReflection omega0 omega (normalReflection omega0 omega u) = u := by
  exact Submodule.reflection_reflection _ u

/-- The family is jointly Borel in the target normal and the ambient vector;
no nonzero-denominator or exceptional-normal premise is required. -/
theorem measurable_normalReflection (omega0 : CollisionNormal d) :
    Measurable (fun p : CollisionNormal d × Velocity d =>
      normalReflection omega0 p.1 p.2) := by
  have difference : Measurable (fun p : CollisionNormal d × Velocity d =>
      (omega0 : Velocity d) - (p.1 : Velocity d)) := by
    fun_prop
  have numerator : Measurable (fun p : CollisionNormal d × Velocity d =>
      inner ℝ ((omega0 : Velocity d) - (p.1 : Velocity d)) p.2) :=
    difference.inner measurable_snd
  have denominator : Measurable (fun p : CollisionNormal d × Velocity d =>
      ‖(omega0 : Velocity d) - (p.1 : Velocity d)‖ ^ 2) :=
    difference.norm.pow_const 2
  have ratio := numerator.div denominator
  have formula : Measurable (fun p : CollisionNormal d × Velocity d =>
      p.2 - ((2 : ℝ) * (inner ℝ ((omega0 : Velocity d) - (p.1 : Velocity d)) p.2 /
        ‖(omega0 : Velocity d) - (p.1 : Velocity d)‖ ^ 2)) •
          ((omega0 : Velocity d) - (p.1 : Velocity d))) :=
    measurable_snd.sub ((measurable_const.mul ratio).smul difference)
  simpa only [normalReflection_apply] using formula

/-- Orthogonality is transported exactly, not merely almost everywhere. -/
theorem normalReflection_mem_perpendicular_iff
    (omega0 omega : CollisionNormal d) (u : Velocity d) :
    normalReflection omega0 omega u ∈
        (Submodule.span ℝ {(omega : Velocity d)})ᗮ ↔
      u ∈ (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
    Submodule.mem_orthogonal_singleton_iff_inner_right]
  have same := (normalReflection omega0 omega).inner_map_map
    (omega0 : Velocity d) u
  rw [normalReflection_reference] at same
  rw [same]

/-- The reflection restricts to a genuine linear isometry of the intrinsic
perpendicular spaces. Both directions use the same ambient reflection. -/
def perpendicularReflection (omega0 omega : CollisionNormal d) :
    (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ ≃ₗᵢ[ℝ]
      (Submodule.span ℝ {(omega : Velocity d)})ᗮ where
  toFun u := ⟨normalReflection omega0 omega u,
    (normalReflection_mem_perpendicular_iff omega0 omega u).mpr u.property⟩
  invFun u := ⟨normalReflection omega0 omega u, by
    apply (normalReflection_mem_perpendicular_iff omega0 omega
      (normalReflection omega0 omega u)).mp
    simpa only [normalReflection_involutive] using u.property⟩
  left_inv u := by
    apply Subtype.ext
    exact normalReflection_involutive omega0 omega u
  right_inv u := by
    apply Subtype.ext
    exact normalReflection_involutive omega0 omega u
  map_add' u v := by
    apply Subtype.ext
    exact (normalReflection omega0 omega).map_add u v
  map_smul' c u := by
    apply Subtype.ext
    exact (normalReflection omega0 omega).map_smul c u
  norm_map' u := (normalReflection omega0 omega).norm_map u

/-- Native finite-dimensional subspace volume is preserved with coefficient
one. This does not restrict ambient volume to either hyperplane. -/
theorem measurePreserving_perpendicularReflection
    (omega0 omega : CollisionNormal d) :
    MeasurePreserving (perpendicularReflection omega0 omega)
      (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ)
      (volume : Measure (Submodule.span ℝ {(omega : Velocity d)})ᗮ) :=
  (perpendicularReflection omega0 omega).measurePreserving

/-- A fixed intrinsic reference fiber supplies a jointly measurable ambient
realization of all perpendicular fibers. -/
theorem measurable_perpendicularReflection (omega0 : CollisionNormal d) :
    Measurable (fun p : CollisionNormal d ×
        (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ =>
      (perpendicularReflection omega0 p.1 p.2 : Velocity d)) := by
  have input : Measurable (fun p : CollisionNormal d ×
      (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ =>
        (p.1, (p.2 : Velocity d))) := by
    fun_prop
  have composed := (measurable_normalReflection omega0).comp input
  exact composed

end

end Boltzmann.HardSphere.MeasurableNormalReflection

module

public import Boltzmann.Estimates.ParameterizedDerivativeMeasurable
public import Boltzmann.Kinetic.MildSolution

/-!
# The actual interval spatial derivative, extended by zero

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the spatial derivative in (1.17) and the differentiated collision
argument following (A.10). This is a measurable-field prerequisite, not a
proof of differentiability for a currently constructed density or iterate.

The field is the literal spatial Fréchet derivative on the exact closed
admitted time interval and is zero outside it. Joint measurability first
uses the genuine derivative-measurability theorem with parameter carrier
(Icc 0 T) times velocity. The two measurable parts of ambient time/phase
then give the zero extension. No derivative at an outside time is used.

The input supplies genuine spatial differentiability only at admitted
times. No derivative continuity, velocity regularity, time derivative,
measurable derivative choice, or current-solution differentiability is
asserted. The exact admitted equation also transfers any genuinely proved
bound on the actual derivative to this same field, without a new estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic MeasureTheory Set

noncomputable section

variable {d : ℕ}

/-- The actual spatial derivative on admitted times, and exactly zero
outside. This definition alone asserts no differentiability. -/
def intervalSpatialFDeriv (T : ℝ) (f : TimeDependentDensity d)
    (s : ℝ) (z : PhasePoint d) : Position d →L[ℝ] ℝ :=
  if s ∈ Icc 0 T then fderiv ℝ (fun x : Position d => (f s (x, z.2)).toReal) z.1 else 0

/-- On the closed interval the field is the literal spatial derivative.
This equality needs no derivative hypothesis and does not manufacture one. -/
@[simp] theorem intervalSpatialFDeriv_eq_fderiv
    (T : ℝ) (f : TimeDependentDensity d) {s : ℝ} (hs : s ∈ Icc 0 T)
    (z : PhasePoint d) :
    intervalSpatialFDeriv T f s z =
      fderiv ℝ (fun x : Position d => (f s (x, z.2)).toReal) z.1 := by
  simp only [intervalSpatialFDeriv, ite_eq_left hs]

/-- Outside the admitted interval the extension is zero, regardless of
whether the original density has a spatial derivative there. -/
@[simp] theorem intervalSpatialFDeriv_eq_zero
    (T : ℝ) (f : TimeDependentDensity d) {s : ℝ} (hs : s ∉ Icc 0 T)
    (z : PhasePoint d) : intervalSpatialFDeriv T f s z = 0 := by
  simp only [intervalSpatialFDeriv, ite_eq_right hs]

/-- Genuine admitted spatial differentiability and joint density
measurability make the canonical zero-extended field globally jointly
measurable. No differentiability outside the interval is required. -/
theorem measurable_intervalSpatialFDeriv
    {T : ℝ} {f : TimeDependentDensity d}
    (hf : Measurable (fun p : ℝ × PhasePoint d => f p.1 p.2))
    (hdiff : ∀ s ∈ Icc 0 T, ∀ z : PhasePoint d,
      DifferentiableAt ℝ (fun x : Position d => (f s (x, z.2)).toReal) z.1) :
    Measurable (fun p : ℝ × PhasePoint d => intervalSpatialFDeriv T f p.1 p.2) := by
  let F : Position d × ((Icc (0 : ℝ) T) × Velocity d) → ℝ :=
    fun p => (f p.2.1.1 (p.1, p.2.2)).toReal
  have hF : Measurable F := by
    have hmap : Measurable (fun p : Position d × ((Icc (0 : ℝ) T) × Velocity d) =>
        (p.2.1.1, (p.1, p.2.2))) :=
      (measurable_subtype_coe.comp measurable_snd.fst).prodMk
        (measurable_fst.prodMk measurable_snd.snd)
    exact hf.ennreal_toReal.comp hmap
  have hder := measurable_fderiv_spatial_of_differentiableAt hF
    (fun p => hdiff p.2.1.1 p.2.1.2 (p.1, p.2.2))
  let S : Set (ℝ × PhasePoint d) := {p | p.1 ∈ Icc 0 T}
  have hS : MeasurableSet S := measurableSet_Icc.preimage measurable_fst
  apply measurable_of_restrict_of_restrict_compl hS
  · have htime : Measurable (fun p : S => (⟨p.1.1, p.2⟩ : Icc (0 : ℝ) T)) :=
      measurable_subtype_coe.fst.subtype_mk
    have hmap : Measurable (fun p : S =>
        (p.1.2.1, ((⟨p.1.1, p.2⟩ : Icc (0 : ℝ) T), p.1.2.2))) :=
      measurable_subtype_coe.snd.fst.prodMk (htime.prodMk measurable_subtype_coe.snd.snd)
    have hcomp := hder.comp hmap
    have heq : S.domRestrict (fun p : ℝ × PhasePoint d =>
        intervalSpatialFDeriv T f p.1 p.2) = fun p : S =>
          fderiv ℝ (fun x : Position d => (f p.1.1 (x, p.1.2.2)).toReal) p.1.2.1 := by
      funext p
      exact intervalSpatialFDeriv_eq_fderiv T f p.2 p.1.2
    rw [heq]
    exact hcomp
  · have heq : Sᶜ.domRestrict (fun p : ℝ × PhasePoint d =>
        intervalSpatialFDeriv T f p.1 p.2) = fun _ => 0 := by
      funext p
      exact intervalSpatialFDeriv_eq_zero T f p.2 p.1.2
    rw [heq]
    exact measurable_const

/-- The SAME canonical field is a genuine spatial derivative at every
admitted point where genuine differentiability has been supplied. -/
theorem hasFDerivAt_intervalSpatialFDeriv
    {T : ℝ} {f : TimeDependentDensity d} {s : ℝ} (hs : s ∈ Icc 0 T)
    (z : PhasePoint d)
    (hdiff : DifferentiableAt ℝ (fun x : Position d => (f s (x, z.2)).toReal) z.1) :
    HasFDerivAt (fun x : Position d => (f s (x, z.2)).toReal)
      (intervalSpatialFDeriv T f s z) z.1 := by
  rw [intervalSpatialFDeriv_eq_fderiv T f hs z]
  exact hdiff.hasFDerivAt

end

end Boltzmann.Estimates

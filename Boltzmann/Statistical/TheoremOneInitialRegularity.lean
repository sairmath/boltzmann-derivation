module

public import Boltzmann.Kinetic.BolNorm
public import Boltzmann.Statistical.GrandCanonical
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Theorem 1 initial spatial regularity

Source: locked paper 2408.07818v3, pages 5--7, equation (1.17), and
Appendix A, pages 188--189. The bound is the JOINT sum of the density and
spatial-gradient `Bol_{2 beta}` norms, not two independent bounds by `B0`.

The initial datum is a normalized probability density. Its real representative
is required to be finite at every point before `toReal` is used analytically.
Spatial differentiability is required explicitly, so the totalized `fderiv`
and `gradient` cannot silently supply zero at a nondifferentiability point.
No differentiability in velocity or continuity of the derivative is imposed.

The author clarification confirms classical differentiability in position.
The actual `DifferentiableAt` field below implements that convention and the
existing joint density/gradient bound. No additional velocity regularity or
continuity of the derivative is required.
-/

@[expose] public section

namespace Boltzmann.Statistical

open MeasureTheory Boltzmann.Kinetic
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The real representative of a probability density. Analytical use below
requires the explicit pointwise-finiteness field of the regularity predicate. -/
def theoremOneInitialRealDensity
    (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (z : Boltzmann.PhasePoint d) : ℝ :=
  (f₀ z).toReal

/-- The actual spatial Fréchet derivative, with the velocity held fixed. -/
def theoremOneInitialSpatialDerivative
    (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (z : Boltzmann.PhasePoint d) : Boltzmann.Position d →L[ℝ] ℝ :=
  fderiv ℝ (fun x => theoremOneInitialRealDensity f₀ (x, z.2)) z.1

/-- The actual Euclidean spatial gradient. `Position d` carries the Euclidean
norm; the Riesz identification is an isometry, not a coordinatewise sup norm. -/
def theoremOneInitialSpatialGradient
    (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (z : Boltzmann.PhasePoint d) : Boltzmann.Position d :=
  gradient (fun x => theoremOneInitialRealDensity f₀ (x, z.2)) z.1

/-- Exact Riesz bridge from the derivative representation to the Euclidean
gradient representation. -/
theorem theoremOneInitialSpatialGradient_inner
    (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (z : Boltzmann.PhasePoint d) (u : Boltzmann.Position d) :
    inner ℝ (theoremOneInitialSpatialGradient f₀ z) u =
      theoremOneInitialSpatialDerivative f₀ z u := by
  exact InnerProductSpace.toDual_symm_apply

/-- The Euclidean gradient norm is exactly the operator norm of the real
spatial derivative. -/
theorem theoremOneInitialSpatialGradient_norm
    (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (z : Boltzmann.PhasePoint d) :
    ‖theoremOneInitialSpatialGradient f₀ z‖ =
      ‖theoremOneInitialSpatialDerivative f₀ z‖ := by
  exact (InnerProductSpace.toDual ℝ (Boltzmann.Position d)).symm.norm_map _

/-- Equation (1.17), with normalized, finite initial data and an actual
pointwise spatial derivative. The single extended-value inequality asserts
both finiteness and the joint bound. -/
structure TheoremOneClassicalInitialRegularity (beta B₀ : ℝ)
    (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d) : Prop where
  finite : ∀ z, f₀ z ≠ ⊤
  spatial_differentiable : ∀ z : Boltzmann.PhasePoint d,
    DifferentiableAt ℝ (fun x => theoremOneInitialRealDensity f₀ (x, z.2)) z.1
  joint_bound : bolNorm (2 * beta) f₀ +
    bolNorm (2 * beta) (fun z =>
      ENNReal.ofReal ‖theoremOneInitialSpatialDerivative f₀ z‖) ≤ ENNReal.ofReal B₀

/-- Probability normalization survives the exact finite real representation. -/
theorem TheoremOneClassicalInitialRegularity.integral_realDensity_eq_one
    {beta B₀ : ℝ} {f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d}
    (h : TheoremOneClassicalInitialRegularity beta B₀ f₀) :
    ∫ z, theoremOneInitialRealDensity f₀ z ∂volume = 1 := by
  change (∫ z, (f₀ z).toReal ∂volume) = 1
  rw [integral_toReal f₀.measurable_toFun.aemeasurable
    (Filter.Eventually.of_forall fun z => lt_top_iff_ne_top.mpr (h.finite z)),
    f₀.lintegral_eq_one, ENNReal.toReal_one]

/-- The finite real density is pointwise exactly the original probability
density after the nonnegative-real embedding, not merely almost everywhere. -/
theorem TheoremOneClassicalInitialRegularity.ofReal_realDensity
    {beta B₀ : ℝ} {f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d}
    (h : TheoremOneClassicalInitialRegularity beta B₀ f₀) (z : Boltzmann.PhasePoint d) :
    ENNReal.ofReal (theoremOneInitialRealDensity f₀ z) = f₀ z :=
  ENNReal.ofReal_toReal (h.finite z)

/-- The signed-real norm in (1.15) equals the nonnegative density norm used
in the regularity predicate. -/
theorem TheoremOneClassicalInitialRegularity.bolNormReal_realDensity
    {beta B₀ : ℝ} {f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d}
    (h : TheoremOneClassicalInitialRegularity beta B₀ f₀) (beta' : ℝ) :
    bolNormReal beta' (theoremOneInitialRealDensity f₀) = bolNorm beta' f₀ := by
  rw [bolNormReal_of_nonneg (f := theoremOneInitialRealDensity f₀)
    (fun _ => ENNReal.toReal_nonneg)]
  congr 1
  funext z
  exact h.ofReal_realDensity z

/-- The derivative used in the joint bound is a genuine derivative at every
phase point, ruling out the totalized-zero nondifferentiability convention. -/
theorem TheoremOneClassicalInitialRegularity.hasFDerivAt
    {beta B₀ : ℝ} {f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d}
    (h : TheoremOneClassicalInitialRegularity beta B₀ f₀) (z : Boltzmann.PhasePoint d) :
    HasFDerivAt (fun x => theoremOneInitialRealDensity f₀ (x, z.2))
      (theoremOneInitialSpatialDerivative f₀ z) z.1 :=
  (h.spatial_differentiable z).hasFDerivAt

/-- The actual Euclidean gradient is a pointwise gradient witness. -/
theorem TheoremOneClassicalInitialRegularity.hasGradientAt
    {beta B₀ : ℝ} {f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d}
    (h : TheoremOneClassicalInitialRegularity beta B₀ f₀) (z : Boltzmann.PhasePoint d) :
    HasGradientAt (fun x => theoremOneInitialRealDensity f₀ (x, z.2))
      (theoremOneInitialSpatialGradient f₀ z) z.1 :=
  (h.spatial_differentiable z).hasGradientAt

/-- The stored inequality is exactly the printed joint bound using the real
density and the Euclidean magnitude of its spatial gradient. -/
theorem TheoremOneClassicalInitialRegularity.joint_gradient_bound
    {beta B₀ : ℝ} {f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d}
    (h : TheoremOneClassicalInitialRegularity beta B₀ f₀) :
    bolNormReal (2 * beta) (theoremOneInitialRealDensity f₀) +
      bolNorm (2 * beta) (fun z =>
        ENNReal.ofReal ‖theoremOneInitialSpatialGradient f₀ z‖) ≤ ENNReal.ofReal B₀ := by
  simpa only [h.bolNormReal_realDensity, theoremOneInitialSpatialGradient_norm]
    using h.joint_bound

/-- Exact equivalence with a derivative-field presentation. The field is
constrained by `HasFDerivAt`, hence must equal the actual spatial derivative;
there is no arbitrary semantic gradient-bound parameter. -/
theorem theoremOneClassicalInitialRegularity_iff_exists_derivative
    {beta B₀ : ℝ} {f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d} :
    TheoremOneClassicalInitialRegularity beta B₀ f₀ ↔
      (∀ z, f₀ z ≠ ⊤) ∧
      ∃ D : Boltzmann.PhasePoint d → (Boltzmann.Position d →L[ℝ] ℝ),
        (∀ z, HasFDerivAt (fun x => theoremOneInitialRealDensity f₀ (x, z.2))
          (D z) z.1) ∧
        bolNorm (2 * beta) f₀ +
          bolNorm (2 * beta) (fun z => ENNReal.ofReal ‖D z‖) ≤ ENNReal.ofReal B₀ := by
  constructor
  · intro h
    exact ⟨h.finite, theoremOneInitialSpatialDerivative f₀, h.hasFDerivAt, h.joint_bound⟩
  · rintro ⟨hfinite, D, hD, hbound⟩
    have heq : D = theoremOneInitialSpatialDerivative f₀ :=
      funext fun z => (hD z).fderiv.symm
    refine ⟨hfinite, fun z => (hD z).differentiableAt, ?_⟩
    simpa only [heq] using hbound

/-- Exact equivalence with a Euclidean gradient-field presentation. Again the
field must be the actual spatial gradient, by uniqueness of derivatives. -/
theorem theoremOneClassicalInitialRegularity_iff_exists_gradient
    {beta B₀ : ℝ} {f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d} :
    TheoremOneClassicalInitialRegularity beta B₀ f₀ ↔
      (∀ z, f₀ z ≠ ⊤) ∧
      ∃ G : Boltzmann.PhasePoint d → Boltzmann.Position d,
        (∀ z, HasGradientAt (fun x => theoremOneInitialRealDensity f₀ (x, z.2))
          (G z) z.1) ∧
        bolNorm (2 * beta) f₀ +
          bolNorm (2 * beta) (fun z => ENNReal.ofReal ‖G z‖) ≤ ENNReal.ofReal B₀ := by
  constructor
  · intro h
    refine ⟨h.finite, theoremOneInitialSpatialGradient f₀, h.hasGradientAt, ?_⟩
    simpa only [theoremOneInitialSpatialGradient_norm] using h.joint_bound
  · rintro ⟨hfinite, G, hG, hbound⟩
    have heq : G = theoremOneInitialSpatialGradient f₀ :=
      funext fun z => (hG z).gradient.symm
    refine ⟨hfinite, fun z => (hG z).differentiableAt, ?_⟩
    simpa only [heq, theoremOneInitialSpatialGradient_norm] using hbound

/-- Each summand of the joint bound is finite; no conversion of an infinite
norm to the real number zero is needed. -/
theorem TheoremOneClassicalInitialRegularity.norms_ne_top
    {beta B₀ : ℝ} {f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d}
    (h : TheoremOneClassicalInitialRegularity beta B₀ f₀) :
    bolNorm (2 * beta) f₀ ≠ ⊤ ∧
      bolNorm (2 * beta) (fun z =>
        ENNReal.ofReal ‖theoremOneInitialSpatialDerivative f₀ z‖) ≠ ⊤ := by
  have hjoint := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h.joint_bound
  exact ENNReal.add_ne_top.mp hjoint

end

end Boltzmann.Statistical

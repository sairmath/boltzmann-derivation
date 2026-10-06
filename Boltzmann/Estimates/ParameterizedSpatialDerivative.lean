module

public import Boltzmann.Basic.Measure
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Order.LiminfLimsup

/-!
# A measurable spatial gradient representative with arbitrary parameters

Source context: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, equation (1.17) and the differentiated-equation step following
(A.10). This is a derivative-measurability prerequisite, not that step itself.

The field below is defined by actual coordinate difference quotients at
positive radii `1 / (n + 1)` and their real limsups, in the genuine Euclidean
coordinate basis. Joint measurability needs only joint measurability of the
original real function; the parameter space has no topology or measure.
At EVERY point with a genuine spatial derivative the quotient sequence
converges and this field is exactly the actual Riesz gradient. For spatially
Lipschitz slices, Rademacher supplies that event separately for EACH parameter.

No arbitrary derivative selection, velocity mask, velocity continuity,
everywhere differentiability or identification of exceptional values is used.
No gradient Bol-norm bound or differentiated collision/Duhamel equation is
asserted. The limsup field is not asserted to be a derivative at points where
the original function fails to be differentiable.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open MeasureTheory Filter
open scoped NNReal Topology

noncomputable section

/-- The actual positive-radius difference quotient in one Euclidean coordinate,
with the parameter held fixed. -/
def spatialCoordinateDifferenceQuotient {d : ℕ} {Ω : Type*}
    (F : Position d × Ω → ℝ) (i : Fin d) (n : ℕ) (p : Position d × Ω) : ℝ :=
  (((n : ℝ) + 1)⁻¹)⁻¹ *
    (F (p.1 + ((n : ℝ) + 1)⁻¹ • EuclideanSpace.single i 1, p.2) - F p)

/-- A canonical spatial vector field, using real coordinate limsups rather than
a choice of spatial derivatives. Its genuine-gradient interpretation is proved
only at differentiability points below. -/
def parameterizedSpatialGradient {d : ℕ} {Ω : Type*}
    (F : Position d × Ω → ℝ) (p : Position d × Ω) : Position d :=
  WithLp.toLp 2 (fun i : Fin d ↦
    limsup (fun n : ℕ ↦ spatialCoordinateDifferenceQuotient F i n p) atTop)

/-- Each actual coordinate quotient is jointly measurable. -/
theorem measurable_spatialCoordinateDifferenceQuotient
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {F : Position d × Ω → ℝ} (hF : Measurable F) (i : Fin d) (n : ℕ) :
    Measurable (spatialCoordinateDifferenceQuotient F i n) := by
  exact measurable_const.mul
    ((hF.comp ((measurable_fst.add measurable_const).prodMk measurable_snd)).sub hF)

/-- The coordinate limsup construction gives joint measurability without a
parameter topology, parameter measure, or continuity in the parameter. -/
theorem measurable_parameterizedSpatialGradient
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {F : Position d × Ω → ℝ} (hF : Measurable F) :
    Measurable (parameterizedSpatialGradient F) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
  exact measurable_pi_lambda _ (fun i ↦
    Measurable.limsup (fun n ↦ measurable_spatialCoordinateDifferenceQuotient hF i n))

/-- A genuine spatial derivative controls the limit of every displayed
coordinate quotient, including arbitrary measurable or nonmeasurable parameters. -/
theorem tendsto_spatialCoordinateDifferenceQuotient_of_hasFDerivAt
    {d : ℕ} {Ω : Type*} {F : Position d × Ω → ℝ}
    {p : Ω} {x : Position d} {L : Position d →L[ℝ] ℝ}
    (hder : HasFDerivAt (fun y : Position d ↦ F (y, p)) L x) (i : Fin d) :
    Tendsto (fun n : ℕ ↦ spatialCoordinateDifferenceQuotient F i n (x, p)) atTop
      (𝓝 (L (EuclideanSpace.single i 1))) := by
  have hr0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hr : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hr0, Eventually.of_forall (fun n ↦ ?_)⟩
    change 0 < ((n : ℝ) + 1)⁻¹
    positivity
  simpa only [spatialCoordinateDifferenceQuotient, Function.comp_def, smul_eq_mul]
    using (hder.hasLineDerivAt (EuclideanSpace.single i 1)).tendsto_slope_zero_right.comp hr

/-- At any genuine spatial derivative point, the canonical measurable vector
is the actual Euclidean Riesz gradient, not a replacement gradient convention. -/
theorem parameterizedSpatialGradient_eq_gradient_of_hasFDerivAt
    {d : ℕ} {Ω : Type*} {F : Position d × Ω → ℝ}
    {p : Ω} {x : Position d} {L : Position d →L[ℝ] ℝ}
    (hder : HasFDerivAt (fun y : Position d ↦ F (y, p)) L x) :
    parameterizedSpatialGradient F (x, p) =
      gradient (fun y : Position d ↦ F (y, p)) x := by
  ext i
  change limsup (fun n : ℕ ↦ spatialCoordinateDifferenceQuotient F i n (x, p)) atTop = _
  rw [(tendsto_spatialCoordinateDifferenceQuotient_of_hasFDerivAt hder i).limsup_eq]
  have hcoord :
      inner ℝ (gradient (fun y : Position d ↦ F (y, p)) x)
        (EuclideanSpace.single i 1) = L (EuclideanSpace.single i 1) := by
    rw [inner_gradient_left, hder.fderiv]
  simpa only [EuclideanSpace.inner_single_right, conj_trivial, one_mul] using hcoord.symm

/-- Rademacher gives genuine spatial derivative and gradient witnesses for
EACH fixed parameter. The same explicit limsup field is used throughout;
there is no parameter exceptional set or common uncountable AE assertion. -/
theorem forall_parameter_ae_hasGradientAt_parameterizedSpatialGradient
    {d : ℕ} {Ω : Type*} {F : Position d × Ω → ℝ} {K : Ω → ℝ≥0}
    (spatial : ∀ p : Ω, LipschitzWith (K p) (fun x : Position d ↦ F (x, p))) :
    ∀ p : Ω, ∀ᵐ x : Position d ∂volume,
      HasFDerivAt (fun y : Position d ↦ F (y, p))
        (fderiv ℝ (fun y : Position d ↦ F (y, p)) x) x ∧
      HasGradientAt (fun y : Position d ↦ F (y, p))
        (parameterizedSpatialGradient F (x, p)) x ∧
      parameterizedSpatialGradient F (x, p) =
        gradient (fun y : Position d ↦ F (y, p)) x := by
  intro p
  filter_upwards [(spatial p).ae_differentiableAt (μ := (volume : Measure (Position d)))]
    with x hx
  have heq := parameterizedSpatialGradient_eq_gradient_of_hasFDerivAt hx.hasFDerivAt
  exact ⟨hx.hasFDerivAt, heq.symm ▸ hx.hasGradientAt, heq⟩

end

end Boltzmann.Estimates

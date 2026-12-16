module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Boltzmann.Molecule.ActualNormalThreeAngularChart
public import Boltzmann.HardSphere.PositionTubeVelocitySlices
public import Boltzmann.HardSphere.SignedTimeSliceIntegral
public import Boltzmann.Estimates.LinearVelocitySliceCoefficients
public import Boltzmann.Estimates.CollisionLocalizationIntegral
public import Boltzmann.Molecule.Cutting.Definition94
public import Boltzmann.Molecule.Cutting.Good
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Chart events of a good `{3}` component at the fold's `{3}` step

Locked arXiv:2408.07818v3: Definition 9.4(3a), (9.46), printed pp. 83--84;
Proposition 9.1(2), (9.1), (9.5), (9.12)--(9.13), printed pp. 75--77;
Proposition 9.2(1), (9.14)--(9.15), (9.21) and the position paragraph after
(9.21), printed pp. 77--78; the per-molecule bound (9.78), printed p. 89.

The Section 9.2 fold integrates a kept `{3}` node in the angular chart
`θ = (t, (ω, v))` against `angularMeasure d` with the integrand
`1_(a,b)(t) · 1_E(θ) · exp(-γ‖v‖²)` and no flux weight (the inventory speed
factor pays the flux). `chartMass E γ a b` is that integral; it is the
integrand of `Section92ActualThirtyThreeAFoldEvent.chartEventIntegral`.

This module contains only chart-coordinate analysis. With `u = v₁ - v`
(`v₁` the velocity of the fixed end, `v` the partner velocity) the five basic
events, all carrying the partner speed cap `‖v‖ ≤ R`, are

* `normalSlab R v₁ δ`:   `|u · ω| ≤ δ`,
* `perpCylinder R v₁ δ`: `‖u - (u · ω) ω‖ ≤ δ`,
* `fullTube R v₁ c h`:   `‖c + t u‖ ≤ h`,
* `normalTube R v₁ c h`: `‖c + t (u · ω) ω‖ ≤ h`,
* `perpTube R v₁ c h`:   `‖c + t (u - (u · ω) ω)‖ ≤ h`.

These are the cases of the proof of Proposition 9.2(1): the velocity cases
reduce by (9.21) to the first two; the position cases reduce, after
`|x_j + t v_j - (x₁ + t v₁)| ≤ ε` (here exact: the chart positions differ
from the tubes by at most `ε`), to the three tubes, and the time integral is
done by the dyadic signed-time decomposition. The velocity estimates use the
clock window as `(b - a)`; the tube estimates hold for every window, with a
term proportional to `(b - a)`.

The branch events of Definition 9.4(3a) are unions of these:
`cVelocityEvent`, `cPositionPairEvent`, `cExternalEvent` (C atom, either
chart sign) and `oVelocityEvent`, `oPositionPairEvent`, `oExternalEvent`
(O atom). Explicit bounds are proved for every window and every speed cap;
the clean form at `δ = ε^υ`, radius `ε^(1-υ) + ε`, `R = |log ε|^Cv`, `υ = 3^(-d-1)`
is `ofReal (goodThreeConstant d * ε^υ * |log ε|^(d Cv + 1)) * (1 + |(a,b)|)`
for `2 ≤ d`, `0 ≤ Cv`, `0 < ε ≤ 1/4`; the constant and threshold are fixed
before `ε`.

The initial-link branches `(e, e') ∈ L`, `(ei, ej) ∈ L` use the factor (3.9):
`initialLinkFactor_ofReal_le_near_add_far` bounds it by the near indicator
plus `ε^υ` (remark (ii) before (9.78)); the near part is a position event.

Nonclaims: no statement about molecules, parent states, chart parents or the
support of a fold integrand; the containment of the Definition 9.4
conditions in these events is `Section92ActualGoodThreeEventChart` and
`Section92ActualGoodThreeEventParent`. The TimesNear branch is not treated.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualGoodThreeEventVolume

open MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere ActualNormalThreeAngularChart
open scoped ENNReal InnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## The window-Gaussian chart mass -/

/-- The fold's `{3}`-step chart integral of an event: `∫ 1_(a,b)(t) 1_E(θ) e^{-γ‖v‖²}`. -/
def chartMass (E : Set (AngularVariables d)) (gamma a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ theta, (Set.Ioo a b).indicator (1 : ℝ → ℝ≥0∞) theta.1 *
      E.indicator (1 : AngularVariables d → ℝ≥0∞) theta *
      ENNReal.ofReal (Real.exp (-gamma * ‖theta.2.2‖ ^ 2)) ∂angularMeasure d

/-- The sphere-integrated velocity fiber of an event at a fixed clock. -/
def fiberMass (E : Set (AngularVariables d)) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ omega : CollisionNormal d, volume {v : Velocity d | (t, (omega, v)) ∈ E}
    ∂collisionSphereMeasure d

theorem chartMass_mono {E F : Set (AngularVariables d)} (subset : E ⊆ F) (gamma a b : ℝ) :
    chartMass E gamma a b ≤ chartMass F gamma a b := by
  apply lintegral_mono
  intro theta
  exact mul_le_mul' (mul_le_mul' le_rfl
    (Set.indicator_le_indicator_of_subset subset (fun _ => zero_le) theta)) le_rfl

private theorem measurable_integrand {E : Set (AngularVariables d)} (hE : MeasurableSet E)
    (gamma a b : ℝ) :
    Measurable (fun theta : AngularVariables d =>
      (Set.Ioo a b).indicator (1 : ℝ → ℝ≥0∞) theta.1 *
        E.indicator (1 : AngularVariables d → ℝ≥0∞) theta *
        ENNReal.ofReal (Real.exp (-gamma * ‖theta.2.2‖ ^ 2))) := by
  have window : Measurable (fun theta : AngularVariables d =>
      (Set.Ioo a b).indicator (1 : ℝ → ℝ≥0∞) theta.1) :=
    (measurable_const.indicator measurableSet_Ioo).comp measurable_fst
  have event : Measurable (E.indicator (1 : AngularVariables d → ℝ≥0∞)) :=
    measurable_const.indicator hE
  have gaussian : Measurable (fun theta : AngularVariables d =>
      ENNReal.ofReal (Real.exp (-gamma * ‖theta.2.2‖ ^ 2))) := by fun_prop
  exact (window.mul event).mul gaussian

/-- Subadditivity over a union with one measurable piece. -/
theorem chartMass_union_le {E F : Set (AngularVariables d)} (hE : MeasurableSet E)
    (gamma a b : ℝ) :
    chartMass (E ∪ F) gamma a b ≤ chartMass E gamma a b + chartMass F gamma a b := by
  unfold chartMass
  rw [← lintegral_add_left (measurable_integrand hE gamma a b)]
  refine lintegral_mono fun theta => ?_
  have cover : (E ∪ F).indicator (1 : AngularVariables d → ℝ≥0∞) theta ≤
      E.indicator (1 : AngularVariables d → ℝ≥0∞) theta +
        F.indicator (1 : AngularVariables d → ℝ≥0∞) theta := by
    by_cases inE : theta ∈ E
    · rw [Set.indicator_of_mem (Set.mem_union_left F inE), Set.indicator_of_mem inE]
      exact le_self_add
    · by_cases inF : theta ∈ F
      · rw [Set.indicator_of_mem (Set.mem_union_right E inF), Set.indicator_of_mem inF]
        exact le_add_self
      · rw [Set.indicator_of_notMem (fun member => member.elim inE inF)]
        exact zero_le
  calc
    (Set.Ioo a b).indicator (1 : ℝ → ℝ≥0∞) theta.1 *
        (E ∪ F).indicator (1 : AngularVariables d → ℝ≥0∞) theta *
        ENNReal.ofReal (Real.exp (-gamma * ‖theta.2.2‖ ^ 2)) ≤
      (Set.Ioo a b).indicator (1 : ℝ → ℝ≥0∞) theta.1 *
        (E.indicator (1 : AngularVariables d → ℝ≥0∞) theta +
          F.indicator (1 : AngularVariables d → ℝ≥0∞) theta) *
        ENNReal.ofReal (Real.exp (-gamma * ‖theta.2.2‖ ^ 2)) :=
      mul_le_mul' (mul_le_mul' le_rfl cover) le_rfl
    _ = _ := by rw [mul_add, add_mul]

private theorem lintegral_angular {F : AngularVariables d → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ theta, F theta ∂angularMeasure d) =
      ∫⁻ t : ℝ, ∫⁻ omega : CollisionNormal d, ∫⁻ v : Velocity d, F (t, (omega, v))
        ∂volume ∂collisionSphereMeasure d ∂volume := by
  unfold angularMeasure
  rw [lintegral_prod _ hF.aemeasurable]
  apply lintegral_congr
  intro t
  exact lintegral_prod _ (hF.comp (measurable_const.prodMk measurable_id)).aemeasurable

/-- Dropping the Gaussian (`γ ≥ 0`) and integrating the velocity first. -/
theorem chartMass_le_fiberMass {E : Set (AngularVariables d)} (hE : MeasurableSet E)
    {gamma : ℝ} (hgamma : 0 ≤ gamma) (a b : ℝ) :
    chartMass E gamma a b ≤ ∫⁻ t in Set.Ioo a b, fiberMass E t := by
  have gaussian_le (theta : AngularVariables d) :
      ENNReal.ofReal (Real.exp (-gamma * ‖theta.2.2‖ ^ 2)) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_one_iff.mpr
    have : 0 ≤ gamma * ‖theta.2.2‖ ^ 2 := mul_nonneg hgamma (sq_nonneg _)
    linarith
  let G : AngularVariables d → ℝ≥0∞ := fun theta =>
    (Set.Ioo a b).indicator (1 : ℝ → ℝ≥0∞) theta.1 *
      E.indicator (1 : AngularVariables d → ℝ≥0∞) theta
  have measurableG : Measurable G :=
    ((measurable_const.indicator measurableSet_Ioo).comp measurable_fst).mul
      (measurable_const.indicator hE)
  calc
    chartMass E gamma a b ≤ ∫⁻ theta, G theta ∂angularMeasure d := by
      apply lintegral_mono
      intro theta
      calc
        _ ≤ G theta * 1 := mul_le_mul' le_rfl (gaussian_le theta)
        _ = G theta := mul_one _
    _ = ∫⁻ t : ℝ, ∫⁻ omega : CollisionNormal d, ∫⁻ v : Velocity d, G (t, (omega, v))
        ∂volume ∂collisionSphereMeasure d ∂volume := lintegral_angular measurableG
    _ ≤ ∫⁻ t : ℝ, (Set.Ioo a b).indicator (fiberMass E) t := by
      apply lintegral_mono
      intro t
      by_cases inside : t ∈ Set.Ioo a b
      · rw [Set.indicator_of_mem inside]
        apply lintegral_mono
        intro omega
        have read (v : Velocity d) : G (t, (omega, v)) =
            {v : Velocity d | (t, (omega, v)) ∈ E}.indicator
              (1 : Velocity d → ℝ≥0∞) v := by
          change (Set.Ioo a b).indicator (1 : ℝ → ℝ≥0∞) t *
            E.indicator (1 : AngularVariables d → ℝ≥0∞) (t, (omega, v)) = _
          rw [Set.indicator_of_mem inside, Pi.one_apply, one_mul]
          by_cases member : (t, (omega, v)) ∈ E
          · rw [Set.indicator_of_mem member,
              Set.indicator_of_mem
                (show v ∈ {v : Velocity d | (t, (omega, v)) ∈ E} from member)]
            rfl
          · rw [Set.indicator_of_notMem member,
              Set.indicator_of_notMem
                (show v ∉ {v : Velocity d | (t, (omega, v)) ∈ E} from member)]
        simp_rw [read]
        exact lintegral_indicator_one_le _
      · simp only [G, Set.indicator_of_notMem inside, zero_mul, lintegral_zero, le_refl]
    _ = ∫⁻ t in Set.Ioo a b, fiberMass E t := lintegral_indicator measurableSet_Ioo _

/-- A uniform velocity-fiber bound costs the clock window. -/
theorem chartMass_le_window {E : Set (AngularVariables d)} (hE : MeasurableSet E)
    {gamma : ℝ} (hgamma : 0 ≤ gamma) (a b : ℝ) (B : ℝ≥0∞)
    (fiber : ∀ (t : ℝ) (omega : CollisionNormal d),
      volume {v : Velocity d | (t, (omega, v)) ∈ E} ≤ B) :
    chartMass E gamma a b ≤
      volume (Set.Ioo a b) * (collisionSphereMeasure d Set.univ * B) := by
  have sliced : ∀ t, fiberMass E t ≤ collisionSphereMeasure d Set.univ * B := by
    intro t
    calc
      fiberMass E t ≤ ∫⁻ _omega : CollisionNormal d, B ∂collisionSphereMeasure d :=
        lintegral_mono (fiber t)
      _ = _ := by rw [lintegral_const, mul_comm]
  calc
    chartMass E gamma a b ≤ ∫⁻ t in Set.Ioo a b, fiberMass E t :=
      chartMass_le_fiberMass hE hgamma a b
    _ ≤ ∫⁻ _t in Set.Ioo a b, collisionSphereMeasure d Set.univ * B :=
      lintegral_mono sliced
    _ = _ := by rw [setLIntegral_const, mul_comm]

/-- Tube form: the fibers lie in the speed ball and are linear in `h/|t|`
away from `|t| < h`; the clock is integrated by the signed dyadic cover. -/
theorem chartMass_le_tube {E : Set (AngularVariables d)} (hE : MeasurableSet E)
    {gamma : ℝ} (hgamma : 0 ≤ gamma) (a b R h : ℝ) (hh : 0 < h) (hhOne : h ≤ 1)
    (A : ℝ≥0∞) (capped : ∀ theta ∈ E, ‖theta.2.2‖ ≤ R)
    (fiber : ∀ (t : ℝ) (omega : CollisionNormal d), h ≤ |t| →
      volume {v : Velocity d | (t, (omega, v)) ∈ E} ≤ A * ENNReal.ofReal (h / |t|)) :
    chartMass E gamma a b ≤
      (collisionSphereMeasure d Set.univ * volume (Metric.closedBall (0 : Velocity d) R)) *
          ENNReal.ofReal (2 * h) +
        ENNReal.ofReal (1 + |Real.log h| / Real.log 2) *
          ((collisionSphereMeasure d Set.univ * A) * ENNReal.ofReal (4 * h)) +
        (collisionSphereMeasure d Set.univ * A) * ENNReal.ofReal h * volume (Set.Icc a b) := by
  have near (t : ℝ) (_ : |t| ≤ h) : fiberMass E t ≤
      collisionSphereMeasure d Set.univ * volume (Metric.closedBall (0 : Velocity d) R) := by
    calc
      fiberMass E t ≤ ∫⁻ _omega : CollisionNormal d,
          volume (Metric.closedBall (0 : Velocity d) R) ∂collisionSphereMeasure d := by
        apply lintegral_mono
        intro omega
        apply measure_mono
        intro v member
        simpa only [Metric.mem_closedBall, dist_zero_right] using capped _ member
      _ = _ := by rw [lintegral_const, mul_comm]
  have away (t : ℝ) (far : h ≤ |t|) : fiberMass E t ≤
      (collisionSphereMeasure d Set.univ * A) * ENNReal.ofReal (h / |t|) := by
    calc
      fiberMass E t ≤ ∫⁻ _omega : CollisionNormal d, A * ENNReal.ofReal (h / |t|)
          ∂collisionSphereMeasure d := lintegral_mono fun omega => fiber t omega far
      _ = _ := by rw [lintegral_const, mul_comm, mul_assoc]
  calc
    chartMass E gamma a b ≤ ∫⁻ t in Set.Ioo a b, fiberMass E t :=
      chartMass_le_fiberMass hE hgamma a b
    _ ≤ ∫⁻ t in Set.Icc a b, fiberMass E t :=
      lintegral_mono_set Set.Ioo_subset_Icc_self
    _ ≤ _ := HardSphere.SignedTimeSliceIntegral.lintegral_le_logarithmic_signed_time_slices
      (fiberMass E) a b h h hh hhOne hh.le _ _ near away

/-! ## The five basic events -/

/-- `|u · ω| ≤ δ` with `u = v₁ - v`, the normal case of (9.21). -/
def normalSlab (R : ℝ) (v₁ : Velocity d) (delta : ℝ) : Set (AngularVariables d) :=
  {theta | ‖theta.2.2‖ ≤ R ∧
    |⟪v₁ - theta.2.2, (theta.2.1 : Velocity d)⟫_ℝ| ≤ delta}

/-- `‖u - (u · ω) ω‖ ≤ δ`, the perpendicular case of (9.21). -/
def perpCylinder (R : ℝ) (v₁ : Velocity d) (delta : ℝ) : Set (AngularVariables d) :=
  {theta | ‖theta.2.2‖ ≤ R ∧ ‖(v₁ - theta.2.2) -
    ⟪v₁ - theta.2.2, (theta.2.1 : Velocity d)⟫_ℝ • (theta.2.1 : Velocity d)‖ ≤ delta}

/-- `‖c + t u‖ ≤ h`: the partner position tube. -/
def fullTube (R : ℝ) (v₁ c : Velocity d) (h : ℝ) : Set (AngularVariables d) :=
  {theta | ‖theta.2.2‖ ≤ R ∧ ‖c + theta.1 • (v₁ - theta.2.2)‖ ≤ h}

/-- `‖c + t (u · ω) ω‖ ≤ h`: the first-output position tube. -/
def normalTube (R : ℝ) (v₁ c : Velocity d) (h : ℝ) : Set (AngularVariables d) :=
  {theta | ‖theta.2.2‖ ≤ R ∧ ‖c + theta.1 •
    (⟪v₁ - theta.2.2, (theta.2.1 : Velocity d)⟫_ℝ • (theta.2.1 : Velocity d))‖ ≤ h}

/-- `‖c + t (u - (u · ω) ω)‖ ≤ h`: the second-output position tube. -/
def perpTube (R : ℝ) (v₁ c : Velocity d) (h : ℝ) : Set (AngularVariables d) :=
  {theta | ‖theta.2.2‖ ≤ R ∧ ‖c + theta.1 • ((v₁ - theta.2.2) -
    ⟪v₁ - theta.2.2, (theta.2.1 : Velocity d)⟫_ℝ • (theta.2.1 : Velocity d))‖ ≤ h}

private theorem measurable_normal :
    Measurable (fun theta : AngularVariables d => (theta.2.1 : Velocity d)) :=
  measurable_subtype_coe.comp measurable_snd.fst

private theorem measurable_relative (v₁ : Velocity d) :
    Measurable (fun theta : AngularVariables d => v₁ - theta.2.2) :=
  measurable_const.sub measurable_snd.snd

private theorem measurable_speed :
    Measurable (fun theta : AngularVariables d => ‖theta.2.2‖) :=
  measurable_snd.snd.norm

private theorem measurable_coefficient (v₁ : Velocity d) :
    Measurable (fun theta : AngularVariables d =>
      ⟪v₁ - theta.2.2, (theta.2.1 : Velocity d)⟫_ℝ) :=
  (measurable_relative v₁).inner measurable_normal

private theorem measurable_normalPart (v₁ : Velocity d) :
    Measurable (fun theta : AngularVariables d =>
      ⟪v₁ - theta.2.2, (theta.2.1 : Velocity d)⟫_ℝ • (theta.2.1 : Velocity d)) :=
  (measurable_coefficient v₁).smul measurable_normal

private theorem measurable_perpPart (v₁ : Velocity d) :
    Measurable (fun theta : AngularVariables d => (v₁ - theta.2.2) -
      ⟪v₁ - theta.2.2, (theta.2.1 : Velocity d)⟫_ℝ • (theta.2.1 : Velocity d)) :=
  (measurable_relative v₁).sub (measurable_normalPart v₁)

theorem measurableSet_normalSlab (R : ℝ) (v₁ : Velocity d) (delta : ℝ) :
    MeasurableSet (normalSlab R v₁ delta) := by
  have slab : Measurable (fun theta : AngularVariables d =>
      |⟪v₁ - theta.2.2, (theta.2.1 : Velocity d)⟫_ℝ|) :=
    continuous_abs.measurable.comp (measurable_coefficient v₁)
  exact (measurableSet_le measurable_speed measurable_const).inter
    (measurableSet_le slab measurable_const)

theorem measurableSet_perpCylinder (R : ℝ) (v₁ : Velocity d) (delta : ℝ) :
    MeasurableSet (perpCylinder R v₁ delta) := by
  have cylinder : Measurable (fun theta : AngularVariables d =>
      ‖(v₁ - theta.2.2) -
        ⟪v₁ - theta.2.2, (theta.2.1 : Velocity d)⟫_ℝ • (theta.2.1 : Velocity d)‖) :=
    (measurable_perpPart v₁).norm
  exact (measurableSet_le measurable_speed measurable_const).inter
    (measurableSet_le cylinder measurable_const)

theorem measurableSet_fullTube (R : ℝ) (v₁ c : Velocity d) (h : ℝ) :
    MeasurableSet (fullTube R v₁ c h) := by
  have tube : Measurable (fun theta : AngularVariables d =>
      ‖c + theta.1 • (v₁ - theta.2.2)‖) :=
    (measurable_const.add (measurable_fst.smul (measurable_relative v₁))).norm
  exact (measurableSet_le measurable_speed measurable_const).inter
    (measurableSet_le tube measurable_const)

theorem measurableSet_normalTube (R : ℝ) (v₁ c : Velocity d) (h : ℝ) :
    MeasurableSet (normalTube R v₁ c h) := by
  have tube : Measurable (fun theta : AngularVariables d => ‖c + theta.1 •
      (⟪v₁ - theta.2.2, (theta.2.1 : Velocity d)⟫_ℝ • (theta.2.1 : Velocity d))‖) :=
    (measurable_const.add (measurable_fst.smul (measurable_normalPart v₁))).norm
  exact (measurableSet_le measurable_speed measurable_const).inter
    (measurableSet_le tube measurable_const)

theorem measurableSet_perpTube (R : ℝ) (v₁ c : Velocity d) (h : ℝ) :
    MeasurableSet (perpTube R v₁ c h) := by
  have tube : Measurable (fun theta : AngularVariables d => ‖c + theta.1 • ((v₁ - theta.2.2) -
      ⟪v₁ - theta.2.2, (theta.2.1 : Velocity d)⟫_ℝ • (theta.2.1 : Velocity d))‖) :=
    (measurable_const.add (measurable_fst.smul (measurable_perpPart v₁))).norm
  exact (measurableSet_le measurable_speed measurable_const).inter
    (measurableSet_le tube measurable_const)

theorem fullTube_mono (R : ℝ) (v₁ c : Velocity d) {h h' : ℝ} (le : h ≤ h') :
    fullTube R v₁ c h ⊆ fullTube R v₁ c h' :=
  fun _ member => ⟨member.1, member.2.trans le⟩

theorem normalTube_mono (R : ℝ) (v₁ c : Velocity d) {h h' : ℝ} (le : h ≤ h') :
    normalTube R v₁ c h ⊆ normalTube R v₁ c h' :=
  fun _ member => ⟨member.1, member.2.trans le⟩

theorem perpTube_mono (R : ℝ) (v₁ c : Velocity d) {h h' : ℝ} (le : h ≤ h') :
    perpTube R v₁ c h ⊆ perpTube R v₁ c h' :=
  fun _ member => ⟨member.1, member.2.trans le⟩

/-! ## Explicit bounds of the five basic events -/

/-- The sphere mass. -/
abbrev sphere (d : ℕ) : ℝ≥0∞ := collisionSphereMeasure d Set.univ

/-- Normal velocity slab: `(b - a) |S^{d-1}| 2 (2R)^{d-1} δ`. -/
theorem chartMass_normalSlab_le (hd : 0 < d) {gamma : ℝ} (hgamma : 0 ≤ gamma) (a b : ℝ)
    {R delta : ℝ} (hR : 0 ≤ R) (hdelta : 0 ≤ delta) (v₁ : Velocity d) :
    chartMass (normalSlab R v₁ delta) gamma a b ≤
      volume (Set.Ioo a b) * (sphere d *
        (((2 : ℝ≥0∞) * ENNReal.ofReal (2 * R) ^ (d - 1)) * ENNReal.ofReal delta)) := by
  apply chartMass_le_window (measurableSet_normalSlab R v₁ delta) hgamma a b
  intro t omega
  calc
    volume {v : Velocity d | (t, (omega, v)) ∈ normalSlab R v₁ delta} ≤
        volume {v₂ : Velocity d | ‖v₂‖ ≤ R ∧
          |⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ - 0| ≤ delta} := by
      apply measure_mono
      intro v member
      exact ⟨member.1, by simpa only [sub_zero] using member.2⟩
    _ ≤ _ := LinearVelocitySliceCoefficients.volume_shifted_normal_velocity_le_linear
      hd omega v₁ 0 R delta hR hdelta

/-- Perpendicular velocity cylinder (`d ≥ 2`, `δ ≤ 2`):
`(b - a) |S^{d-1}| (2R) 2^{2d-3} δ`. -/
theorem chartMass_perpCylinder_le (hd : 2 ≤ d) {gamma : ℝ} (hgamma : 0 ≤ gamma) (a b : ℝ)
    {R delta : ℝ} (hR : 0 ≤ R) (hdelta : 0 ≤ delta) (hdeltaTwo : delta ≤ 2)
    (v₁ : Velocity d) :
    chartMass (perpCylinder R v₁ delta) gamma a b ≤
      volume (Set.Ioo a b) * (sphere d *
        ((ENNReal.ofReal (2 * R) * (2 : ℝ≥0∞) ^ (2 * d - 3)) * ENNReal.ofReal delta)) := by
  apply chartMass_le_window (measurableSet_perpCylinder R v₁ delta) hgamma a b
  intro t omega
  exact LinearVelocitySliceCoefficients.volume_perpendicular_velocity_le_linear
    hd omega v₁ R delta hR hdelta hdeltaTwo

private theorem ratio_le_one {h t : ℝ} (hh : 0 < h) (far : h ≤ |t|) : h / |t| ≤ 1 :=
  (div_le_one (hh.trans_le far)).mpr far

private theorem time_ne_zero {h t : ℝ} (hh : 0 < h) (far : h ≤ |t|) : t ≠ 0 :=
  abs_pos.mp (hh.trans_le far)

/-- The common tube bound, in the shape of `chartMass_le_tube`. -/
def tubeBound (d : ℕ) (R h : ℝ) (A : ℝ≥0∞) (a b : ℝ) : ℝ≥0∞ :=
  (sphere d * volume (Metric.closedBall (0 : Velocity d) R)) * ENNReal.ofReal (2 * h) +
    ENNReal.ofReal (1 + |Real.log h| / Real.log 2) *
      ((sphere d * A) * ENNReal.ofReal (4 * h)) +
    (sphere d * A) * ENNReal.ofReal h * volume (Set.Icc a b)

theorem tubeBound_mono (d : ℕ) (R h : ℝ) {A A' : ℝ≥0∞} (le : A ≤ A') (a b : ℝ) :
    tubeBound d R h A a b ≤ tubeBound d R h A' a b := by
  unfold tubeBound
  gcongr

/-- Partner position tube: fibers are translated balls of radius `h/|t|`. -/
theorem chartMass_fullTube_le (hd : 0 < d) {gamma : ℝ} (hgamma : 0 ≤ gamma) (a b : ℝ)
    {R h : ℝ} (hh : 0 < h) (hhOne : h ≤ 1) (v₁ c : Velocity d) :
    chartMass (fullTube R v₁ c h) gamma a b ≤
      tubeBound d R h
        (Estimates.euclideanBallVolumeConstant d * (2 : ℝ≥0∞) ^ (d - 1)) a b := by
  apply chartMass_le_tube (measurableSet_fullTube R v₁ c h) hgamma a b R h hh hhOne _
    (fun _ member => member.1)
  intro t omega far
  calc
    volume {v : Velocity d | (t, (omega, v)) ∈ fullTube R v₁ c h} ≤
        volume (Metric.closedBall (0 : Velocity d) (h / |t|)) :=
      HardSphere.PositionTubeVelocitySlices.volume_full_position_tube_le v₁ c t R h
        (time_ne_zero hh far)
    _ ≤ _ := LinearVelocitySliceCoefficients.volume_closedBall_le_linear hd 0 (h / |t|)
      (div_nonneg hh.le (abs_nonneg t)) ((ratio_le_one hh far).trans one_le_two)

/-- First-output position tube: fibers are translated normal slabs. -/
theorem chartMass_normalTube_le (hd : 0 < d) {gamma : ℝ} (hgamma : 0 ≤ gamma) (a b : ℝ)
    {R h : ℝ} (hR : 0 ≤ R) (hh : 0 < h) (hhOne : h ≤ 1) (v₁ c : Velocity d) :
    chartMass (normalTube R v₁ c h) gamma a b ≤
      tubeBound d R h ((2 : ℝ≥0∞) * ENNReal.ofReal (2 * R) ^ (d - 1)) a b := by
  apply chartMass_le_tube (measurableSet_normalTube R v₁ c h) hgamma a b R h hh hhOne _
    (fun _ member => member.1)
  intro t omega far
  calc
    volume {v : Velocity d | (t, (omega, v)) ∈ normalTube R v₁ c h} ≤
        ENNReal.ofReal (2 * (h / |t|)) * ENNReal.ofReal (2 * R) ^ (d - 1) :=
      HardSphere.PositionTubeVelocitySlices.volume_normal_position_tube_le hd omega v₁ c t R h
        (time_ne_zero hh far) hR hh.le
    _ = _ := by
      rw [ENNReal.ofReal_mul (p := 2) (q := h / |t|) (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_ofNat]
      exact mul_right_comm (2 : ℝ≥0∞) (ENNReal.ofReal (h / |t|))
        (ENNReal.ofReal (2 * R) ^ (d - 1))

/-- Second-output position tube (`d ≥ 2`): fibers are translated cylinders. -/
theorem chartMass_perpTube_le (hd : 2 ≤ d) {gamma : ℝ} (hgamma : 0 ≤ gamma) (a b : ℝ)
    {R h : ℝ} (hR : 0 ≤ R) (hh : 0 < h) (hhOne : h ≤ 1) (v₁ c : Velocity d) :
    chartMass (perpTube R v₁ c h) gamma a b ≤
      tubeBound d R h (ENNReal.ofReal (2 * R) * (2 : ℝ≥0∞) ^ (d - 1)) a b := by
  apply chartMass_le_tube (measurableSet_perpTube R v₁ c h) hgamma a b R h hh hhOne _
    (fun _ member => member.1)
  intro t omega far
  have ratio := ratio_le_one hh far
  have ratioNonneg : 0 ≤ h / |t| := div_nonneg hh.le (abs_nonneg t)
  calc
    volume {v : Velocity d | (t, (omega, v)) ∈ perpTube R v₁ c h} ≤
        ENNReal.ofReal (2 * R) * ENNReal.ofReal (2 * (h / |t|)) ^ (d - 1) :=
      HardSphere.PositionTubeVelocitySlices.volume_perpendicular_position_tube_le
        (by omega) omega v₁ c t R h (time_ne_zero hh far) hR hh.le
    _ = ENNReal.ofReal (2 * R) *
        ((2 : ℝ≥0∞) ^ (d - 1) * ENNReal.ofReal (h / |t|) ^ (d - 1)) := by
      rw [ENNReal.ofReal_mul (p := 2) (q := h / |t|) (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_ofNat, mul_pow]
    _ ≤ ENNReal.ofReal (2 * R) * ((2 : ℝ≥0∞) ^ (d - 1) * ENNReal.ofReal (h / |t|)) := by
      gcongr
      have small : ENNReal.ofReal (h / |t|) ≤ 1 := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal ratio
      exact pow_le_of_le_one zero_le small (by omega)
    _ = _ := by ac_rfl

/-! ## The branch events of Definition 9.4(3a) -/

/-- C atom, two different ends at the atom with close velocities: by (9.21)
every one of the six pairs gives the normal slab or the perpendicular cylinder. -/
def cVelocityEvent (R : ℝ) (v₁ : Velocity d) (delta : ℝ) : Set (AngularVariables d) :=
  normalSlab R v₁ delta ∪ perpCylinder R v₁ delta

/-- C atom, two different ends at the atom with close positions (the radius
already contains the `ε` contact shift): every pair gives a normal or a
perpendicular tube centered at zero. -/
def cPositionPairEvent (R : ℝ) (v₁ : Velocity d) (h : ℝ) : Set (AngularVariables d) :=
  normalTube R v₁ 0 h ∪ perpTube R v₁ 0 h

/-- C atom, a non-fixed end near the external center `x*`; `c = x₁ - x*`. -/
def cExternalEvent (R : ℝ) (v₁ c : Velocity d) (h : ℝ) : Set (AngularVariables d) :=
  fullTube R v₁ c h ∪ (normalTube R v₁ c h ∪ perpTube R v₁ c h)

/-- O atom, two non-serial ends with close velocities: `|v₁ - v| ≤ δ`. -/
def oVelocityEvent (R : ℝ) (v₁ : Velocity d) (delta : ℝ) : Set (AngularVariables d) :=
  normalSlab R v₁ delta

/-- O atom, two non-serial ends with close positions: the partner tube at zero. -/
def oPositionPairEvent (R : ℝ) (v₁ : Velocity d) (h : ℝ) : Set (AngularVariables d) :=
  fullTube R v₁ 0 h

/-- O atom, an end not serial with the fixed end near the external center. -/
def oExternalEvent (R : ℝ) (v₁ c : Velocity d) (h : ℝ) : Set (AngularVariables d) :=
  fullTube R v₁ c h

theorem measurableSet_cVelocityEvent (R : ℝ) (v₁ : Velocity d) (delta : ℝ) :
    MeasurableSet (cVelocityEvent R v₁ delta) :=
  (measurableSet_normalSlab R v₁ delta).union (measurableSet_perpCylinder R v₁ delta)

theorem measurableSet_cPositionPairEvent (R : ℝ) (v₁ : Velocity d) (h : ℝ) :
    MeasurableSet (cPositionPairEvent R v₁ h) :=
  (measurableSet_normalTube R v₁ 0 h).union (measurableSet_perpTube R v₁ 0 h)

theorem measurableSet_cExternalEvent (R : ℝ) (v₁ c : Velocity d) (h : ℝ) :
    MeasurableSet (cExternalEvent R v₁ c h) :=
  (measurableSet_fullTube R v₁ c h).union
    ((measurableSet_normalTube R v₁ c h).union (measurableSet_perpTube R v₁ c h))

/-! ## Real coefficients -/

/-- The sphere mass as a real number. -/
def sphereReal (d : ℕ) : ℝ := (sphere d).toReal

/-- The unit-ball volume constant as a real number. -/
def ballReal (d : ℕ) : ℝ := (Estimates.euclideanBallVolumeConstant d).toReal

theorem sphereReal_nonneg (d : ℕ) : 0 ≤ sphereReal d := ENNReal.toReal_nonneg

theorem ballReal_nonneg (d : ℕ) : 0 ≤ ballReal d := ENNReal.toReal_nonneg

theorem sphere_eq_ofReal (d : ℕ) : sphere d = ENNReal.ofReal (sphereReal d) :=
  (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

theorem ball_eq_ofReal (d : ℕ) :
    Estimates.euclideanBallVolumeConstant d = ENNReal.ofReal (ballReal d) :=
  (ENNReal.ofReal_toReal ENNReal.ofReal_ne_top).symm

theorem volume_closedBall_eq_ofReal (hd : 0 < d) {R : ℝ} (hR : 0 ≤ R) :
    volume (Metric.closedBall (0 : Velocity d) R) = ENNReal.ofReal (ballReal d * R ^ d) := by
  haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have formula : volume (Metric.closedBall (0 : Velocity d) R) =
      ENNReal.ofReal R ^ d * Estimates.euclideanBallVolumeConstant d := by
    rw [EuclideanSpace.volume_closedBall (Fin d) 0 R, Fintype.card_fin]
    rfl
  rw [formula, ball_eq_ofReal, ← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_mul (pow_nonneg hR d),
    mul_comm]

private theorem ofReal_sum_le_mul_one_add {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (W : ℝ≥0∞) :
    ENNReal.ofReal x + ENNReal.ofReal y + ENNReal.ofReal z * W ≤
      ENNReal.ofReal (x + y + z) * (1 + W) := by
  rw [ENNReal.ofReal_add (add_nonneg hx hy) hz, ENNReal.ofReal_add hx hy, mul_add, mul_one]
  calc
    ENNReal.ofReal x + ENNReal.ofReal y + ENNReal.ofReal z * W ≤
        (ENNReal.ofReal x + ENNReal.ofReal y + ENNReal.ofReal z) +
          ENNReal.ofReal z * W := add_le_add le_self_add le_rfl
    _ ≤ _ := add_le_add le_rfl (mul_le_mul' le_add_self le_rfl)

private theorem log_two_gt_half : (1 : ℝ) / 2 < Real.log 2 := by
  have := Real.log_two_gt_d9
  norm_num at this ⊢
  linarith

/-- The dyadic count at radius `ρ` is at most `3L` when `|log ρ| ≤ L` and `1 ≤ L`. -/
theorem dyadic_count_le {ρ L : ℝ} (hL : 1 ≤ L) (hlog : |Real.log ρ| ≤ L) :
    1 + |Real.log ρ| / Real.log 2 ≤ 3 * L := by
  have logPositive : 0 < Real.log 2 := by linarith [log_two_gt_half]
  have quotient : |Real.log ρ| / Real.log 2 ≤ 2 * L := by
    rw [div_le_iff₀ logPositive]
    nlinarith [log_two_gt_half, abs_nonneg (Real.log ρ)]
  linarith

/-- A tube bound with a real coefficient `A₀ ≤ (c_d + 1) 2^d R^d`, for `R ≥ 1`. -/
theorem tubeBound_le_ofReal (hd : 0 < d) {R ρ L A₀ : ℝ} (hR : 1 ≤ R) (hρ : 0 ≤ ρ)
    (hL : 1 ≤ L)
    (hlog : |Real.log ρ| ≤ L) (hA0 : 0 ≤ A₀) (hA : A₀ ≤ (ballReal d + 1) * 2 ^ d * R ^ d)
    (a b : ℝ) :
    tubeBound d R ρ (ENNReal.ofReal A₀) a b ≤
      ENNReal.ofReal (15 * sphereReal d * ((ballReal d + 1) * 2 ^ d * R ^ d) * L * ρ) *
        (1 + volume (Set.Ioo a b)) := by
  have hσ := sphereReal_nonneg d
  have hc := ballReal_nonneg d
  have hRd : 0 ≤ R ^ d := pow_nonneg (by linarith) d
  have logPositive : 0 < Real.log 2 := by linarith [log_two_gt_half]
  set N := 1 + |Real.log ρ| / Real.log 2 with hNdef
  have hN0 : 0 ≤ N := by positivity
  have hN := dyadic_count_le hL hlog
  set M := (ballReal d + 1) * 2 ^ d * R ^ d with hMdef
  have hcM : ballReal d * R ^ d ≤ M := by
    have two : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    calc
      ballReal d * R ^ d ≤ (ballReal d + 1) * 2 ^ d * R ^ d := by
        apply mul_le_mul_of_nonneg_right _ hRd
        nlinarith
      _ = M := rfl
  have first : (sphere d * volume (Metric.closedBall (0 : Velocity d) R)) *
      ENNReal.ofReal (2 * ρ) =
        ENNReal.ofReal (sphereReal d * (ballReal d * R ^ d) * (2 * ρ)) := by
    rw [sphere_eq_ofReal, volume_closedBall_eq_ofReal hd (by linarith),
      ← ENNReal.ofReal_mul hσ, ← ENNReal.ofReal_mul (mul_nonneg hσ (mul_nonneg hc hRd))]
  have second : ENNReal.ofReal N * ((sphere d * ENNReal.ofReal A₀) * ENNReal.ofReal (4 * ρ)) =
      ENNReal.ofReal (N * (sphereReal d * A₀ * (4 * ρ))) := by
    rw [sphere_eq_ofReal, ← ENNReal.ofReal_mul hσ, ← ENNReal.ofReal_mul (mul_nonneg hσ hA0),
      ← ENNReal.ofReal_mul hN0]
  have third : (sphere d * ENNReal.ofReal A₀) * ENNReal.ofReal ρ * volume (Set.Icc a b) =
      ENNReal.ofReal (sphereReal d * A₀ * ρ) * volume (Set.Ioo a b) := by
    rw [sphere_eq_ofReal, ← ENNReal.ofReal_mul hσ, ← ENNReal.ofReal_mul (mul_nonneg hσ hA0),
      Real.volume_Icc, Real.volume_Ioo]
  unfold tubeBound
  rw [first, second, third]
  refine (ofReal_sum_le_mul_one_add (by positivity) (by positivity) (by positivity) _).trans ?_
  apply mul_le_mul' _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  have hM0 : 0 ≤ M := by positivity
  have step1 : sphereReal d * (ballReal d * R ^ d) * (2 * ρ) ≤ sphereReal d * M * (2 * ρ) := by
    gcongr
  have step2 : N * (sphereReal d * A₀ * (4 * ρ)) ≤
      (3 * L) * (sphereReal d * M * (4 * ρ)) := by
    gcongr
  have step3 : sphereReal d * A₀ * ρ ≤ sphereReal d * M * ρ := by gcongr
  have base : 0 ≤ sphereReal d * M * ρ := by positivity
  nlinarith

/-! ## Explicit bounds of the branch events -/

theorem chartMass_cVelocityEvent_le (hd : 2 ≤ d) {gamma : ℝ} (hgamma : 0 ≤ gamma) (a b : ℝ)
    {R delta : ℝ} (hR : 0 ≤ R) (hdelta : 0 ≤ delta) (hdeltaTwo : delta ≤ 2)
    (v₁ : Velocity d) :
    chartMass (cVelocityEvent R v₁ delta) gamma a b ≤
      volume (Set.Ioo a b) * (sphere d *
        (((2 : ℝ≥0∞) * ENNReal.ofReal (2 * R) ^ (d - 1)) * ENNReal.ofReal delta)) +
      volume (Set.Ioo a b) * (sphere d *
        ((ENNReal.ofReal (2 * R) * (2 : ℝ≥0∞) ^ (2 * d - 3)) * ENNReal.ofReal delta)) :=
  (chartMass_union_le (measurableSet_normalSlab R v₁ delta) gamma a b).trans
    (add_le_add (chartMass_normalSlab_le (by omega) hgamma a b hR hdelta v₁)
      (chartMass_perpCylinder_le hd hgamma a b hR hdelta hdeltaTwo v₁))

theorem chartMass_cPositionPairEvent_le (hd : 2 ≤ d) {gamma : ℝ} (hgamma : 0 ≤ gamma)
    (a b : ℝ)
    {R h : ℝ} (hR : 0 ≤ R) (hh : 0 < h) (hhOne : h ≤ 1) (v₁ : Velocity d) :
    chartMass (cPositionPairEvent R v₁ h) gamma a b ≤
      tubeBound d R h ((2 : ℝ≥0∞) * ENNReal.ofReal (2 * R) ^ (d - 1)) a b +
        tubeBound d R h (ENNReal.ofReal (2 * R) * (2 : ℝ≥0∞) ^ (d - 1)) a b :=
  (chartMass_union_le (measurableSet_normalTube R v₁ 0 h) gamma a b).trans
    (add_le_add (chartMass_normalTube_le (by omega) hgamma a b hR hh hhOne v₁ 0)
      (chartMass_perpTube_le hd hgamma a b hR hh hhOne v₁ 0))

theorem chartMass_cExternalEvent_le (hd : 2 ≤ d) {gamma : ℝ} (hgamma : 0 ≤ gamma) (a b : ℝ)
    {R h : ℝ} (hR : 0 ≤ R) (hh : 0 < h) (hhOne : h ≤ 1) (v₁ c : Velocity d) :
    chartMass (cExternalEvent R v₁ c h) gamma a b ≤
      tubeBound d R h (Estimates.euclideanBallVolumeConstant d * (2 : ℝ≥0∞) ^ (d - 1)) a b +
        (tubeBound d R h ((2 : ℝ≥0∞) * ENNReal.ofReal (2 * R) ^ (d - 1)) a b +
          tubeBound d R h (ENNReal.ofReal (2 * R) * (2 : ℝ≥0∞) ^ (d - 1)) a b) :=
  (chartMass_union_le (measurableSet_fullTube R v₁ c h) gamma a b).trans
    (add_le_add (chartMass_fullTube_le (by omega) hgamma a b hh hhOne v₁ c)
      ((chartMass_union_le (measurableSet_normalTube R v₁ c h) gamma a b).trans
        (add_le_add (chartMass_normalTube_le (by omega) hgamma a b hR hh hhOne v₁ c)
          (chartMass_perpTube_le hd hgamma a b hR hh hhOne v₁ c))))

/-! ## Clean bounds for a speed cap `R ≥ 1` -/

/-- The three tube coefficients are at most `(c_d + 1) 2^d R^d`. -/
theorem tube_coefficients_le (hd : 1 ≤ d) {R : ℝ} (hR : 1 ≤ R) :
    Estimates.euclideanBallVolumeConstant d * (2 : ℝ≥0∞) ^ (d - 1) =
        ENNReal.ofReal (ballReal d * 2 ^ (d - 1)) ∧
      ballReal d * 2 ^ (d - 1) ≤ (ballReal d + 1) * 2 ^ d * R ^ d ∧
      (2 : ℝ≥0∞) * ENNReal.ofReal (2 * R) ^ (d - 1) =
        ENNReal.ofReal (2 * (2 * R) ^ (d - 1)) ∧
      2 * (2 * R) ^ (d - 1) ≤ (ballReal d + 1) * 2 ^ d * R ^ d ∧
      ENNReal.ofReal (2 * R) * (2 : ℝ≥0∞) ^ (d - 1) = ENNReal.ofReal (2 * R * 2 ^ (d - 1)) ∧
      2 * R * 2 ^ (d - 1) ≤ (ballReal d + 1) * 2 ^ d * R ^ d := by
  have hc := ballReal_nonneg d
  have hR0 : 0 ≤ R := by linarith
  have Rd : 1 ≤ R ^ d := one_le_pow₀ hR
  have twoPow : (2 : ℝ) ^ d = 2 * 2 ^ (d - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have twoPowNonneg : (0 : ℝ) ≤ 2 ^ (d - 1) := by positivity
  have twoDNonneg : (0 : ℝ) ≤ 2 ^ d := by positivity
  have pred_le : R ^ (d - 1) ≤ R ^ d := pow_le_pow_right₀ hR (by omega)
  have R_le : R ≤ R ^ d := by simpa using pow_le_pow_right₀ hR hd
  -- the common majorant `M = (c + 1) 2^d R^d` dominates `2^d R^d` and `(c + 1) 2^(d-1)`
  have majorant : 2 ^ d * R ^ d ≤ (ballReal d + 1) * 2 ^ d * R ^ d := by
    have : 2 ^ d * R ^ d * 1 ≤ 2 ^ d * R ^ d * (ballReal d + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ENNReal.ofReal_mul (p := ballReal d) (q := 2 ^ (d - 1)) hc,
      ENNReal.ofReal_pow (p := 2) (by norm_num), ENNReal.ofReal_ofNat, ball_eq_ofReal]
  · have first : ballReal d * 2 ^ (d - 1) ≤ 2 ^ d * R ^ d * (ballReal d + 1) := by
      have : (ballReal d + 1) * 2 ^ (d - 1) * 1 ≤ (ballReal d + 1) * 2 ^ (d - 1) * (2 * R ^ d) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      rw [twoPow]
      nlinarith
    linarith
  · rw [ENNReal.ofReal_mul (p := 2) (q := (2 * R) ^ (d - 1)) (by norm_num),
      ENNReal.ofReal_pow (p := 2 * R) (by positivity), ENNReal.ofReal_ofNat]
  · have expand : 2 * (2 * R) ^ (d - 1) = 2 ^ d * R ^ (d - 1) := by
      rw [mul_pow, twoPow]
      ring
    rw [expand]
    exact (mul_le_mul_of_nonneg_left pred_le twoDNonneg).trans majorant
  · rw [ENNReal.ofReal_mul (p := 2 * R) (q := 2 ^ (d - 1)) (by positivity),
      ENNReal.ofReal_pow (p := 2) (by norm_num), ENNReal.ofReal_ofNat]
  · have expand : 2 * R * 2 ^ (d - 1) = 2 ^ d * R := by
      rw [twoPow]
      ring
    rw [expand]
    exact (mul_le_mul_of_nonneg_left R_le twoDNonneg).trans majorant

/-- Normal velocity slab, `R ≥ 1`: `σ 2^d R^d δ (b - a)`. -/
theorem chartMass_normalSlab_le_ofReal (hd : 1 ≤ d) {gamma : ℝ} (hgamma : 0 ≤ gamma)
    (a b : ℝ)
    {R delta : ℝ} (hR : 1 ≤ R) (hdelta : 0 ≤ delta) (v₁ : Velocity d) :
    chartMass (normalSlab R v₁ delta) gamma a b ≤
      ENNReal.ofReal (sphereReal d * 2 ^ d * R ^ d * delta) * volume (Set.Ioo a b) := by
  have coefficient := (tube_coefficients_le hd hR).2.2.1
  have hσ := sphereReal_nonneg d
  have hR0 : 0 ≤ R := by linarith
  have A0 : (0 : ℝ) ≤ 2 * (2 * R) ^ (d - 1) := by positivity
  refine (chartMass_normalSlab_le (by omega) hgamma a b hR0 hdelta v₁).trans ?_
  have combine : sphere d * (((2 : ℝ≥0∞) * ENNReal.ofReal (2 * R) ^ (d - 1)) *
      ENNReal.ofReal delta) = ENNReal.ofReal (sphereReal d * (2 * (2 * R) ^ (d - 1) * delta)) := by
    rw [coefficient, sphere_eq_ofReal, ENNReal.ofReal_mul hσ, ENNReal.ofReal_mul A0]
  rw [combine, mul_comm]
  apply mul_le_mul' _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  have twoPow : (2 : ℝ) ^ d = 2 * 2 ^ (d - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have expand : 2 * (2 * R) ^ (d - 1) = 2 ^ d * R ^ (d - 1) := by
    rw [mul_pow, twoPow]
    ring
  have hRd : R ^ (d - 1) ≤ R ^ d := pow_le_pow_right₀ hR (by omega)
  rw [expand]
  calc
    sphereReal d * (2 ^ d * R ^ (d - 1) * delta) ≤ sphereReal d * (2 ^ d * R ^ d * delta) := by
      gcongr
    _ = _ := by ring

/-- Perpendicular velocity cylinder, `d ≥ 2`, `R ≥ 1`, `δ ≤ 2`:
`σ 2^(2d) R^d δ (b - a)`. -/
theorem chartMass_perpCylinder_le_ofReal (hd : 2 ≤ d) {gamma : ℝ} (hgamma : 0 ≤ gamma)
    (a b : ℝ) {R delta : ℝ} (hR : 1 ≤ R) (hdelta : 0 ≤ delta) (hdeltaTwo : delta ≤ 2)
    (v₁ : Velocity d) :
    chartMass (perpCylinder R v₁ delta) gamma a b ≤
      ENNReal.ofReal (sphereReal d * 2 ^ (2 * d) * R ^ d * delta) * volume (Set.Ioo a b) := by
  have hσ := sphereReal_nonneg d
  have hR0 : 0 ≤ R := by linarith
  have A0 : (0 : ℝ) ≤ 2 * R * 2 ^ (2 * d - 3) := by positivity
  refine (chartMass_perpCylinder_le hd hgamma a b hR0 hdelta hdeltaTwo v₁).trans ?_
  have combine : sphere d * ((ENNReal.ofReal (2 * R) * (2 : ℝ≥0∞) ^ (2 * d - 3)) *
      ENNReal.ofReal delta) =
        ENNReal.ofReal (sphereReal d * (2 * R * 2 ^ (2 * d - 3) * delta)) := by
    rw [sphere_eq_ofReal, ENNReal.ofReal_mul hσ, ENNReal.ofReal_mul A0,
      ENNReal.ofReal_mul (p := 2 * R) (q := 2 ^ (2 * d - 3)) (by positivity),
      ENNReal.ofReal_pow (p := 2) (by norm_num), ENNReal.ofReal_ofNat]
  rw [combine, mul_comm]
  apply mul_le_mul' _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  have R_le : R ≤ R ^ d := by simpa using pow_le_pow_right₀ hR (show 1 ≤ d by omega)
  have twoPow : (2 : ℝ) * 2 ^ (2 * d - 3) ≤ 2 ^ (2 * d) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    sphereReal d * (2 * R * 2 ^ (2 * d - 3) * delta) =
        sphereReal d * ((2 * 2 ^ (2 * d - 3)) * R) * delta := by ring
    _ ≤ sphereReal d * (2 ^ (2 * d) * R ^ d) * delta := by
      gcongr
    _ = _ := by ring

/-- Any of the three tubes at radius `ρ ≤ 1`, speed cap `R ≥ 1`,
`|log ρ| ≤ L`, `1 ≤ L`: `15 σ (c_d + 1) 2^d R^d L ρ (1 + (b - a))`. -/
theorem chartMass_tube_le_ofReal (hd : 2 ≤ d) {gamma : ℝ} (hgamma : 0 ≤ gamma) (a b : ℝ)
    {R ρ L : ℝ} (hR : 1 ≤ R) (hρ : 0 < ρ) (hρOne : ρ ≤ 1) (hL : 1 ≤ L)
    (hlog : |Real.log ρ| ≤ L) (v₁ c : Velocity d) :
    let K := ENNReal.ofReal (15 * sphereReal d * ((ballReal d + 1) * 2 ^ d * R ^ d) * L * ρ) *
      (1 + volume (Set.Ioo a b))
    chartMass (fullTube R v₁ c ρ) gamma a b ≤ K ∧
      chartMass (normalTube R v₁ c ρ) gamma a b ≤ K ∧
      chartMass (perpTube R v₁ c ρ) gamma a b ≤ K := by
  intro K
  obtain ⟨fullEq, fullLe, normalEq, normalLe, perpEq, perpLe⟩ :=
    tube_coefficients_le (by omega : 1 ≤ d) hR
  have hR0 : 0 ≤ R := by linarith
  refine ⟨?_, ?_, ?_⟩
  · refine (chartMass_fullTube_le (by omega) hgamma a b hρ hρOne v₁ c).trans ?_
    rw [fullEq]
    exact tubeBound_le_ofReal (by omega) hR hρ.le hL hlog
      (mul_nonneg (ballReal_nonneg d) (by positivity)) fullLe a b
  · refine (chartMass_normalTube_le (by omega) hgamma a b hR0 hρ hρOne v₁ c).trans ?_
    rw [normalEq]
    exact tubeBound_le_ofReal (by omega) hR hρ.le hL hlog (by positivity) normalLe a b
  · refine (chartMass_perpTube_le hd hgamma a b hR0 hρ hρOne v₁ c).trans ?_
    rw [perpEq]
    exact tubeBound_le_ofReal (by omega) hR hρ.le hL hlog (by positivity) perpLe a b

/-! ## The clean form at the thresholds of Definition 9.4 -/

/-- `nearThreshold` of Definition 9.4 is `ε^(1-υ)`. -/
theorem nearThreshold_eq (d : ℕ) (epsilon : ℝ) :
    RawIncidence.nearThreshold d epsilon = epsilon ^ (1 - RawIncidence.upsilon d) := rfl

/-- `farThreshold` of Definition 9.4 is `ε^υ`. -/
theorem farThreshold_eq (d : ℕ) (epsilon : ℝ) :
    RawIncidence.farThreshold d epsilon = epsilon ^ RawIncidence.upsilon d := rfl

theorem upsilon_le_half (d : ℕ) : RawIncidence.upsilon d ≤ 1 / 2 := by
  rw [RawIncidence.upsilon_eq]
  have three : (3 : ℝ) ≤ 3 ^ (d + 1) := by
    calc
      (3 : ℝ) = 3 ^ 1 := (pow_one 3).symm
      _ ≤ 3 ^ (d + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [inv_le_comm₀ (by positivity) (by norm_num)]
  linarith

/-- The per-piece constant, fixed before `ε`. -/
def goodThreePieceConstant (d : ℕ) : ℝ :=
  2 ^ (2 * d + 5) * (sphereReal d + 1) * (ballReal d + 1)

/-- The constant of the clean form of every branch, fixed before `ε`. -/
def goodThreeConstant (d : ℕ) : ℝ := 4 * goodThreePieceConstant d

/-- The logarithmic exponent `K = d Cv + 1` of the clean form. -/
def goodThreeLogExponent (d : ℕ) (Cv : ℝ) : ℝ := (d : ℝ) * Cv + 1

/-- The clean (9.78) rate of a good `{3}` branch at the fold step:
`C ε^υ |log ε|^K (1 + |(a,b)|)`. -/
def goodThreeRate (d : ℕ) (Cv epsilon a b : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (goodThreeConstant d * epsilon ^ RawIncidence.upsilon d *
    |Real.log epsilon| ^ goodThreeLogExponent d Cv) * (1 + volume (Set.Ioo a b))

theorem goodThreePieceConstant_nonneg (d : ℕ) : 0 ≤ goodThreePieceConstant d := by
  unfold goodThreePieceConstant
  have := sphereReal_nonneg d
  have := ballReal_nonneg d
  positivity

/-- The elementary facts at `0 < ε ≤ 1/4`, `R = |log ε|^Cv`, `0 ≤ Cv`. -/
theorem epsilon_facts (d : ℕ) {epsilon : ℝ} (he : 0 < epsilon) (heq : epsilon ≤ 1 / 4)
    {Cv : ℝ} (hCv : 0 ≤ Cv) :
    1 ≤ |Real.log epsilon| ∧ 1 ≤ |Real.log epsilon| ^ Cv ∧
      0 ≤ RawIncidence.farThreshold d epsilon ∧ RawIncidence.farThreshold d epsilon ≤ 1 ∧
      0 < RawIncidence.nearThreshold d epsilon + epsilon ∧
      RawIncidence.nearThreshold d epsilon + epsilon ≤ 1 ∧
      RawIncidence.nearThreshold d epsilon + epsilon ≤ 2 * RawIncidence.farThreshold d epsilon ∧
      |Real.log (RawIncidence.nearThreshold d epsilon + epsilon)| ≤ |Real.log epsilon| ∧
      (|Real.log epsilon| ^ Cv) ^ d = |Real.log epsilon| ^ ((d : ℝ) * Cv) := by
  set u := RawIncidence.upsilon d with hu
  have hu0 : 0 ≤ u := (RawIncidence.upsilon_pos d).le
  have huHalf : u ≤ 1 / 2 := upsilon_le_half d
  have heOne : epsilon ≤ 1 := by linarith
  -- `|log ε| ≥ 1`
  have logQuarter : Real.log epsilon ≤ -1 := by
    have mono : Real.log epsilon ≤ Real.log (1 / 4) := Real.log_le_log he heq
    have quarter : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
      rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have two := Real.log_two_gt_d9
    norm_num at two
    linarith
  have hL : 1 ≤ |Real.log epsilon| := by
    rw [abs_of_neg (by linarith)]
    linarith
  have hLpos : 0 < |Real.log epsilon| := by linarith
  -- powers of `ε`
  have near_eq := nearThreshold_eq d epsilon
  have far_eq := farThreshold_eq d epsilon
  have epsLeNear : epsilon ≤ epsilon ^ (1 - u) := by
    calc
      epsilon = epsilon ^ (1 : ℝ) := (Real.rpow_one epsilon).symm
      _ ≤ epsilon ^ (1 - u) := Real.rpow_le_rpow_of_exponent_ge he heOne (by linarith)
  have nearLeFar : epsilon ^ (1 - u) ≤ epsilon ^ u :=
    Real.rpow_le_rpow_of_exponent_ge he heOne (by linarith)
  have nearLeHalf : epsilon ^ (1 - u) ≤ 1 / 2 := by
    have toSqrt : epsilon ^ (1 - u) ≤ epsilon ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_ge he heOne (by linarith)
    have sqrtNonneg : 0 ≤ epsilon ^ ((1 : ℝ) / 2) := Real.rpow_nonneg he.le _
    have square : (epsilon ^ ((1 : ℝ) / 2)) ^ 2 = epsilon := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul he.le]
      norm_num
    nlinarith
  refine ⟨hL, Real.one_le_rpow hL hCv, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [far_eq]
    exact Real.rpow_nonneg he.le _
  · rw [far_eq]
    exact Real.rpow_le_one he.le heOne hu0
  · rw [near_eq]
    have := Real.rpow_nonneg he.le (1 - u)
    linarith
  · rw [near_eq]
    linarith
  · rw [near_eq, far_eq]
    linarith
  · rw [near_eq]
    have positive : 0 < epsilon ^ (1 - u) + epsilon := by
      have := Real.rpow_nonneg he.le (1 - u)
      linarith
    have lower : Real.log epsilon ≤ Real.log (epsilon ^ (1 - u) + epsilon) :=
      Real.log_le_log he (by have := Real.rpow_nonneg he.le (1 - u); linarith)
    have upper : Real.log (epsilon ^ (1 - u) + epsilon) ≤ 0 :=
      Real.log_nonpos positive.le (by linarith)
    rw [abs_of_nonpos upper, abs_of_neg (by linarith)]
    linarith
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), mul_comm]

/-- One tube at the Definition 9.4 radius `ε^(1-υ) + ε` and speed cap
`|log ε|^Cv`: `C/4 ε^υ |log ε|^K (1 + |(a,b)|)`. -/
theorem chartMass_tube_rate (hd : 2 ≤ d) {gamma : ℝ} (hgamma : 0 ≤ gamma) {Cv : ℝ}
    (hCv : 0 ≤ Cv) {epsilon : ℝ} (he : 0 < epsilon) (heq : epsilon ≤ 1 / 4) (a b : ℝ)
    (v₁ c : Velocity d) :
    let R := |Real.log epsilon| ^ Cv
    let ρ := RawIncidence.nearThreshold d epsilon + epsilon
    let P := ENNReal.ofReal (goodThreePieceConstant d * epsilon ^ RawIncidence.upsilon d *
      |Real.log epsilon| ^ goodThreeLogExponent d Cv) * (1 + volume (Set.Ioo a b))
    chartMass (fullTube R v₁ c ρ) gamma a b ≤ P ∧
      chartMass (normalTube R v₁ c ρ) gamma a b ≤ P ∧
      chartMass (perpTube R v₁ c ρ) gamma a b ≤ P := by
  intro R ρ P
  obtain ⟨hL, hR, -, -, hρ, hρOne, hρFar, hlog, hRd⟩ := epsilon_facts d he heq hCv
  set L := |Real.log epsilon| with hLdef
  obtain ⟨full, normal, perp⟩ :=
    chartMass_tube_le_ofReal hd hgamma a b hR hρ hρOne hL hlog v₁ c
  have absorb : ENNReal.ofReal (15 * sphereReal d * ((ballReal d + 1) * 2 ^ d * R ^ d) * L * ρ) *
      (1 + volume (Set.Ioo a b)) ≤ P := by
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    have hσ := sphereReal_nonneg d
    have hc := ballReal_nonneg d
    have hLpos : 0 < L := by linarith
    have powerSplit : L ^ goodThreeLogExponent d Cv = L ^ ((d : ℝ) * Cv) * L :=
      Real.rpow_add_one hLpos.ne' _
    have farNonneg : 0 ≤ epsilon ^ RawIncidence.upsilon d := Real.rpow_nonneg he.le _
    have powNonneg : 0 ≤ L ^ ((d : ℝ) * Cv) := Real.rpow_nonneg hLpos.le _
    have constant : 30 * sphereReal d * (ballReal d + 1) * 2 ^ d ≤ goodThreePieceConstant d := by
      unfold goodThreePieceConstant
      have twoPow : (30 : ℝ) * 2 ^ d ≤ 2 ^ (2 * d + 5) := by
        have : (2 : ℝ) ^ d ≤ 2 ^ (2 * d) := pow_le_pow_right₀ (by norm_num) (by omega)
        have : (0 : ℝ) ≤ 2 ^ (2 * d) := by positivity
        calc
          (30 : ℝ) * 2 ^ d ≤ 32 * 2 ^ (2 * d) := by linarith
          _ = 2 ^ (2 * d + 5) := by rw [pow_add]; norm_num; ring
      calc
        30 * sphereReal d * (ballReal d + 1) * 2 ^ d =
            ((30 : ℝ) * 2 ^ d) * sphereReal d * (ballReal d + 1) := by ring
        _ ≤ 2 ^ (2 * d + 5) * (sphereReal d + 1) * (ballReal d + 1) := by
          gcongr
          linarith
    rw [hRd, powerSplit]
    have farBound : ρ ≤ 2 * epsilon ^ RawIncidence.upsilon d := by
      simpa only [farThreshold_eq] using hρFar
    calc
      15 * sphereReal d * ((ballReal d + 1) * 2 ^ d * L ^ ((d : ℝ) * Cv)) * L * ρ ≤
          15 * sphereReal d * ((ballReal d + 1) * 2 ^ d * L ^ ((d : ℝ) * Cv)) * L *
            (2 * epsilon ^ RawIncidence.upsilon d) := by
        gcongr
      _ = (30 * sphereReal d * (ballReal d + 1) * 2 ^ d) *
          epsilon ^ RawIncidence.upsilon d * (L ^ ((d : ℝ) * Cv) * L) := by ring
      _ ≤ goodThreePieceConstant d * epsilon ^ RawIncidence.upsilon d *
          (L ^ ((d : ℝ) * Cv) * L) := by
        gcongr
  exact ⟨full.trans absorb, normal.trans absorb, perp.trans absorb⟩

/-- One velocity piece at `δ = ε^υ` and speed cap `|log ε|^Cv`:
`C/4 ε^υ |log ε|^K (b - a)`. -/
theorem chartMass_velocity_rate (hd : 2 ≤ d) {gamma : ℝ} (hgamma : 0 ≤ gamma) {Cv : ℝ}
    (hCv : 0 ≤ Cv) {epsilon : ℝ} (he : 0 < epsilon) (heq : epsilon ≤ 1 / 4) (a b : ℝ)
    (v₁ : Velocity d) :
    let R := |Real.log epsilon| ^ Cv
    let δ := RawIncidence.farThreshold d epsilon
    let P := ENNReal.ofReal (goodThreePieceConstant d * epsilon ^ RawIncidence.upsilon d *
      |Real.log epsilon| ^ goodThreeLogExponent d Cv) * volume (Set.Ioo a b)
    chartMass (normalSlab R v₁ δ) gamma a b ≤ P ∧
      chartMass (perpCylinder R v₁ δ) gamma a b ≤ P := by
  intro R δ P
  obtain ⟨hL, hR, hδ0, hδ1, -, -, -, -, hRd⟩ := epsilon_facts d he heq hCv
  set L := |Real.log epsilon| with hLdef
  have hLpos : 0 < L := by linarith
  have hσ := sphereReal_nonneg d
  have hc := ballReal_nonneg d
  have powerSplit : L ^ goodThreeLogExponent d Cv = L ^ ((d : ℝ) * Cv) * L :=
    Real.rpow_add_one hLpos.ne' _
  have powNonneg : 0 ≤ L ^ ((d : ℝ) * Cv) := Real.rpow_nonneg hLpos.le _
  have powL : L ^ ((d : ℝ) * Cv) ≤ L ^ ((d : ℝ) * Cv) * L :=
    le_mul_of_one_le_right powNonneg hL
  have slabConstant : sphereReal d * 2 ^ d ≤ goodThreePieceConstant d := by
    unfold goodThreePieceConstant
    have : (2 : ℝ) ^ d ≤ 2 ^ (2 * d + 5) := pow_le_pow_right₀ (by norm_num) (by omega)
    have one : (1 : ℝ) ≤ ballReal d + 1 := by linarith
    calc
      sphereReal d * 2 ^ d ≤ (sphereReal d + 1) * 2 ^ (2 * d + 5) := by gcongr; linarith
      _ = (sphereReal d + 1) * 2 ^ (2 * d + 5) * 1 := (mul_one _).symm
      _ ≤ (sphereReal d + 1) * 2 ^ (2 * d + 5) * (ballReal d + 1) := by gcongr
      _ = _ := by ring
  have cylConstant : sphereReal d * 2 ^ (2 * d) ≤ goodThreePieceConstant d := by
    unfold goodThreePieceConstant
    have : (2 : ℝ) ^ (2 * d) ≤ 2 ^ (2 * d + 5) := pow_le_pow_right₀ (by norm_num) (by omega)
    have one : (1 : ℝ) ≤ ballReal d + 1 := by linarith
    calc
      sphereReal d * 2 ^ (2 * d) ≤ (sphereReal d + 1) * 2 ^ (2 * d + 5) := by gcongr; linarith
      _ = (sphereReal d + 1) * 2 ^ (2 * d + 5) * 1 := (mul_one _).symm
      _ ≤ (sphereReal d + 1) * 2 ^ (2 * d + 5) * (ballReal d + 1) := by gcongr
      _ = _ := by ring
  have farNonneg : 0 ≤ epsilon ^ RawIncidence.upsilon d := Real.rpow_nonneg he.le _
  have pieceNonneg := goodThreePieceConstant_nonneg d
  constructor
  · refine (chartMass_normalSlab_le_ofReal (by omega) hgamma a b hR hδ0 v₁).trans ?_
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    rw [hRd, powerSplit, farThreshold_eq]
    calc
      sphereReal d * 2 ^ d * L ^ ((d : ℝ) * Cv) * epsilon ^ RawIncidence.upsilon d ≤
          goodThreePieceConstant d * (L ^ ((d : ℝ) * Cv) * L) *
            epsilon ^ RawIncidence.upsilon d := by
        gcongr
      _ = _ := by ring
  · refine (chartMass_perpCylinder_le_ofReal hd hgamma a b hR hδ0 (by linarith) v₁).trans ?_
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    rw [hRd, powerSplit, farThreshold_eq]
    calc
      sphereReal d * 2 ^ (2 * d) * L ^ ((d : ℝ) * Cv) * epsilon ^ RawIncidence.upsilon d ≤
          goodThreePieceConstant d * (L ^ ((d : ℝ) * Cv) * L) *
            epsilon ^ RawIncidence.upsilon d := by
        gcongr
      _ = _ := by ring

private theorem four_pieces (d : ℕ) (Cv epsilon : ℝ) (he : 0 < epsilon) (F : ℝ≥0∞) :
    ENNReal.ofReal (goodThreeConstant d * epsilon ^ RawIncidence.upsilon d *
        |Real.log epsilon| ^ goodThreeLogExponent d Cv) * F =
      4 * (ENNReal.ofReal (goodThreePieceConstant d * epsilon ^ RawIncidence.upsilon d *
        |Real.log epsilon| ^ goodThreeLogExponent d Cv) * F) := by
  have hx : 0 ≤ goodThreePieceConstant d * epsilon ^ RawIncidence.upsilon d *
      |Real.log epsilon| ^ goodThreeLogExponent d Cv :=
    mul_nonneg (mul_nonneg (goodThreePieceConstant_nonneg d) (Real.rpow_nonneg he.le _))
      (Real.rpow_nonneg (abs_nonneg _) _)
  have split : goodThreeConstant d * epsilon ^ RawIncidence.upsilon d *
      |Real.log epsilon| ^ goodThreeLogExponent d Cv =
      4 * (goodThreePieceConstant d * epsilon ^ RawIncidence.upsilon d *
        |Real.log epsilon| ^ goodThreeLogExponent d Cv) := by
    unfold goodThreeConstant
    ring
  rw [split, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_assoc]

private theorem two_le_four (Y : ℝ≥0∞) : Y + Y ≤ 4 * Y := by
  rw [← two_mul]
  exact mul_le_mul' (by norm_num) le_rfl

private theorem three_le_four (Y : ℝ≥0∞) : Y + (Y + Y) ≤ 4 * Y := by
  have : Y + (Y + Y) = 3 * Y := by ring
  rw [this]
  exact mul_le_mul' (by norm_num) le_rfl

private theorem one_le_four (Y : ℝ≥0∞) : Y ≤ 4 * Y :=
  le_mul_of_one_le_left zero_le (by norm_num)

/-- **C atom, end-pair velocity branch** (Definition 9.4(3a)(ii)--(iii),
`|v_ei - v_ej| ≤ ε^υ`; Proposition 9.2(1), (9.21)): the gain uses the
clock window only through `(b - a)`. -/
theorem chartMass_cVelocityEvent_window_rate (hd : 2 ≤ d) {gamma : ℝ} (hgamma : 0 ≤ gamma)
    {Cv : ℝ} (hCv : 0 ≤ Cv) {epsilon : ℝ} (he : 0 < epsilon) (heq : epsilon ≤ 1 / 4)
    (a b : ℝ) (v₁ : Velocity d) :
    chartMass (cVelocityEvent (|Real.log epsilon| ^ Cv) v₁
        (RawIncidence.farThreshold d epsilon)) gamma a b ≤
      ENNReal.ofReal (goodThreeConstant d * epsilon ^ RawIncidence.upsilon d *
        |Real.log epsilon| ^ goodThreeLogExponent d Cv) * volume (Set.Ioo a b) := by
  obtain ⟨slab, cylinder⟩ := chartMass_velocity_rate hd hgamma hCv he heq a b v₁
  rw [four_pieces d Cv epsilon he]
  exact (chartMass_union_le (measurableSet_normalSlab _ v₁ _) gamma a b).trans
    ((add_le_add slab cylinder).trans (two_le_four _))

/-- The same velocity branch in the uniform rate form. -/
theorem chartMass_cVelocityEvent_rate (hd : 2 ≤ d) {gamma : ℝ} (hgamma : 0 ≤ gamma)
    {Cv : ℝ} (hCv : 0 ≤ Cv) {epsilon : ℝ} (he : 0 < epsilon) (heq : epsilon ≤ 1 / 4)
    (a b : ℝ) (v₁ : Velocity d) :
    chartMass (cVelocityEvent (|Real.log epsilon| ^ Cv) v₁
        (RawIncidence.farThreshold d epsilon)) gamma a b ≤ goodThreeRate d Cv epsilon a b :=
  (chartMass_cVelocityEvent_window_rate hd hgamma hCv he heq a b v₁).trans
    (mul_le_mul' le_rfl le_add_self)

/-- **C atom, end-pair position branch** (Definition 9.4(3a)(ii),
`|x_ei - x_ej| ≤ ε^(1-υ)`, radius enlarged by the contact shift `ε`). -/
theorem chartMass_cPositionPairEvent_rate (hd : 2 ≤ d) {gamma : ℝ} (hgamma : 0 ≤ gamma)
    {Cv : ℝ} (hCv : 0 ≤ Cv) {epsilon : ℝ} (he : 0 < epsilon) (heq : epsilon ≤ 1 / 4)
    (a b : ℝ) (v₁ : Velocity d) :
    chartMass (cPositionPairEvent (|Real.log epsilon| ^ Cv) v₁
        (RawIncidence.nearThreshold d epsilon + epsilon)) gamma a b ≤
      goodThreeRate d Cv epsilon a b := by
  obtain ⟨-, normal, perp⟩ := chartMass_tube_rate hd hgamma hCv he heq a b v₁ 0
  unfold goodThreeRate
  rw [four_pieces d Cv epsilon he]
  exact (chartMass_union_le (measurableSet_normalTube _ v₁ 0 _) gamma a b).trans
    ((add_le_add normal perp).trans (two_le_four _))

/-- **C atom, external position branch** (Definition 9.4(3a)(i),
`|x_e - x_e'| ≤ ε^(1-υ)` with `x_e'` external, `c = x₁ - x_e'`). -/
theorem chartMass_cExternalEvent_rate (hd : 2 ≤ d) {gamma : ℝ} (hgamma : 0 ≤ gamma)
    {Cv : ℝ} (hCv : 0 ≤ Cv) {epsilon : ℝ} (he : 0 < epsilon) (heq : epsilon ≤ 1 / 4)
    (a b : ℝ) (v₁ c : Velocity d) :
    chartMass (cExternalEvent (|Real.log epsilon| ^ Cv) v₁ c
        (RawIncidence.nearThreshold d epsilon + epsilon)) gamma a b ≤
      goodThreeRate d Cv epsilon a b := by
  obtain ⟨full, normal, perp⟩ := chartMass_tube_rate hd hgamma hCv he heq a b v₁ c
  unfold goodThreeRate
  rw [four_pieces d Cv epsilon he]
  refine (chartMass_union_le (measurableSet_fullTube _ v₁ c _) gamma a b).trans ?_
  refine (add_le_add full
    ((chartMass_union_le (measurableSet_normalTube _ v₁ c _) gamma a b).trans
      (add_le_add normal perp))).trans ?_
  exact three_le_four _

/-- **O atom, non-serial end-pair velocity branch**. -/
theorem chartMass_oVelocityEvent_window_rate (hd : 2 ≤ d) {gamma : ℝ} (hgamma : 0 ≤ gamma)
    {Cv : ℝ} (hCv : 0 ≤ Cv) {epsilon : ℝ} (he : 0 < epsilon) (heq : epsilon ≤ 1 / 4)
    (a b : ℝ) (v₁ : Velocity d) :
    chartMass (oVelocityEvent (|Real.log epsilon| ^ Cv) v₁
        (RawIncidence.farThreshold d epsilon)) gamma a b ≤
      ENNReal.ofReal (goodThreeConstant d * epsilon ^ RawIncidence.upsilon d *
        |Real.log epsilon| ^ goodThreeLogExponent d Cv) * volume (Set.Ioo a b) := by
  obtain ⟨slab, -⟩ := chartMass_velocity_rate hd hgamma hCv he heq a b v₁
  rw [four_pieces d Cv epsilon he]
  exact slab.trans (one_le_four _)

theorem chartMass_oVelocityEvent_rate (hd : 2 ≤ d) {gamma : ℝ} (hgamma : 0 ≤ gamma)
    {Cv : ℝ} (hCv : 0 ≤ Cv) {epsilon : ℝ} (he : 0 < epsilon) (heq : epsilon ≤ 1 / 4)
    (a b : ℝ) (v₁ : Velocity d) :
    chartMass (oVelocityEvent (|Real.log epsilon| ^ Cv) v₁
        (RawIncidence.farThreshold d epsilon)) gamma a b ≤ goodThreeRate d Cv epsilon a b :=
  (chartMass_oVelocityEvent_window_rate hd hgamma hCv he heq a b v₁).trans
    (mul_le_mul' le_rfl le_add_self)

/-- **O atom, non-serial end-pair position branch**. -/
theorem chartMass_oPositionPairEvent_rate (hd : 2 ≤ d) {gamma : ℝ} (hgamma : 0 ≤ gamma)
    {Cv : ℝ} (hCv : 0 ≤ Cv) {epsilon : ℝ} (he : 0 < epsilon) (heq : epsilon ≤ 1 / 4)
    (a b : ℝ) (v₁ : Velocity d) :
    chartMass (oPositionPairEvent (|Real.log epsilon| ^ Cv) v₁
        (RawIncidence.nearThreshold d epsilon + epsilon)) gamma a b ≤
      goodThreeRate d Cv epsilon a b := by
  obtain ⟨full, -, -⟩ := chartMass_tube_rate hd hgamma hCv he heq a b v₁ 0
  unfold goodThreeRate
  rw [four_pieces d Cv epsilon he]
  exact full.trans (one_le_four _)

/-- **O atom, external position branch** (end not serial with the fixed end). -/
theorem chartMass_oExternalEvent_rate (hd : 2 ≤ d) {gamma : ℝ} (hgamma : 0 ≤ gamma)
    {Cv : ℝ} (hCv : 0 ≤ Cv) {epsilon : ℝ} (he : 0 < epsilon) (heq : epsilon ≤ 1 / 4)
    (a b : ℝ) (v₁ c : Velocity d) :
    chartMass (oExternalEvent (|Real.log epsilon| ^ Cv) v₁ c
        (RawIncidence.nearThreshold d epsilon + epsilon)) gamma a b ≤
      goodThreeRate d Cv epsilon a b := by
  obtain ⟨full, -, -⟩ := chartMass_tube_rate hd hgamma hCv he heq a b v₁ c
  unfold goodThreeRate
  rw [four_pieces d Cv epsilon he]
  exact full.trans (one_le_four _)

/-! ## The initial-link branches -/

-- copy of `initialLinkDistanceFactor_le_near_add_far` in Section92ActualIsolatedGoodEventMass
-- (worktree boltzmann-cc-33b-core, not on main)
private theorem initialLinkDistanceFactor_le_near_add_far
    (convention : InitialLinkBoundaryConvention) (d : ℕ) {epsilon : ℝ} (he : 0 < epsilon)
    (heOne : epsilon ≤ 1) (separation : ℝ) :
    initialLinkDistanceFactor convention d epsilon separation ≤
      (Set.Iic (RawIncidence.nearThreshold d epsilon)).indicator 1 separation +
        RawIncidence.farThreshold d epsilon := by
  have farNonnegative : 0 ≤ RawIncidence.farThreshold d epsilon :=
    (initialLinkFarFactor_pos he).le
  have epsilonNear : epsilon ≤ RawIncidence.nearThreshold d epsilon := by
    rw [nearThreshold_eq]
    calc epsilon = epsilon ^ (1 : ℝ) := (Real.rpow_one epsilon).symm
      _ ≤ epsilon ^ (1 - RawIncidence.upsilon d) :=
        Real.rpow_le_rpow_of_exponent_ge he heOne (by linarith [RawIncidence.upsilon_pos d])
  have indicatorNonnegative :
      0 ≤ (Set.Iic (RawIncidence.nearThreshold d epsilon)).indicator (1 : ℝ → ℝ)
        separation :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) separation
  have nearValue (close : separation ≤ epsilon) :
      (Set.Iic (RawIncidence.nearThreshold d epsilon)).indicator (1 : ℝ → ℝ) separation = 1 :=
    Set.indicator_of_mem (show separation ∈ Set.Iic (RawIncidence.nearThreshold d epsilon) from
      close.trans epsilonNear) 1
  unfold initialLinkDistanceFactor
  split_ifs with below above
  · rw [nearValue below.le]
    linarith
  · exact le_add_of_nonneg_left indicatorNonnegative
  · have equal : separation = epsilon := le_antisymm (not_lt.mp above) (not_lt.mp below)
    cases convention
    · rw [nearValue equal.le]
      dsimp only
      linarith
    · exact le_add_of_nonneg_left indicatorNonnegative

/-- **Initial-link branches** `(e, e') ∈ L`, `(ei, ej) ∈ L` of Definition 9.4(3a):
the factor (3.9) of the link is at most the near indicator plus `ε^υ`, in the
extended-real form used by the fold integrands. The near part is the
position event (the link's bottom ends share the positions of `e`, `e'` on
regular-contact states); the far part is `ε^υ` times the normal step. -/
theorem initialLinkFactor_ofReal_le_near_add_far
    (convention : InitialLinkBoundaryConvention) (d : ℕ) {epsilon : ℝ} (he : 0 < epsilon)
    (heOne : epsilon ≤ 1) (separation : ℝ) :
    ENNReal.ofReal (initialLinkDistanceFactor convention d epsilon separation) ≤
      (Set.Iic (RawIncidence.nearThreshold d epsilon)).indicator 1 separation +
        ENNReal.ofReal (RawIncidence.farThreshold d epsilon) := by
  have real := initialLinkDistanceFactor_le_near_add_far convention d he heOne separation
  have indicator : ENNReal.ofReal
      ((Set.Iic (RawIncidence.nearThreshold d epsilon)).indicator (1 : ℝ → ℝ) separation) =
      (Set.Iic (RawIncidence.nearThreshold d epsilon)).indicator (1 : ℝ → ℝ≥0∞)
        separation := by
    by_cases member : separation ∈ Set.Iic (RawIncidence.nearThreshold d epsilon)
    · rw [Set.indicator_of_mem member, Set.indicator_of_mem member, Pi.one_apply, Pi.one_apply,
        ENNReal.ofReal_one]
    · rw [Set.indicator_of_notMem member, Set.indicator_of_notMem member, ENNReal.ofReal_zero]
  calc
    ENNReal.ofReal (initialLinkDistanceFactor convention d epsilon separation) ≤
        ENNReal.ofReal ((Set.Iic (RawIncidence.nearThreshold d epsilon)).indicator 1 separation +
          RawIncidence.farThreshold d epsilon) := ENNReal.ofReal_le_ofReal real
    _ ≤ _ := by
      rw [← indicator]
      exact ENNReal.ofReal_add_le

end

end Boltzmann.Estimates.Section92ActualGoodThreeEventVolume

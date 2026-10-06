module

public import Boltzmann.Molecule.Definition93OriginalCrossBottomNativeCoefficient
public import Boltzmann.Molecule.Definition93CrossBottomIncidenceProfileMeasurable
public import Boltzmann.HardSphere.NativePerpendicularBallVolume
public import Boltzmann.HardSphere.NativePerpendicularSphereProfile
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Window-general native cross-bottom profile gain


Locked arXiv:2408.07818v3, Proposition 9.3(2), printed pages 80--81,
(9.35)--(9.40). This extracts the analytic part of the existing original
Case 2 density estimate for the SAME complete two-contact test. The two
real clock windows are arbitrary sets; their actual Lebesgue masses stay
in the conclusion. The literal native height profile, real first-velocity
exponent and inverse clock-gap power are unchanged.

The explicit support premise is only on the actual nonzero native-fiber
test. It records the two windows, clock gap, first velocity gap, half-zeta
lower bound, perpendicular cutoff and scalar cutoff. Applications must
derive it from their original test; no source or conditional-fiber law
is asserted here. In particular, reflected original windows can be used
without replacing them by positive-time windows.

No measurability of Q or the windows, finite B or window mass, or sign
condition on R is assumed. Zero inner profiles are treated before scalar
absorption, so infinite ENNReal tests and constants are retained. Native
perpendicular sphere measure includes the genuine dimension-two S0.
Only the ordinary real time-volume diagonal is removed by AE congruence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.WindowedCrossBottomDensityGain

open Classical MeasureTheory FixedTopContactSurface SlotZeroOutputJoint
open OpposedCCCrossBottomResidual HardSphere.ActualOutputNormal
open HardSphere.NativeSphereExactHeightLaw HardSphere.NativePerpendicularBallVolume
open HardSphere.NativePerpendicularSphereProfile
open scoped ENNReal

noncomputable section

private theorem lintegral_le_const_mul_of_support
    {X : Type*} [MeasurableSpace X] (mu : Measure X)
    (event : Set X) (f : X → ℝ≥0∞) (c : ℝ≥0∞)
    (bound : ∀ x, f x ≤ c) (support : ∀ x, f x ≠ 0 → x ∈ event) :
    (∫⁻ x, f x ∂mu) ≤ c * mu event := by
  have contained : Function.support f ⊆ event := fun x hx => support x hx
  calc
    _ = ∫⁻ x in event, f x ∂mu :=
      (setLIntegral_eq_of_support_subset contained).symm
    _ ≤ ∫⁻ _x in event, c ∂mu := lintegral_mono bound
    _ = _ := setLIntegral_const event c

private theorem exists_nonzero_of_lintegral_ne_zero
    {X : Type*} [MeasurableSpace X] (mu : Measure X)
    (f : X → ℝ≥0∞) (nonzero : (∫⁻ x, f x ∂mu) ≠ 0) :
    ∃ x, f x ≠ 0 := by
  by_contra! zero
  exact nonzero (by simp only [zero, lintegral_zero])

private theorem lintegral_three_le_of_support
    (f : ℝ → ℝ → ℝ → ℝ≥0∞) (A : ℝ≥0∞)
    (windowF windowG windowAlpha : Set ℝ)
    (bound : ∀ t s a, f t s a ≤ A)
    (support : ∀ t s a, f t s a ≠ 0 →
      t ∈ windowF ∧ s ∈ windowG ∧ a ∈ windowAlpha) :
    (∫⁻ t : ℝ, ∫⁻ s : ℝ, ∫⁻ a : ℝ, f t s a) ≤
      ((A * volume windowAlpha) * volume windowG) * volume windowF := by
  have alphaBound (t s : ℝ) : (∫⁻ a : ℝ, f t s a) ≤ A * volume windowAlpha :=
    lintegral_le_const_mul_of_support volume windowAlpha (f t s) A (bound t s)
      (fun a nonzero => (support t s a nonzero).2.2)
  have alphaSupport (t s : ℝ) (nonzero : (∫⁻ a : ℝ, f t s a) ≠ 0) :
      t ∈ windowF ∧ s ∈ windowG := by
    obtain ⟨a, witness⟩ := exists_nonzero_of_lintegral_ne_zero volume (f t s) nonzero
    exact ⟨(support t s a witness).1, (support t s a witness).2.1⟩
  have secondBound (t : ℝ) : (∫⁻ s : ℝ, ∫⁻ a : ℝ, f t s a) ≤
      (A * volume windowAlpha) * volume windowG :=
    lintegral_le_const_mul_of_support volume windowG (fun s => ∫⁻ a : ℝ, f t s a)
      (A * volume windowAlpha) (alphaBound t)
      (fun s nonzero => (alphaSupport t s nonzero).2)
  have firstSupport (t : ℝ) (nonzero : (∫⁻ s : ℝ, ∫⁻ a : ℝ, f t s a) ≠ 0) :
      t ∈ windowF := by
    obtain ⟨s, witness⟩ := exists_nonzero_of_lintegral_ne_zero volume
      (fun s => ∫⁻ a : ℝ, f t s a) nonzero
    exact (alphaSupport t s witness).1
  exact lintegral_le_const_mul_of_support volume windowF
    (fun t => ∫⁻ s : ℝ, ∫⁻ a : ℝ, f t s a)
    ((A * volume windowAlpha) * volume windowG) secondBound firstSupport

set_option maxHeartbeats 800000 in
/-- The literal native Case 2 profile obeys the power gain with arbitrary
clock windows and their exact masses, for every boundary pair. -/
theorem native_boundary_profile_le_power
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ 1 / 64)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / (6 * (d : ℝ)))
    (R : ℝ) (B : ℝ≥0∞) (windowF windowG : Set ℝ)
    (omega0 : HardSphere.CollisionNormal d) (z1 z7 : PhasePoint d)
    (Q : ContactJoint d × ContactJoint d → ℝ≥0∞)
    (bound : ∀ pair, Q pair ≤ B)
    (support : ∀ t s a : ℝ, t ≠ s →
      let zeta := z7.1 - z1.1 + t • (z7.2 - z1.2)
      epsilon < ‖zeta‖ →
      ∀ theta : Metric.sphere
          (0 : (Submodule.span ℝ {(outputNormal omega0 0 zeta : Velocity d)})ᗮ) 1,
      let eta := heightChart (outputNormal omega0 0 zeta) (epsilon / ‖zeta‖) theta
      let sigma := (t - s)⁻¹ • (epsilon • (eta : Velocity d) - zeta)
      let jointG := forwardJoint epsilon z7 s eta
        (z7.2 + a • (eta : Velocity d) + sigma)
      let shared := jointG.2.2.1
      ∀ w : (Submodule.span ℝ {(outputNormal omega0 z1.2 shared.2 : Velocity d)})ᗮ,
      Q (outputJoint epsilon z1 t (outputNormal omega0 z1.2 shared.2)
        (shared.2 + (w : Velocity d)) shared.2, jointG) ≠ 0 →
      t ∈ windowF ∧ s ∈ windowG ∧ epsilon ^ upsilon ≤ |t - s| ∧
      epsilon ^ upsilon ≤ ‖shared.2 - z1.2‖ ∧
      (1 / 2 : ℝ) * epsilon ^ (2 * upsilon) ≤ ‖zeta‖ ∧
      ‖w‖ ≤ 2 * R ∧ |a| ≤ 2 * R) :
    let H := fun p : ((PhasePoint d × PhasePoint d) × (ℝ × ℝ)) × ℝ =>
      let z1 := p.1.1.1
      let z7 := p.1.1.2
      let timeF := p.1.2.1
      let timeG := p.1.2.2
      let alpha := p.2
      let zeta := z7.1 - z1.1 + timeF • (z7.2 - z1.2)
      if epsilon < ‖zeta‖ then
        (ENNReal.ofReal (|timeF - timeG| ^ (d - 1)))⁻¹ *
          (ENNReal.ofReal (max alpha 0) *
            (ENNReal.ofReal (‖zeta‖⁻¹) *
              ENNReal.ofReal ((1 - (epsilon / ‖zeta‖) ^ 2) ^ (((d : ℝ) - 3) / 2)) *
                ∫⁻ theta : Metric.sphere
                    (0 : (Submodule.span ℝ
                      {(outputNormal omega0 0 zeta : Velocity d)})ᗮ) 1,
                  let eta := heightChart (outputNormal omega0 0 zeta)
                    (epsilon / ‖zeta‖) theta
                  let sigma := (timeF - timeG)⁻¹ •
                    (epsilon • (eta : Velocity d) - zeta)
                  let jointG := forwardJoint epsilon z7 timeG eta
                    (z7.2 + alpha • (eta : Velocity d) + sigma)
                  let shared := jointG.2.2.1
                  (ENNReal.ofReal (‖shared.2 - z1.2‖ ^ (-((d : ℝ) - 2))) *
                    ∫⁻ w : (Submodule.span ℝ
                        {(outputNormal omega0 z1.2 shared.2 : Velocity d)})ᗮ,
                      Q (outputJoint epsilon z1 timeF
                        (outputNormal omega0 z1.2 shared.2)
                        (shared.2 + (w : Velocity d)) shared.2, jointG))
                  ∂((volume : Measure (Submodule.span ℝ
                    {(outputNormal omega0 0 zeta : Velocity d)})ᗮ).toSphere)))
      else 0
    let V := (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ)
      (Metric.closedBall 0 (2 * R))
    let S := (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ).toSphere Set.univ
    ENNReal.ofReal (epsilon ^ (d - 1)) *
      (∫⁻ t : ℝ, ∫⁻ s : ℝ, ∫⁻ a : ℝ, H (((z1, z7), (t, s)), a)) ≤
      ENNReal.ofReal (epsilon ^ upsilon) * B * V * S *
        ENNReal.ofReal (2 * R) ^ 2 * volume windowF * volume windowG := by
  let zeta (t : ℝ) := z7.1 - z1.1 + t • (z7.2 - z1.2)
  let normal (t : ℝ) := outputNormal omega0 0 (zeta t)
  let K (t : ℝ) := (Submodule.span ℝ {(normal t : Velocity d)})ᗮ
  let Theta (t : ℝ) := Metric.sphere (0 : K t) 1
  let sphereMeasure (t : ℝ) : Measure (Theta t) := (volume : Measure (K t)).toSphere
  let eta (t : ℝ) (theta : Theta t) := heightChart (normal t) (epsilon / ‖zeta t‖) theta
  let sigma (t s : ℝ) (theta : Theta t) :=
    (t - s)⁻¹ • (epsilon • (eta t theta : Velocity d) - zeta t)
  let jointG (t s a : ℝ) (theta : Theta t) :=
    forwardJoint epsilon z7 s (eta t theta)
      (z7.2 + a • (eta t theta : Velocity d) + sigma t s theta)
  let shared (t s a : ℝ) (theta : Theta t) := (jointG t s a theta).2.2.1
  let firstNormal (t s a : ℝ) (theta : Theta t) :=
    outputNormal omega0 z1.2 (shared t s a theta).2
  let KF (t s a : ℝ) (theta : Theta t) :=
    (Submodule.span ℝ {(firstNormal t s a theta : Velocity d)})ᗮ
  let test (t s a : ℝ) (theta : Theta t) (w : KF t s a theta) :=
    Q (outputJoint epsilon z1 t (firstNormal t s a theta)
      ((shared t s a theta).2 + (w : Velocity d)) (shared t s a theta).2,
      jointG t s a theta)
  let H (t s a : ℝ) (theta : Theta t) := ∫⁻ w : KF t s a theta, test t s a theta w
  let firstWeight (t s a : ℝ) (theta : Theta t) :=
    ENNReal.ofReal (‖(shared t s a theta).2 - z1.2‖ ^ (-((d : ℝ) - 2)))
  let weighted (t s a : ℝ) (theta : Theta t) := firstWeight t s a theta * H t s a theta
  let gap (t s : ℝ) := (ENNReal.ofReal (|t - s| ^ (d - 1)))⁻¹
  let height (t : ℝ) := ENNReal.ofReal (‖zeta t‖⁻¹) *
    ENNReal.ofReal ((1 - (epsilon / ‖zeta t‖) ^ 2) ^ (((d : ℝ) - 3) / 2))
  let flux (a : ℝ) := ENNReal.ofReal (max a 0)
  let densityAt (t s a : ℝ) := if epsilon < ‖zeta t‖ then
    gap t s * (flux a * (height t * ∫⁻ theta, weighted t s a theta ∂sphereMeasure t)) else 0
  let c := ENNReal.ofReal (epsilon ^ (d - 1))
  let g := ENNReal.ofReal (epsilon ^ upsilon)
  let V := (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ)
    (Metric.closedBall 0 (2 * R))
  let S := (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ).toSphere Set.univ
  let cleanAt (t s a : ℝ) := if t = s then 0 else c * densityAt t s a
  have supported (t s a : ℝ) (clockDifferent : t ≠ s) (radial : epsilon < ‖zeta t‖)
      (theta : Theta t) (w : KF t s a theta) (nonzero : test t s a theta w ≠ 0) :
      t ∈ windowF ∧ s ∈ windowG ∧ epsilon ^ upsilon ≤ |t - s| ∧
      epsilon ^ upsilon ≤ ‖(shared t s a theta).2 - z1.2‖ ∧
      (1 / 2 : ℝ) * epsilon ^ (2 * upsilon) ≤ ‖zeta t‖ ∧
      ‖w‖ ≤ 2 * R ∧ |a| ≤ 2 * R := by
    exact support t s a clockDifferent radial theta w nonzero
  have sphereMass (t : ℝ) : sphereMeasure t Set.univ = S := by
    have same := (measurePreserving_perpendicularSphereReflection omega0 (normal t)).measure_preimage
      (s := Set.univ) MeasurableSet.univ.nullMeasurableSet
    simpa only [Set.preimage_univ] using same.symm
  have innerBound (t s a : ℝ) (clockDifferent : t ≠ s) (radial : epsilon < ‖zeta t‖)
      (theta : Theta t) : H t s a theta ≤ B * V := by
    have ballVolume : (volume : Measure (KF t s a theta)) (Metric.closedBall 0 (2 * R)) = V :=
      volume_closedBall_eq_reference omega0 (firstNormal t s a theta) (2 * R)
    have bounded := lintegral_le_const_mul_of_support volume
      (Metric.closedBall (0 : KF t s a theta) (2 * R)) (test t s a theta) B
      (fun w => bound _) (by
        intro w nonzero
        simpa only [Metric.mem_closedBall, dist_zero_right] using
          (supported t s a clockDifferent radial theta w nonzero).2.2.2.2.2.1)
    simpa only [H, ballVolume] using bounded
  have thetaBound (t s a : ℝ) (clockDifferent : t ≠ s) (radial : epsilon < ‖zeta t‖)
      (theta : Theta t) :
      (c * (gap t s * height t)) * weighted t s a theta ≤ g * B * V := by
    by_cases zero : H t s a theta = 0
    · simp only [weighted, zero, mul_zero]
      exact bot_le
    · obtain ⟨w, witness⟩ := exists_nonzero_of_lintegral_ne_zero volume
        (test t s a theta) zero
      have original := supported t s a clockDifferent radial theta w witness
      have coefficient := OriginalCrossBottomNativeCoefficient.native_coefficient_le_power
        hd he hsmall upsilon hupsilon t s z1.2 (shared t s a theta).2 (zeta t)
        original.2.2.1 original.2.2.2.1 original.2.2.2.2.1
      have bounded := mul_le_mul' coefficient (innerBound t s a clockDifferent radial theta)
      simpa only [c, g, gap, height, firstWeight, weighted, mul_assoc] using bounded
  have sphereBound (t s a : ℝ) (clockDifferent : t ≠ s) (radial : epsilon < ‖zeta t‖) :
      (c * (gap t s * height t)) * (∫⁻ theta, weighted t s a theta ∂sphereMeasure t) ≤
        (g * B * V) * S := by
    calc
      _ ≤ ∫⁻ theta, (c * (gap t s * height t)) * weighted t s a theta ∂sphereMeasure t :=
        lintegral_const_mul_le _ _
      _ ≤ ∫⁻ _theta, g * B * V ∂sphereMeasure t :=
        lintegral_mono (thetaBound t s a clockDifferent radial)
      _ = _ := by rw [lintegral_const, sphereMass]
  have profileSupport (t s a : ℝ) (clockDifferent : t ≠ s) (radial : epsilon < ‖zeta t‖)
      (nonzero : c * densityAt t s a ≠ 0) :
      t ∈ windowF ∧ s ∈ windowG ∧ a ∈ Set.Icc 0 (2 * R) ∧ |a| ≤ 2 * R := by
    have sphereNonzero : (∫⁻ theta, weighted t s a theta ∂sphereMeasure t) ≠ 0 := by
      intro zero
      exact nonzero (by simp only [densityAt, ite_eq_left radial, zero, mul_zero])
    obtain ⟨theta, thetaNonzero⟩ := exists_nonzero_of_lintegral_ne_zero (sphereMeasure t)
      (weighted t s a) sphereNonzero
    have innerNonzero : H t s a theta ≠ 0 := by
      intro zero
      exact thetaNonzero (by simp only [weighted, zero, mul_zero])
    obtain ⟨w, witness⟩ := exists_nonzero_of_lintegral_ne_zero volume
      (test t s a theta) innerNonzero
    have original := supported t s a clockDifferent radial theta w witness
    have scalar : |a| ≤ 2 * R := original.2.2.2.2.2.2
    have positive : 0 ≤ a := by
      by_contra notPositive
      have negative : a ≤ 0 := (lt_of_not_ge notPositive).le
      exact nonzero (by
        simp only [densityAt, ite_eq_left radial, flux, max_eq_right negative,
          ENNReal.ofReal_zero, zero_mul, mul_zero])
    exact ⟨original.1, original.2.1, ⟨positive, (le_abs_self a).trans scalar⟩, scalar⟩
  have pointwise (t s a : ℝ) : cleanAt t s a ≤ g * B * V * S * ENNReal.ofReal (2 * R) := by
    by_cases clockSame : t = s
    · simp only [cleanAt, ite_eq_left clockSame]
      exact bot_le
    by_cases radial : epsilon < ‖zeta t‖
    · by_cases zero : c * densityAt t s a = 0
      · simp only [cleanAt, ite_eq_right clockSame, zero]
        exact bot_le
      · have scalar := (profileSupport t s a clockSame radial zero).2.2.2
        have fluxBound : flux a ≤ ENNReal.ofReal (2 * R) :=
          ENNReal.ofReal_le_ofReal ((max_le (le_abs_self a) (abs_nonneg a)).trans scalar)
        simp only [cleanAt, ite_eq_right clockSame]
        calc
          _ = flux a * ((c * (gap t s * height t)) *
              (∫⁻ theta, weighted t s a theta ∂sphereMeasure t)) := by
            simp only [densityAt, ite_eq_left radial]
            ac_rfl
          _ ≤ ENNReal.ofReal (2 * R) * ((g * B * V) * S) :=
            mul_le_mul' fluxBound (sphereBound t s a clockSame radial)
          _ = _ := by ac_rfl
    · simp only [cleanAt, ite_eq_right clockSame, densityAt, ite_eq_right radial, mul_zero]
      exact bot_le
  have clockAlphaSupport (t s a : ℝ) (nonzero : cleanAt t s a ≠ 0) :
      t ∈ windowF ∧ s ∈ windowG ∧ a ∈ Set.Icc 0 (2 * R) := by
    by_cases clockSame : t = s
    · exact False.elim (nonzero (by simp only [cleanAt, ite_eq_left clockSame]))
    by_cases radial : epsilon < ‖zeta t‖
    · have original := profileSupport t s a clockSame radial (by
        simpa only [cleanAt, ite_eq_right clockSame] using nonzero)
      exact ⟨original.1, original.2.1, original.2.2.1⟩
    · exact False.elim (nonzero (by
        simp only [cleanAt, ite_eq_right clockSame, densityAt, ite_eq_right radial, mul_zero]))
  have alphaVolume : volume (Set.Icc (0 : ℝ) (2 * R)) = ENNReal.ofReal (2 * R) := by
    rw [Real.volume_Icc, sub_zero]
  have cFinite : c ≠ ∞ := ENNReal.ofReal_ne_top
  change c * (∫⁻ t : ℝ, ∫⁻ s : ℝ, ∫⁻ a : ℝ, densityAt t s a) ≤
    g * B * V * S * ENNReal.ofReal (2 * R) ^ 2 * volume windowF * volume windowG
  calc
    _ = ∫⁻ t : ℝ, ∫⁻ s : ℝ, ∫⁻ a : ℝ, c * densityAt t s a := by
      symm
      calc
        _ = ∫⁻ t : ℝ, ∫⁻ s : ℝ, c * (∫⁻ a : ℝ, densityAt t s a) := by
          apply lintegral_congr
          intro t
          apply lintegral_congr
          intro s
          exact lintegral_const_mul' c _ cFinite
        _ = ∫⁻ t : ℝ, c * (∫⁻ s : ℝ, ∫⁻ a : ℝ, densityAt t s a) := by
          apply lintegral_congr
          intro t
          exact lintegral_const_mul' c _ cFinite
        _ = _ := lintegral_const_mul' c _ cFinite
    _ = ∫⁻ t : ℝ, ∫⁻ s : ℝ, ∫⁻ a : ℝ, cleanAt t s a := by
      apply lintegral_congr
      intro t
      apply lintegral_congr_ae
      filter_upwards [(volume : Measure ℝ).ae_ne t] with s clockDifferent
      apply lintegral_congr
      intro a
      simp only [cleanAt, ite_eq_right clockDifferent.symm]
    _ ≤ (((g * B * V * S * ENNReal.ofReal (2 * R)) *
        volume (Set.Icc (0 : ℝ) (2 * R))) * volume windowG) * volume windowF :=
      lintegral_three_le_of_support cleanAt _ windowF windowG (Set.Icc 0 (2 * R))
        pointwise clockAlphaSupport
    _ = _ := by
      rw [alphaVolume]
      simp only [pow_two]
      ac_rfl

end

end Boltzmann.Molecule.WindowedCrossBottomDensityGain

module

public import Boltzmann.Molecule.Definition93OriginalCrossBottomActualSupport
public import Boltzmann.Molecule.Definition93OriginalCrossBottomNativeCoefficient
public import Boltzmann.Molecule.Definition93OriginalCrossBottomNativeBoundaryProfile
public import Boltzmann.HardSphere.NativePerpendicularBallVolume
public import Boltzmann.HardSphere.NativePerpendicularSphereProfile

/-!
# Actual original Case 2 native boundary density gain


Locked arXiv:2408.07818v3, Proposition 9.3(2), printed pages 78--81,
(9.23) and (9.38)--(9.40). The density is the existing unnormalized
original F.top0/G.bottom1 density, with both native radius factors.
The inverse radius factor cancels exactly one of them. The SAME decoded
nonzero Q supplies the original windows, both gaps, zeta separation,
native perpendicular cutoff, and the actual alpha bound.

The theta integral retains its genuine native perpendicular unit-sphere
measure, including the dimension-two zero-sphere. Reflection transports
its mass with coefficient one. Positive alpha flux restricts the scalar
integral to [0,2R]; each original signed time window has length tau.
Only the ordinary time-volume diagonal is discarded by AE congruence.

Arbitrary ENNReal B and infinite profiles are allowed. A zero inner
profile is handled before scalar absorption. No measurability of Q,
finite B, supplied transformed support, density/source law, L1 or
physical conditional-fiber assertion is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalCrossBottomNativeDensityGain

open Classical MeasureTheory FixedTopContactSurface SlotZeroOutputJoint
open OriginalCrossBottomNativeBoundaryProfile OpposedCCJointPairSource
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
/-- The literal normalized original Case 2 density has the epsilon gain,
with the exact native perpendicular-ball and perpendicular-sphere masses.
The bound holds for every original fixed tuple and arbitrary ENNReal B. -/
theorem normalized_nativeBoundaryDensity_le_power
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 0 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon) (hsmall : epsilon ≤ 1 / 64)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / (6 * (d : ℝ)))
    (tau : PositiveLayerWidth) (R : ℝ) (B : ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (bound : ∀ originalState, Q originalState ≤ B)
    (support : ∀ originalState, Q originalState ≠ 0 →
      (∀ edge : data.incidence.Edge, ‖(originalState.1 edge).2‖ ≤ R) ∧
      originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
      epsilon ^ upsilon ≤ |originalState.2 F - originalState.2 G| ∧
      (∀ (atom : data.incidence.Atom) (edge edge' : data.incidence.Edge),
        edge ≠ edge' →
        (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge) →
        (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge') →
        epsilon ^ upsilon ≤ ‖(originalState.1 edge).2 - (originalState.1 edge').2‖))
    (omega0 : HardSphere.CollisionNormal d)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence) :
    let V := (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ)
      (Metric.closedBall 0 (2 * R))
    let S := (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ).toSphere Set.univ
    (ENNReal.ofReal (epsilon ^ (d - 1)))⁻¹ *
      nativeBoundaryDensity data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond fixed_shape noEmpty schedule epsilon omega0 Q fixed ≤
      ENNReal.ofReal (epsilon ^ upsilon) * B * V * S *
        ENNReal.ofReal (2 * R) ^ 2 * ENNReal.ofReal (tau.1 : ℝ) ^ 2 := by
  let chart := IncomingOMixedFixedPairVolume.fixedPairChart
    data wellFormed F G presentations fixed_shape d
  let z1 := (chart fixed).1
  let z7 := (chart fixed).2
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
    Q (terminalPairDecoder data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty schedule
      (outputJoint epsilon z1 t (firstNormal t s a theta)
        ((shared t s a theta).2 + (w : Velocity d)) (shared t s a theta).2,
        jointG t s a theta))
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
  let windowF := Set.Icc ((((data.layers.atomLayer F).1 : ℝ) - 1) * (tau.1 : ℝ))
    (((data.layers.atomLayer F).1 : ℝ) * (tau.1 : ℝ))
  let windowG := Set.Icc ((((data.layers.atomLayer G).1 : ℝ) - 1) * (tau.1 : ℝ))
    (((data.layers.atomLayer G).1 : ℝ) * (tau.1 : ℝ))
  let cleanAt (t s a : ℝ) := if t = s then 0 else c * densityAt t s a
  have supported (t s a : ℝ) (clockDifferent : t ≠ s) (radial : epsilon < ‖zeta t‖)
      (theta : Theta t) (w : KF t s a theta) (nonzero : test t s a theta w ≠ 0) :
      t ∈ windowF ∧ s ∈ windowG ∧ epsilon ^ upsilon ≤ |t - s| ∧
      epsilon ^ upsilon ≤ ‖(shared t s a theta).2 - z1.2‖ ∧
      (1 / 2 : ℝ) * epsilon ^ (2 * upsilon) ≤ ‖zeta t‖ ∧
      ‖w‖ ≤ 2 * R ∧ |a| ≤ 2 * R := by
    have original :=
      OriginalCrossBottomActualSupport.original_support_implies_native_windows_gaps_and_coordinate_bounds
        data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
        firstBond secondBond fixed_shape noEmpty schedule he upsilon tau R Q support
        t s z1 z7 omega0 omega0 clockDifferent radial theta a w nonzero
    rcases original with ⟨wF, wG, clockGap, firstGap, _, perpendicular, scalar, _, half, _⟩
    refine ⟨wF, wG, clockGap, ?_, ?_, perpendicular, scalar⟩
    · calc
        epsilon ^ upsilon ≤ ‖z1.2 - (shared t s a theta).2‖ := firstGap
        _ = ‖(shared t s a theta).2 - z1.2‖ := norm_sub_rev _ _
    · calc
        (1 / 2 : ℝ) * epsilon ^ (2 * upsilon) = epsilon ^ (2 * upsilon) / 2 := by ring
        _ ≤ ‖zeta t‖ := half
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
  have windowVolumeF : volume windowF = ENNReal.ofReal (tau.1 : ℝ) := by
    rw [Real.volume_Icc]
    congr 1
    ring
  have windowVolumeG : volume windowG = ENNReal.ofReal (tau.1 : ℝ) := by
    rw [Real.volume_Icc]
    congr 1
    ring
  have alphaVolume : volume (Set.Icc (0 : ℝ) (2 * R)) = ENNReal.ofReal (2 * R) := by
    rw [Real.volume_Icc, sub_zero]
  have cNonzero : c ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos he (d - 1))).ne'
  have cFinite : c ≠ ∞ := ENNReal.ofReal_ne_top
  change c⁻¹ * (c * c * ∫⁻ t : ℝ, ∫⁻ s : ℝ, ∫⁻ a : ℝ, densityAt t s a) ≤
    g * B * V * S * ENNReal.ofReal (2 * R) ^ 2 * ENNReal.ofReal (tau.1 : ℝ) ^ 2
  calc
    _ = c * (∫⁻ t : ℝ, ∫⁻ s : ℝ, ∫⁻ a : ℝ, densityAt t s a) := by
      rw [mul_assoc c c _, ENNReal.inv_mul_cancel_left cNonzero cFinite]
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
      rw [alphaVolume, windowVolumeG, windowVolumeF]
      simp only [pow_two, mul_assoc]

end

end Boltzmann.Molecule.OriginalCrossBottomNativeDensityGain

module

public import Boltzmann.Molecule.Definition93OpposedCCActualSupportReadback
public import Boltzmann.HardSphere.NativePerpendicularBallVolume
public import Boltzmann.Molecule.Definition93OpposedCCNativeWeightAbsorption
public import Boltzmann.Molecule.Definition93OpposedCCNativeBoundaryProfile
public import Boltzmann.Molecule.Definition93OpposedCCNormalization

/-!
# The actual opposed C/C native boundary density gain



Locked arXiv:2408.07818v3, P9.3(2), Case 1, printed pages 79--80,
(9.30)--(9.34). The original fixed labels are F.top0/G.bottom0.
The exact native density retains the complete original decoded test,
both signed clocks, the inverse time-gap Jacobian and both intrinsic
perpendicular profiles. Its original normalization cancels one surface
radius factor, and the three original support gaps absorb the remaining
literal coefficient.

Every support conclusion comes from the SAME nonzero decoded Q. The
two native perpendicular balls have radius 2R and normal-independent
volume; the two original layer windows each have length tau, including
layer zero. The zero-profile case is handled before the inverse gap, so
the clock diagonal, arbitrary ENNReal bounds and zero-volume cutoffs are
retained without division or finite-profile assumptions.

This is a pointwise estimate of the existing actual native density. No
source law, transformed support, measurability, L1, finite B or physical
conditional-fiber premise is supplied. The already-proved C/C source
identification is not replaced by an assumed density identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OpposedCCActualNativeDensityGain

open Classical MeasureTheory OpposedCCNativeBoundaryProfile
open OpposedCCJointPairSource SlotZeroOutputJoint SerialOutputBoundaryChart
open HardSphere.ActualOutputNormal HardSphere.NativePerpendicularBallVolume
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

/-- The original normalized native boundary density has the literal
Case 1 epsilon gain, for every original fixed tuple and arbitrary
nonnegative test bound, including infinity. -/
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
        edge = (presentations G).bottomEdgeAtSlot 0)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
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
    let V : ℝ≥0∞ :=
      (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ)
        (Metric.closedBall 0 (2 * R))
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
      nativeBoundaryDensity data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond fixed_shape noEmpty schedule
        epsilon omega0 Q fixed ≤
      ENNReal.ofReal (epsilon ^ upsilon) * B * V ^ 2 *
        ENNReal.ofReal (tau.1 : ℝ) ^ 2 := by
  let reversedShape := fun edge => (fixed_shape edge).trans or_comm
  let chart := (OrientedOriginalFixedPairVolume.fixedPairChart
    data wellFormed G F presentations 0 reversedShape d).trans
      (MeasurableEquiv.prodComm :
        (PhasePoint d × PhasePoint d) ≃ᵐ (PhasePoint d × PhasePoint d))
  let anchor := (chart fixed).1
  let boundary := (chart fixed).2
  let yF (timeF timeG : ℝ) :=
    recoverFirstOutput timeF timeG anchor boundary.2 boundary.1
  let normalF (timeF timeG : ℝ) := outputNormal omega0 anchor.2 (yF timeF timeG)
  let normalG (timeF timeG : ℝ) := outputNormal omega0 (yF timeF timeG) boundary.2
  let KF (timeF timeG : ℝ) : Submodule ℝ (Velocity d) :=
    (Submodule.span ℝ {(normalF timeF timeG : Velocity d)})ᗮ
  let KG (timeF timeG : ℝ) : Submodule ℝ (Velocity d) :=
    (Submodule.span ℝ {(normalG timeF timeG : Velocity d)})ᗮ
  let test (timeF timeG : ℝ) (wF : KF timeF timeG) (wG : KG timeF timeG) :=
    let jointF := outputJoint epsilon anchor timeF (normalF timeF timeG)
      (yF timeF timeG + (wF : Velocity d)) (yF timeF timeG)
    Q (terminalPairDecoder data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty schedule
      (jointF, outputJoint epsilon jointF.2.1.1 timeG (normalG timeF timeG)
        (boundary.2 + (wG : Velocity d)) boundary.2))
  let H (timeF timeG : ℝ) : ℝ≥0∞ :=
    ∫⁻ wF : KF timeF timeG, ∫⁻ wG : KG timeF timeG, test timeF timeG wF wG
  let densityAt (timeF timeG : ℝ) : ℝ≥0∞ :=
    (ENNReal.ofReal (|timeG - timeF| ^ d))⁻¹ *
      (ENNReal.ofReal (‖yF timeF timeG - anchor.2‖ ^ (-((d : ℝ) - 2))) *
        ENNReal.ofReal (‖boundary.2 - yF timeF timeG‖ ^ (-((d : ℝ) - 2))) *
          H timeF timeG)
  let c : ℝ≥0∞ := ENNReal.ofReal (epsilon ^ (d - 1))
  let g : ℝ≥0∞ := ENNReal.ofReal (epsilon ^ upsilon)
  let V : ℝ≥0∞ :=
    (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ)
      (Metric.closedBall 0 (2 * R))
  let windowF := Set.Icc ((((data.layers.atomLayer F).1 : ℝ) - 1) * (tau.1 : ℝ))
    (((data.layers.atomLayer F).1 : ℝ) * (tau.1 : ℝ))
  let windowG := Set.Icc ((((data.layers.atomLayer G).1 : ℝ) - 1) * (tau.1 : ℝ))
    (((data.layers.atomLayer G).1 : ℝ) * (tau.1 : ℝ))
  have supported (timeF timeG : ℝ) (wF : KF timeF timeG) (wG : KG timeF timeG)
      (nonzero : test timeF timeG wF wG ≠ 0) :
      timeF ∈ windowF ∧ timeG ∈ windowG ∧
      epsilon ^ upsilon ≤ |timeG - timeF| ∧
      epsilon ^ upsilon ≤ ‖yF timeF timeG - anchor.2‖ ∧
      epsilon ^ upsilon ≤ ‖boundary.2 - yF timeF timeG‖ ∧
      ‖wF‖ ≤ 2 * R ∧ ‖wG‖ ≤ 2 * R := by
    have original :=
      OpposedCCActualSupportReadback.original_support_implies_native_windows_gaps_and_perpendicular_bounds
        data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
        firstBond secondBond fixed_shape noEmpty schedule he upsilon tau R Q support
        timeF timeG anchor boundary omega0 wF wG nonzero
    exact ⟨original.1, original.2.1, original.2.2.1,
      by simpa only [norm_sub_rev] using original.2.2.2.2.1,
      original.2.2.2.1, original.2.2.2.2.2.1, original.2.2.2.2.2.2.1⟩
  have profile_bound (timeF timeG : ℝ) : H timeF timeG ≤ B * V ^ 2 := by
    have volumeF : (volume : Measure (KF timeF timeG))
        (Metric.closedBall 0 (2 * R)) = V :=
      volume_closedBall_eq_reference omega0 (normalF timeF timeG) (2 * R)
    have volumeG : (volume : Measure (KG timeF timeG))
        (Metric.closedBall 0 (2 * R)) = V :=
      volume_closedBall_eq_reference omega0 (normalG timeF timeG) (2 * R)
    have inner_bound (wF : KF timeF timeG) :
        (∫⁻ wG : KG timeF timeG, test timeF timeG wF wG) ≤ B * V := by
      have bounded := lintegral_le_const_mul_of_support volume
        (Metric.closedBall (0 : KG timeF timeG) (2 * R))
        (test timeF timeG wF) B (fun wG => bound _) (by
          intro wG nonzero
          simpa only [Metric.mem_closedBall, dist_zero_right] using
            (supported timeF timeG wF wG nonzero).2.2.2.2.2.2)
      simpa only [volumeG] using bounded
    have outer_support (wF : KF timeF timeG)
        (nonzero : (∫⁻ wG : KG timeF timeG, test timeF timeG wF wG) ≠ 0) :
        wF ∈ Metric.closedBall 0 (2 * R) := by
      obtain ⟨wG, witness⟩ := exists_nonzero_of_lintegral_ne_zero volume
        (test timeF timeG wF) nonzero
      simpa only [Metric.mem_closedBall, dist_zero_right] using
        (supported timeF timeG wF wG witness).2.2.2.2.2.1
    have bounded := lintegral_le_const_mul_of_support volume
      (Metric.closedBall (0 : KF timeF timeG) (2 * R))
      (fun wF => ∫⁻ wG : KG timeF timeG, test timeF timeG wF wG)
      (B * V) inner_bound outer_support
    simpa only [H, volumeF, pow_two, mul_assoc] using bounded
  have profile_support (timeF timeG : ℝ) (nonzero : H timeF timeG ≠ 0) :
      timeF ∈ windowF ∧ timeG ∈ windowG ∧
      epsilon ^ upsilon ≤ |timeG - timeF| ∧
      epsilon ^ upsilon ≤ ‖yF timeF timeG - anchor.2‖ ∧
      epsilon ^ upsilon ≤ ‖boundary.2 - yF timeF timeG‖ := by
    obtain ⟨wF, firstNonzero⟩ := exists_nonzero_of_lintegral_ne_zero volume
      (fun wF : KF timeF timeG => ∫⁻ wG : KG timeF timeG, test timeF timeG wF wG) nonzero
    obtain ⟨wG, witness⟩ := exists_nonzero_of_lintegral_ne_zero volume
      (test timeF timeG wF) firstNonzero
    have original := supported timeF timeG wF wG witness
    exact ⟨original.1, original.2.1, original.2.2.1,
      original.2.2.2.1, original.2.2.2.2.1⟩
  have pointwise (timeF timeG : ℝ) : c * densityAt timeF timeG ≤ g * B * V ^ 2 := by
    by_cases zero : H timeF timeG = 0
    · simp only [densityAt, zero, mul_zero]
      exact bot_le
    · have original := profile_support timeF timeG zero
      have coefficient := OpposedCCNativeWeightAbsorption.native_coefficient_le_power
        hd he heOne upsilon hupsilon timeF timeG anchor.2 boundary.2 (yF timeF timeG)
        original.2.2.1 original.2.2.2.1 original.2.2.2.2
      have bounded := mul_le_mul' coefficient (profile_bound timeF timeG)
      simpa only [densityAt, c, g, mul_assoc] using bounded
  have clock_support (timeF timeG : ℝ) (nonzero : c * densityAt timeF timeG ≠ 0) :
      timeF ∈ windowF ∧ timeG ∈ windowG := by
    have profileNonzero : H timeF timeG ≠ 0 := by
      intro zero
      exact nonzero (by simp only [densityAt, zero, mul_zero])
    have original := profile_support timeF timeG profileNonzero
    exact ⟨original.1, original.2.1⟩
  have inner_clock_bound (timeF : ℝ) :
      (∫⁻ timeG : ℝ, c * densityAt timeF timeG) ≤
        (g * B * V ^ 2) * volume windowG :=
    lintegral_le_const_mul_of_support volume windowG
      (fun timeG => c * densityAt timeF timeG) (g * B * V ^ 2)
      (pointwise timeF) (fun timeG nonzero => (clock_support timeF timeG nonzero).2)
  have outer_clock_support (timeF : ℝ)
      (nonzero : (∫⁻ timeG : ℝ, c * densityAt timeF timeG) ≠ 0) :
      timeF ∈ windowF := by
    obtain ⟨timeG, witness⟩ := exists_nonzero_of_lintegral_ne_zero volume
      (fun timeG => c * densityAt timeF timeG) nonzero
    exact (clock_support timeF timeG witness).1
  have volumeF : volume windowF = ENNReal.ofReal (tau.1 : ℝ) := by
    rw [Real.volume_Icc]
    congr 1
    ring
  have volumeG : volume windowG = ENNReal.ofReal (tau.1 : ℝ) := by
    rw [Real.volume_Icc]
    congr 1
    ring
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
    (c * c * ∫⁻ timeF : ℝ, ∫⁻ timeG : ℝ, densityAt timeF timeG) ≤
      g * B * V ^ 2 * ENNReal.ofReal (tau.1 : ℝ) ^ 2
  calc
    _ = c * (∫⁻ timeF : ℝ, ∫⁻ timeG : ℝ, densityAt timeF timeG) :=
      OpposedCCNormalization.associatedEpsilonFactor_mul_two_surface_factors
        d data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
        fixed_shape noEmpty he _
    _ = ∫⁻ timeF : ℝ, ∫⁻ timeG : ℝ, c * densityAt timeF timeG := by
      symm
      calc
        _ = ∫⁻ timeF : ℝ, c * (∫⁻ timeG : ℝ, densityAt timeF timeG) := by
          apply lintegral_congr
          intro timeF
          exact lintegral_const_mul' c _ ENNReal.ofReal_ne_top
        _ = _ := lintegral_const_mul' c _ ENNReal.ofReal_ne_top
    _ ≤ ((g * B * V ^ 2) * volume windowG) * volume windowF :=
      lintegral_le_const_mul_of_support volume windowF
        (fun timeF => ∫⁻ timeG : ℝ, c * densityAt timeF timeG)
        ((g * B * V ^ 2) * volume windowG) inner_clock_bound outer_clock_support
    _ = _ := by rw [volumeF, volumeG]; simp only [pow_two, mul_assoc]

end

end Boltzmann.Molecule.OpposedCCActualNativeDensityGain

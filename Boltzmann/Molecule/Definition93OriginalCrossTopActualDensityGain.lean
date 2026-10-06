module

public import Boltzmann.Molecule.Definition93OriginalCrossTopReflectedSupport
public import Boltzmann.Molecule.Definition93WindowedCrossBottomDensityGain
public import Boltzmann.Molecule.Definition93CrossBottomIncidenceProfileMeasurable
public import Boltzmann.Molecule.Definition93IncomingOMixedNormalization

/-!
# The original reflected Case 2 native boundary density gain


Locked arXiv:2408.07818v3, Proposition 9.3(2), printed79--81,
(9.23) and (9.35)--(9.40). The ordered boundary pair remains the
ORIGINAL F.top0/G.bottom1. The native serial profile is evaluated at
the velocity-reversed exchanged pair, and both complete joints are
reversed inside the actual original terminal decoder. Both unnormalized
radius factors are retained in the density definition.

The SAME original Q supplies all cutoffs, including the original domain
at F=-timeG and G=-timeF. The two reflected original layer windows have
exact volume tau. Original incidence normalization cancels exactly one
radius factor. Arbitrary ENNReal bounds and infinite profiles are allowed;
no measurable-test premise is needed for the pointwise gain. Measurability
is separately derived when Q is measurable. No source/marginal/RN equality,
positive reflected-domain substitution or physical fixed-fiber law is
assumed or asserted by this module.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalCrossTopActualDensityGain

open MeasureTheory FixedTopContactSurface FixedTopSlotSurface SlotZeroOutputJoint
open CollisionJointReversal TwoContactJointReversal OpposedCCJointPairSource
open OpposedCCCrossBottomResidual HardSphere.ActualOutputNormal
open HardSphere.NativeSphereExactHeightLaw
open RawIncidence.Definition73AtomBranchPresentation
open scoped ENNReal

noncomputable section

variable {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
  (F G : data.incidence.Atom) (different : F ≠ G)
  (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
  (presentations swapped : data.incidence.Definition73AtomBranchPresentationFamily)
  (bond : data.incidence.Edge)
  (bondForm : data.incidence.edgeForm bond = .bond)
  (uniqueBond : ∀ edge : data.incidence.Edge,
    data.incidence.edgeForm edge = .bond → edge = bond)
  (swappedSecondBond : (swapped G).topEdgeAtSlot 0 = bond)
  (fixed_shape : ∀ edge : data.incidence.Edge,
    edge ∈ data.incidence.fixedEndEdges ↔
      edge = (presentations F).topEdgeAtSlot 0 ∨
      edge = (presentations G).bottomEdgeAtSlot 1)
  (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
  (schedule : data.incidence.Definition73AtomLinearization)

/-- The actual reflected profile on the ORIGINAL ordered fixed pair.
The exchanged velocity-reversed coordinates occur only inside the profile;
the input pair itself still labels original F.top0 and G.bottom1. -/
def orderedBoundaryDensity (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (boundaryPair : PhasePoint d × PhasePoint d) : ℝ≥0∞ :=
  let z1 : PhasePoint d := (boundaryPair.2.1, -boundaryPair.2.2)
  let z7 : PhasePoint d := (boundaryPair.1.1, -boundaryPair.1.2)
  ENNReal.ofReal (epsilon ^ (d - 1)) * ENNReal.ofReal (epsilon ^ (d - 1)) *
    ∫⁻ timeF : ℝ, ∫⁻ timeG : ℝ, ∫⁻ alpha : ℝ,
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
                      let jointF := outputJoint epsilon z1 timeF
                        (outputNormal omega0 z1.2 shared.2)
                        (shared.2 + (w : Velocity d)) shared.2
                      Q (terminalPairDecoder data wellFormed F G different exhaustive
                        swapped bond bondForm uniqueBond swappedSecondBond noEmpty schedule
                        (reverseSwapJoint jointG, orientJoint 0 (reverseSwapJoint jointF))))
                  ∂((volume : Measure (Submodule.span ℝ
                    {(outputNormal omega0 0 zeta : Velocity d)})ᗮ).toSphere)))
      else 0

/-- The SAME reflected density on the actual original ALL-fixed carrier,
using the unchanged F.top0/G.bottom1 chart. -/
def nativeBoundaryDensity (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence) : ℝ≥0∞ :=
  let chart := IncomingOMixedFixedPairVolume.fixedPairChart
    data wellFormed F G presentations fixed_shape d
  orderedBoundaryDensity data wellFormed F G different exhaustive swapped bond
    bondForm uniqueBond swappedSecondBond noEmpty schedule epsilon omega0 Q (chart fixed)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
/-- Native profile measurability follows from the actual full-joint decoder,
joint reversal, three clock/flux integrations and the original fixed chart. -/
theorem measurable_boundary_densities (epsilon : ℝ)
    (omega0 : HardSphere.CollisionNormal d)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    Measurable (orderedBoundaryDensity data wellFormed F G different exhaustive swapped
      bond bondForm uniqueBond swappedSecondBond noEmpty schedule epsilon omega0 Q) ∧
    Measurable (nativeBoundaryDensity data wellFormed F G different exhaustive
      presentations swapped bond bondForm uniqueBond swappedSecondBond fixed_shape noEmpty
      schedule epsilon omega0 Q) := by
  have decoder := hQ.comp (measurable_terminalPairDecoder data wellFormed F G different
    exhaustive swapped bond bondForm uniqueBond swappedSecondBond noEmpty schedule)
  have reversal : Measurable (fun joints : ContactJoint d × ContactJoint d =>
      (reverseSwapJoint joints.2, orientJoint 0 (reverseSwapJoint joints.1))) := by
    unfold reverseSwapJoint orientJoint reversePair
    simp only [ite_true]
    fun_prop
  have decodedTest := decoder.comp reversal
  have profile := CrossBottomIncidenceProfileMeasurable.measurable_boundary_incidence_profile
    epsilon omega0 decodedTest
  have integratedAlpha := profile.lintegral_prod_right' (ν := (volume : Measure ℝ))
  have clockOrder : Measurable
      (fun p : ((PhasePoint d × PhasePoint d) × ℝ) × ℝ =>
        (p.1.1, (p.1.2, p.2))) := by fun_prop
  have orderedProfile := integratedAlpha.comp clockOrder
  have integratedSecond := orderedProfile.lintegral_prod_right' (ν := (volume : Measure ℝ))
  have integratedFirst := integratedSecond.lintegral_prod_right' (ν := (volume : Measure ℝ))
  have boundaryReversal : Measurable (fun pair : PhasePoint d × PhasePoint d =>
      ((pair.2.1, -pair.2.2), (pair.1.1, -pair.1.2))) := by fun_prop
  have boundaryProfile := integratedFirst.comp boundaryReversal
  have scaled := boundaryProfile.const_mul
    (ENNReal.ofReal (epsilon ^ (d - 1)) * ENNReal.ofReal (epsilon ^ (d - 1)))
  have orderedMeasurable : Measurable
      (orderedBoundaryDensity data wellFormed F G different exhaustive swapped
        bond bondForm uniqueBond swappedSecondBond noEmpty schedule epsilon omega0 Q) := scaled
  let chart := IncomingOMixedFixedPairVolume.fixedPairChart
    data wellFormed F G presentations fixed_shape d
  exact ⟨orderedMeasurable, orderedMeasurable.comp chart.measurable⟩

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
/-- The original associated prefactor times the reflected native density
has the exact Case 2 power gain, from SAME original-Q support alone. -/
theorem normalized_nativeBoundaryDensity_le_power
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 1 = bond)
    (sameFirst : swapped F = presentations F)
    (exchanged : SimultaneouslySwapped (presentations G) (swapped G))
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
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
      nativeBoundaryDensity data wellFormed F G different exhaustive presentations swapped
        bond bondForm uniqueBond swappedSecondBond fixed_shape noEmpty schedule
        epsilon omega0 Q fixed ≤
      ENNReal.ofReal (epsilon ^ upsilon) * B * V * S *
        ENNReal.ofReal (2 * R) ^ 2 * ENNReal.ofReal (tau.1 : ℝ) ^ 2 := by
  let chart := IncomingOMixedFixedPairVolume.fixedPairChart
    data wellFormed F G presentations fixed_shape d
  let pair := chart fixed
  let z1 : PhasePoint d := (pair.2.1, -pair.2.2)
  let z7 : PhasePoint d := (pair.1.1, -pair.1.2)
  let windowF := Set.Icc (-definition75AtomLayerUpperTime data.layers tau G)
    (-definition75AtomLayerLowerTime data.layers tau G)
  let windowG := Set.Icc (-definition75AtomLayerUpperTime data.layers tau F)
    (-definition75AtomLayerLowerTime data.layers tau F)
  let tested : ContactJoint d × ContactJoint d → ℝ≥0∞ := fun joints =>
    Q (terminalPairDecoder data wellFormed F G different exhaustive swapped
      bond bondForm uniqueBond swappedSecondBond noEmpty schedule
      (reverseSwapJoint joints.2, orientJoint 0 (reverseSwapJoint joints.1)))
  have bounded := WindowedCrossBottomDensityGain.native_boundary_profile_le_power
    hd he hsmall upsilon hupsilon R B windowF windowG omega0 z1 z7 tested
    (fun _joints => bound _) (by
      intro t s a clockDifferent
      dsimp only
      intro radial theta w nonzero
      have original :=
        OriginalCrossTopReflectedSupport.original_support_implies_reflected_windows_gaps_and_coordinate_bounds
          data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
          firstBond secondBond fixed_shape noEmpty schedule swapped sameFirst exchanged
          swappedSecondBond he upsilon tau R Q support t s z1 z7 omega0 omega0
          clockDifferent radial theta a w nonzero
      rcases original with ⟨firstWindow, secondWindow, clockGap, firstGap, _,
        perpendicular, scalar, _, half, _⟩
      refine ⟨firstWindow, secondWindow, clockGap, ?_, ?_, perpendicular, scalar⟩
      · calc
          epsilon ^ upsilon ≤ _ := firstGap
          _ = _ := norm_sub_rev _ _
      · calc
          (1 / 2 : ℝ) * epsilon ^ (2 * upsilon) = epsilon ^ (2 * upsilon) / 2 := by ring
          _ ≤ _ := half)
  have windowVolumeF : volume windowF = ENNReal.ofReal (tau.1 : ℝ) := by
    rw [Real.volume_Icc]
    congr 1
    dsimp only [definition75AtomLayerLowerTime, definition75AtomLayerUpperTime]
    ring
  have windowVolumeG : volume windowG = ENNReal.ofReal (tau.1 : ℝ) := by
    rw [Real.volume_Icc]
    congr 1
    dsimp only [definition75AtomLayerLowerTime, definition75AtomLayerUpperTime]
    ring
  have normalization := IncomingOMixedNormalization.associatedEpsilonFactor_eq_inv_pow
    d data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    fixed_shape noEmpty epsilon
  let c : ℝ≥0∞ := ENNReal.ofReal (epsilon ^ (d - 1))
  have cNonzero : c ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos he (d - 1))).ne'
  have cFinite : c ≠ ∞ := ENNReal.ofReal_ne_top
  rw [normalization, ENNReal.ofReal_inv_of_pos (pow_pos he (d - 1))]
  unfold nativeBoundaryDensity orderedBoundaryDensity
  change c⁻¹ * ((c * c) * _) ≤ _
  rw [mul_assoc c c _, ENNReal.inv_mul_cancel_left cNonzero cFinite]
  simpa only [windowVolumeF, windowVolumeG, pow_two, mul_assoc] using bounded

end

end Boltzmann.Molecule.OriginalCrossTopActualDensityGain

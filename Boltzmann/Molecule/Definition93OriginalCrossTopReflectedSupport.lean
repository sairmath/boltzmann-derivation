module

public import Boltzmann.Molecule.Definition93CrossTopReflectedReadbacks
public import Boltzmann.Molecule.Definition93ActualCrossBottomIncidenceFiber
public import Boltzmann.Molecule.Definition93ActualCrossBottomZetaSeparation
public import Boltzmann.Molecule.Definition93OriginalTwoTopReflectedWindows

/-!
# SAME original cross-top support on the reflected native incidence fiber


Locked Proposition9.3(2), printed79--81, (9.23) and (9.35)--(9.40).
The standard00 incidence coordinates feed the original bond11 decoder
through the actual two-contact reversal. Support concerns only the SAME
complete original Q. Its clocks are F=-timeG and G=-timeF. Thus timeF
lies in the reflected ORIGINAL G layer window and timeG in the reflected
ORIGINAL F window, each of exact native length tau. No positive-D or
global graph reflection is assumed.

The four original pair readbacks transfer the original distinct-edge
gaps and all-edge speed bound. The native incidence fiber itself proves
the first residual vanishes. Existing exact zeta separation then gives
the strong and printed bounds. The intrinsic perpendicular coordinate
and actual alpha flux are bounded by the original partner velocities.

Only different clocks and the actual strict radial branch are supplied.
There is no transformed support, contact/AE, source-law, finiteness,
conditional-fiber or gain premise. Arbitrary signed clocks, real upsilon
and real R are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalCrossTopReflectedSupport

open MeasureTheory FixedTopContactSurface FixedTopSlotSurface SlotZeroOutputJoint
open OpposedCCCrossBottomResidual OpposedCCJointPairSource TwoContactJointReversal
open CollisionJointReversal RawIncidence.Definition73AtomBranchPresentation
open HardSphere.ActualOutputNormal HardSphere.NativeSphereExactHeightLaw
open scoped ENNReal InnerProductSpace

noncomputable section

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
/-- Original support gives the reflected layer windows, actual native
gaps and coordinate bounds, without replacing the original time domain. -/
theorem original_support_implies_reflected_windows_gaps_and_coordinate_bounds
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 1 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (swapped : data.incidence.Definition73AtomBranchPresentationFamily)
    (sameFirst : swapped F = presentations F)
    (exchanged : SimultaneouslySwapped (presentations G) (swapped G))
    (swappedSecondBond : (swapped G).topEdgeAtSlot 0 = bond)
    {epsilon : ℝ} (he : 0 < epsilon) (upsilon : ℝ)
    (tau : PositiveLayerWidth) (R : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (support : ∀ originalState, Q originalState ≠ 0 →
      (∀ edge : data.incidence.Edge, ‖(originalState.1 edge).2‖ ≤ R) ∧
      originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
      epsilon ^ upsilon ≤ |originalState.2 F - originalState.2 G| ∧
      (∀ (atom : data.incidence.Atom) (edge edge' : data.incidence.Edge),
        edge ≠ edge' →
        (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge) →
        (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge') →
        epsilon ^ upsilon ≤ ‖(originalState.1 edge).2 - (originalState.1 edge').2‖))
    (timeF timeG : ℝ) (z1 z7 : PhasePoint d)
    (n0 omega0 : HardSphere.CollisionNormal d)
    (clockDifferent : timeF ≠ timeG)
    (hz : epsilon < ‖z7.1 - z1.1 + timeF • (z7.2 - z1.2)‖)
    (theta : Metric.sphere
      (0 : (Submodule.span ℝ {(outputNormal n0 0
        (z7.1 - z1.1 + timeF • (z7.2 - z1.2)) : Velocity d)})ᗮ) 1)
    (alpha : ℝ) :
    let chart := IncomingOMixedFixedPairVolume.fixedPairChart
      data wellFormed F G presentations fixed_shape d
    let windowF := Set.Icc (-definition75AtomLayerUpperTime data.layers tau G)
      (-definition75AtomLayerLowerTime data.layers tau G)
    let windowG := Set.Icc (-definition75AtomLayerUpperTime data.layers tau F)
      (-definition75AtomLayerLowerTime data.layers tau F)
    let zeta := z7.1 - z1.1 + timeF • (z7.2 - z1.2)
    let eta := heightChart (outputNormal n0 0 zeta) (epsilon / ‖zeta‖) theta
    let sigma := (timeF - timeG)⁻¹ • (epsilon • (eta : Velocity d) - zeta)
    let v6 := z7.2 + alpha • (eta : Velocity d) + sigma
    let jointG := forwardJoint epsilon z7 timeG eta v6
    let shared := jointG.2.2.1
    ∀ w : (Submodule.span ℝ {(outputNormal omega0 z1.2 shared.2 : Velocity d)})ᗮ,
    let jointF := outputJoint epsilon z1 timeF
      (outputNormal omega0 z1.2 shared.2) (shared.2 + (w : Velocity d)) shared.2
    let state := terminalPairDecoder data wellFormed F G different exhaustive swapped
      bond bondForm uniqueBond swappedSecondBond noEmpty schedule
      (reverseSwapJoint jointG, orientJoint 0 (reverseSwapJoint jointF))
    Q state ≠ 0 →
      timeF ∈ windowF ∧ timeG ∈ windowG ∧
      epsilon ^ upsilon ≤ |timeF - timeG| ∧
      epsilon ^ upsilon ≤ ‖z1.2 - shared.2‖ ∧
      epsilon ^ upsilon ≤ ‖z7.2 - shared.2‖ ∧
      ‖w‖ ≤ 2 * R ∧ |alpha| ≤ 2 * R ∧
      epsilon ^ (2 * upsilon) ≤ ‖zeta‖ ∧
      epsilon ^ (2 * upsilon) / 2 ≤ ‖zeta‖ ∧ zeta ≠ 0 ∧
      definition73RestrictFixedPhase d data.incidence state.1 =
        chart.symm ((z7.1, -z7.2), (z1.1, -z1.2)) ∧
      state.2 F = -timeG ∧ state.2 G = -timeF ∧
      (fun atom => if atom = F then -timeG else -timeF) ∈
        definition73RealAssociatedTimeDomain data.layers tau ∧
      MeasurableSet windowF ∧ MeasurableSet windowG ∧
      volume windowF = ENNReal.ofReal (tau.1 : ℝ) ∧
      volume windowG = ENNReal.ofReal (tau.1 : ℝ) := by
  let chart := IncomingOMixedFixedPairVolume.fixedPairChart
    data wellFormed F G presentations fixed_shape d
  let windowF := Set.Icc (-definition75AtomLayerUpperTime data.layers tau G)
    (-definition75AtomLayerLowerTime data.layers tau G)
  let windowG := Set.Icc (-definition75AtomLayerUpperTime data.layers tau F)
    (-definition75AtomLayerLowerTime data.layers tau F)
  let zeta := z7.1 - z1.1 + timeF • (z7.2 - z1.2)
  let eta := heightChart (outputNormal n0 0 zeta) (epsilon / ‖zeta‖) theta
  let sigma := (timeF - timeG)⁻¹ • (epsilon • (eta : Velocity d) - zeta)
  let v6 := z7.2 + alpha • (eta : Velocity d) + sigma
  let jointG := forwardJoint epsilon z7 timeG eta v6
  let shared := jointG.2.2.1
  dsimp only
  intro w
  let jointF := outputJoint epsilon z1 timeF
    (outputNormal omega0 z1.2 shared.2) (shared.2 + (w : Velocity d)) shared.2
  let state := terminalPairDecoder data wellFormed F G different exhaustive swapped
    bond bondForm uniqueBond swappedSecondBond noEmpty schedule
    (reverseSwapJoint jointG, orientJoint 0 (reverseSwapJoint jointF))
  intro nonzero
  have supported := support state nonzero
  have fiber := ActualCrossBottomIncidenceFiber.forwardJoint_prescribed_anchor_readbacks
    n0 he z1 z7 timeF timeG clockDifferent hz theta alpha
  have alphaRead : inner ℝ (v6 - z7.2) (eta : Velocity d) = alpha := fiber.1
  have residualZero : shared.1 - z1.1 + timeF • (shared.2 - z1.2) = 0 := fiber.2.2.1
  have anchorPosition : shared.1 + timeF • (shared.2 - z1.2) = z1.1 :=
    congrArg (fun phase : PhasePoint d => phase.1) fiber.2.2.2
  have sharing : jointF.2.1.1 = jointG.2.2.1 := by
    change (z1.1 - timeF • (shared.2 - z1.2), shared.2) = shared
    apply Prod.ext
    · calc
        z1.1 - timeF • (shared.2 - z1.2) =
            (shared.1 + timeF • (shared.2 - z1.2)) - timeF • (shared.2 - z1.2) :=
          congrArg (fun position : Position d => position - timeF • (shared.2 - z1.2))
            anchorPosition.symm
        _ = shared.1 := add_sub_cancel_right _ _
    · rfl
  have sharedTop : (jointF.2.1.1, jointG.2.2.2) = jointG.2.2 :=
    Prod.ext sharing rfl
  let rebuiltG : ContactJoint d :=
    (timeG, (jointG.2.1, (jointF.2.1.1, jointG.2.2.2)))
  have rebuiltG_eq : rebuiltG = jointG := by
    dsimp only [rebuiltG]
    rw [sharedTop]
    rfl
  let rebuiltState := terminalPairDecoder data wellFormed F G different exhaustive swapped
    bond bondForm uniqueBond swappedSecondBond noEmpty schedule
    (reverseSwapJoint rebuiltG, orientJoint 0 (reverseSwapJoint jointF))
  have rebuiltState_eq : rebuiltState = state := by
    dsimp only [rebuiltState, state]
    rw [rebuiltG_eq]
  rcases CrossTopReflectedReadbacks.terminalPairDecoder_reflected_readbacks
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond fixed_shape noEmpty schedule swapped sameFirst exchanged swappedSecondBond
      jointG.2.2.2 jointF.2.2 (timeF, jointF.2.1) (timeG, jointG.2.1) with
    ⟨firstInput, firstOutput, secondInput, secondOutput, _firstFixed, _secondFixed,
      clockF, clockG, timeRead, _chartRead, fixedRead, _domainRead⟩
  change (presentations F).incomingPhasePair rebuiltState.1 =
    Prod.swap (reversePair (jointF.2.1.1, jointG.2.2.2)) at firstInput
  change (presentations F).outgoingPhasePair rebuiltState.1 =
    Prod.swap (reversePair jointG.2.1) at firstOutput
  change (presentations G).incomingPhasePair rebuiltState.1 =
    Prod.swap (reversePair jointF.2.2) at secondInput
  change (presentations G).outgoingPhasePair rebuiltState.1 =
    Prod.swap (reversePair jointF.2.1) at secondOutput
  change rebuiltState.2 F = -timeG at clockF
  change rebuiltState.2 G = -timeF at clockG
  change rebuiltState.2 = (fun atom => if atom = F then -timeG else -timeF) at timeRead
  change definition73RestrictFixedPhase d data.incidence rebuiltState.1 =
    chart.symm ((z7.1, -z7.2), (z1.1, -z1.2)) at fixedRead
  rw [rebuiltState_eq, sharedTop] at firstInput
  rw [rebuiltState_eq] at firstOutput secondInput secondOutput clockF clockG timeRead fixedRead
  have oldFirstFixed := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1.2)
    firstOutput
  change (state.1 ((presentations F).topEdgeAtSlot 0)).2 = -z7.2 at oldFirstFixed
  have oldLastFixed := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2)
    secondInput
  change (state.1 ((presentations G).bottomEdgeAtSlot 1)).2 = -z1.2 at oldLastFixed
  have commonF := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2) firstInput
  change (state.1 ((presentations F).bottomEdgeAtSlot 1)).2 = -shared.2 at commonF
  have commonG := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2) secondOutput
  change (state.1 ((presentations G).topEdgeAtSlot 1)).2 = -shared.2 at commonG
  have partner := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1.2) secondInput
  change (state.1 ((presentations G).bottomEdgeAtSlot 0)).2 =
    -(shared.2 + (w : Velocity d)) at partner
  have secondBottom := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2) firstOutput
  change (state.1 ((presentations F).topEdgeAtSlot 1)).2 = -v6 at secondBottom
  have firstDistinct : (presentations G).bottomEdgeAtSlot 1 ≠
      (presentations G).topEdgeAtSlot 1 := by
    intro same
    have fixed : data.incidence.edgeForm ((presentations G).bottomEdgeAtSlot 1) =
        .nonemptyEnd .fixed := (data.incidence.mem_fixedEndEdges _).mp
      ((fixed_shape _).mpr (Or.inr rfl))
    rw [same, secondBond, bondForm] at fixed
    cases fixed
  have lastDistinct : (presentations F).topEdgeAtSlot 0 ≠
      (presentations F).bottomEdgeAtSlot 1 := by
    intro same
    have fixed : data.incidence.edgeForm ((presentations F).topEdgeAtSlot 0) =
        .nonemptyEnd .fixed := (data.incidence.mem_fixedEndEdges _).mp
      ((fixed_shape _).mpr (Or.inl rfl))
    rw [same, firstBond, bondForm] at fixed
    cases fixed
  have negDifferenceNorm (a b : Velocity d) : ‖-a - -b‖ = ‖a - b‖ := by
    rw [neg_sub_neg]
    exact norm_sub_rev b a
  have firstGap : epsilon ^ upsilon ≤ ‖z1.2 - shared.2‖ := by
    have gap := supported.2.2.2 G ((presentations G).bottomEdgeAtSlot 1)
      ((presentations G).topEdgeAtSlot 1) firstDistinct
      ⟨.bottom, (presentations G).bottomEdgeAtSlot_incidence 1⟩
      ⟨.top, (presentations G).topEdgeAtSlot_incidence 1⟩
    simpa only [oldLastFixed, commonG, negDifferenceNorm] using gap
  have lastGap : epsilon ^ upsilon ≤ ‖z7.2 - shared.2‖ := by
    have gap := supported.2.2.2 F ((presentations F).topEdgeAtSlot 0)
      ((presentations F).bottomEdgeAtSlot 1) lastDistinct
      ⟨.top, (presentations F).topEdgeAtSlot_incidence 0⟩
      ⟨.bottom, (presentations F).bottomEdgeAtSlot_incidence 1⟩
    simpa only [oldFirstFixed, commonF, negDifferenceNorm] using gap
  have clockGap : epsilon ^ upsilon ≤ |timeF - timeG| := by
    simpa only [clockF, clockG, neg_sub_neg] using supported.2.2.1
  have commonSpeed : ‖shared.2‖ ≤ R := by
    simpa only [commonF, norm_neg] using supported.1 ((presentations F).bottomEdgeAtSlot 1)
  have partnerSpeed : ‖shared.2 + (w : Velocity d)‖ ≤ R := by
    simpa only [partner, norm_neg] using supported.1 ((presentations G).bottomEdgeAtSlot 0)
  have lastSpeed : ‖z7.2‖ ≤ R := by
    simpa only [oldFirstFixed, norm_neg] using supported.1 ((presentations F).topEdgeAtSlot 0)
  have bottomSpeed : ‖v6‖ ≤ R := by
    simpa only [secondBottom, norm_neg] using supported.1 ((presentations F).topEdgeAtSlot 1)
  have perpendicularBound : ‖w‖ ≤ 2 * R := by
    change ‖(w : Velocity d)‖ ≤ 2 * R
    calc
      _ = ‖(shared.2 + (w : Velocity d)) - shared.2‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖shared.2 + (w : Velocity d)‖ + ‖shared.2‖ := norm_sub_le _ _
      _ ≤ R + R := add_le_add partnerSpeed commonSpeed
      _ = 2 * R := (two_mul R).symm
  have alphaBound : |alpha| ≤ 2 * R := by
    calc
      _ = |inner ℝ (v6 - z7.2) (eta : Velocity d)| := congrArg abs alphaRead.symm
      _ ≤ ‖v6 - z7.2‖ * ‖(eta : Velocity d)‖ := abs_real_inner_le_norm _ _
      _ = ‖v6 - z7.2‖ := by rw [HardSphere.CollisionNormal.norm_coe, mul_one]
      _ ≤ ‖v6‖ + ‖z7.2‖ := norm_sub_le _ _
      _ ≤ R + R := add_le_add bottomSpeed lastSpeed
      _ = 2 * R := (two_mul R).symm
  have separated := ActualCrossBottomZetaSeparation.zeta_separation_of_actual_gaps
    he z1 z7 timeF timeG eta v6 upsilon residualZero clockGap lastGap
  have windowFirst := OriginalTwoTopReflectedWindows.reflected_layer_window_of_mem_domain
    data.layers tau G supported.2.1
  have windowSecond := OriginalTwoTopReflectedWindows.reflected_layer_window_of_mem_domain
    data.layers tau F supported.2.1
  change -state.2 G ∈ windowF ∧ MeasurableSet windowF ∧
    volume windowF = ENNReal.ofReal (tau.1 : ℝ) at windowFirst
  change -state.2 F ∈ windowG ∧ MeasurableSet windowG ∧
    volume windowG = ENNReal.ofReal (tau.1 : ℝ) at windowSecond
  rw [clockG, neg_neg] at windowFirst
  rw [clockF, neg_neg] at windowSecond
  have originalDomain : (fun atom => if atom = F then -timeG else -timeF) ∈
      definition73RealAssociatedTimeDomain data.layers tau := by
    rw [← timeRead]
    exact supported.2.1
  exact ⟨windowFirst.1, windowSecond.1, clockGap, firstGap, lastGap,
    perpendicularBound, alphaBound, separated.1, separated.2.1, separated.2.2,
    fixedRead, clockF, clockG, originalDomain, windowFirst.2.1, windowSecond.2.1,
    windowFirst.2.2, windowSecond.2.2⟩

end

end Boltzmann.Molecule.OriginalCrossTopReflectedSupport

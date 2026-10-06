module

public import Boltzmann.Molecule.Definition93OriginalCrossBottomIncidenceFixedReadback
public import Boltzmann.Molecule.Definition93ActualCrossBottomZetaSeparation
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# Original Case 2 support on the actual native incidence fiber


Locked arXiv:2408.07818v3, Proposition 9.3(2), printed pages 78--81,
(9.23) and (9.38)--(9.40). Every support hypothesis concerns the SAME
complete decoded original raw state. The fixed flags remain literally
F.top0/G.bottom1. Neither the two signed clocks nor the edge labels are
reversed. Distinct original incident edges supply the two velocity gaps.

The actual incidence fiber proves the first-contact residual is zero.
Its original clock gap and second velocity gap then give the stronger
zeta lower bound, and hence the printed half-bound. The original partner
velocities bound the native perpendicular coordinate; the actual second
bottom velocities bound alpha through its derived normal readback.

Only the actual profile branch's different clocks and strict radial
cutoff are assumed. No transformed gap, contact, alignment, measurable
profile, source, AE, L1 or finiteness hypothesis is introduced. This is
a pointwise original-support theorem, not a conditional-measure law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalCrossBottomActualSupport

open FixedTopContactSurface SlotZeroOutputJoint OpposedCCCrossBottomResidual
open OpposedCCJointPairSource IncomingOMixedRawReadback
open HardSphere.ActualOutputNormal HardSphere.NativeSphereExactHeightLaw
open scoped ENNReal InnerProductSpace

noncomputable section

set_option maxHeartbeats 800000 in
/-- Support of the SAME original decoded test gives the two signed layer
windows, the original clock and velocity gaps, both native coordinate
cutoffs, and the strong and printed zeta bounds. The literal fixed
configuration and both original clock readers are retained. -/
theorem original_support_implies_native_windows_gaps_and_coordinate_bounds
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
    let zeta := z7.1 - z1.1 + timeF • (z7.2 - z1.2)
    let eta := heightChart (outputNormal n0 0 zeta) (epsilon / ‖zeta‖) theta
    let sigma := (timeF - timeG)⁻¹ • (epsilon • (eta : Velocity d) - zeta)
    let v6 := z7.2 + alpha • (eta : Velocity d) + sigma
    let jointG := forwardJoint epsilon z7 timeG eta v6
    let shared := jointG.2.2.1
    ∀ w : (Submodule.span ℝ {(outputNormal omega0 z1.2 shared.2 : Velocity d)})ᗮ,
    let jointF := outputJoint epsilon z1 timeF
      (outputNormal omega0 z1.2 shared.2) (shared.2 + (w : Velocity d)) shared.2
    let state := terminalPairDecoder data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty schedule (jointF, jointG)
    Q state ≠ 0 →
      timeF ∈ Set.Icc ((((data.layers.atomLayer F).1 : ℝ) - 1) * (tau.1 : ℝ))
        (((data.layers.atomLayer F).1 : ℝ) * (tau.1 : ℝ)) ∧
      timeG ∈ Set.Icc ((((data.layers.atomLayer G).1 : ℝ) - 1) * (tau.1 : ℝ))
        (((data.layers.atomLayer G).1 : ℝ) * (tau.1 : ℝ)) ∧
      epsilon ^ upsilon ≤ |timeF - timeG| ∧
      epsilon ^ upsilon ≤ ‖z1.2 - shared.2‖ ∧
      epsilon ^ upsilon ≤ ‖z7.2 - shared.2‖ ∧
      ‖w‖ ≤ 2 * R ∧ |alpha| ≤ 2 * R ∧
      epsilon ^ (2 * upsilon) ≤ ‖zeta‖ ∧
      epsilon ^ (2 * upsilon) / 2 ≤ ‖zeta‖ ∧ zeta ≠ 0 ∧
      definition73RestrictFixedPhase d data.incidence state.1 = chart.symm (z1, z7) ∧
      state.2 F = timeF ∧ state.2 G = timeG := by
  let chart := IncomingOMixedFixedPairVolume.fixedPairChart
    data wellFormed F G presentations fixed_shape d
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
  let state := terminalPairDecoder data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty schedule (jointF, jointG)
  change Q state ≠ 0 →
    timeF ∈ Set.Icc ((((data.layers.atomLayer F).1 : ℝ) - 1) * (tau.1 : ℝ))
      (((data.layers.atomLayer F).1 : ℝ) * (tau.1 : ℝ)) ∧
    timeG ∈ Set.Icc ((((data.layers.atomLayer G).1 : ℝ) - 1) * (tau.1 : ℝ))
      (((data.layers.atomLayer G).1 : ℝ) * (tau.1 : ℝ)) ∧
    epsilon ^ upsilon ≤ |timeF - timeG| ∧
    epsilon ^ upsilon ≤ ‖z1.2 - shared.2‖ ∧
    epsilon ^ upsilon ≤ ‖z7.2 - shared.2‖ ∧
    ‖w‖ ≤ 2 * R ∧ |alpha| ≤ 2 * R ∧
    epsilon ^ (2 * upsilon) ≤ ‖zeta‖ ∧
    epsilon ^ (2 * upsilon) / 2 ≤ ‖zeta‖ ∧ zeta ≠ 0 ∧
    definition73RestrictFixedPhase d data.incidence state.1 = chart.symm (z1, z7) ∧
    state.2 F = timeF ∧ state.2 G = timeG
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
  have reads := terminalRawChart_two_contact_readbacks data wellFormed F G different
    exhaustive presentations 0 bond bondForm uniqueBond firstBond secondBond noEmpty schedule
    (z1, (jointF.2.2.2, jointG.2.2.2)) jointF.2.1 jointG.2.1 timeF timeG
  simp only [definition73PhasePairAtSlot_zero] at reads
  rw [sharedTop] at reads
  change (presentations F).incomingPhasePair state.1 = jointF.2.1 ∧
    (presentations F).outgoingPhasePair state.1 = jointF.2.2 ∧
    state.2 F = timeF ∧
    (presentations G).incomingPhasePair state.1 = jointG.2.1 ∧
    (presentations G).outgoingPhasePair state.1 = jointG.2.2 ∧
    state.2 G = timeG at reads
  have fixedReads :=
    OriginalCrossBottomIncidenceFixedReadback.terminalPairDecoder_incidence_fixed_readbacks
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule n0 omega0 he z1 z7 timeF timeG
      clockDifferent hz theta alpha w
  have fixedRead : definition73RestrictFixedPhase d data.incidence state.1 =
      chart.symm (z1, z7) := fixedReads.1
  have clockF : state.2 F = timeF := fixedReads.2.1
  have clockG : state.2 G = timeG := fixedReads.2.2
  have clockGap : epsilon ^ upsilon ≤ |timeF - timeG| := by
    simpa only [clockF, clockG] using supported.2.2.1
  have firstVelocity := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1.2)
    reads.2.1
  change (state.1 ((presentations F).topEdgeAtSlot 0)).2 = z1.2 at firstVelocity
  have lastVelocity := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2)
    reads.2.2.2.1
  change (state.1 ((presentations G).bottomEdgeAtSlot 1)).2 = z7.2 at lastVelocity
  have commonVelocity := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1.2)
    reads.1
  change (state.1 ((presentations F).bottomEdgeAtSlot 0)).2 = shared.2 at commonVelocity
  have commonVelocityG := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1.2)
    reads.2.2.2.2.1
  change (state.1 ((presentations G).topEdgeAtSlot 0)).2 = shared.2 at commonVelocityG
  have partnerVelocity := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2)
    reads.2.1
  change (state.1 ((presentations F).topEdgeAtSlot 1)).2 =
    shared.2 + (w : Velocity d) at partnerVelocity
  have bottomVelocityG := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1.2)
    reads.2.2.2.1
  change (state.1 ((presentations G).bottomEdgeAtSlot 0)).2 = v6 at bottomVelocityG
  have firstDistinct : (presentations F).topEdgeAtSlot 0 ≠
      (presentations F).bottomEdgeAtSlot 0 := by
    intro same
    have fixed : data.incidence.edgeForm ((presentations F).topEdgeAtSlot 0) =
        .nonemptyEnd .fixed := (data.incidence.mem_fixedEndEdges _).mp
      ((fixed_shape _).mpr (Or.inl rfl))
    rw [same, firstBond, bondForm] at fixed
    cases fixed
  have lastDistinct : (presentations G).bottomEdgeAtSlot 1 ≠
      (presentations G).topEdgeAtSlot 0 := by
    intro same
    have fixed : data.incidence.edgeForm ((presentations G).bottomEdgeAtSlot 1) =
        .nonemptyEnd .fixed := (data.incidence.mem_fixedEndEdges _).mp
      ((fixed_shape _).mpr (Or.inr rfl))
    rw [same, secondBond, bondForm] at fixed
    cases fixed
  have firstGap : epsilon ^ upsilon ≤ ‖z1.2 - shared.2‖ := by
    have gap := supported.2.2.2 F ((presentations F).topEdgeAtSlot 0)
      ((presentations F).bottomEdgeAtSlot 0) firstDistinct
      ⟨.top, (presentations F).topEdgeAtSlot_incidence 0⟩
      ⟨.bottom, (presentations F).bottomEdgeAtSlot_incidence 0⟩
    simpa only [firstVelocity, commonVelocity] using gap
  have lastGap : epsilon ^ upsilon ≤ ‖z7.2 - shared.2‖ := by
    have gap := supported.2.2.2 G ((presentations G).bottomEdgeAtSlot 1)
      ((presentations G).topEdgeAtSlot 0) lastDistinct
      ⟨.bottom, (presentations G).bottomEdgeAtSlot_incidence 1⟩
      ⟨.top, (presentations G).topEdgeAtSlot_incidence 0⟩
    simpa only [lastVelocity, commonVelocityG] using gap
  have commonSpeed : ‖shared.2‖ ≤ R := by
    simpa only [commonVelocity] using supported.1 ((presentations F).bottomEdgeAtSlot 0)
  have partnerSpeed : ‖shared.2 + (w : Velocity d)‖ ≤ R := by
    simpa only [partnerVelocity] using supported.1 ((presentations F).topEdgeAtSlot 1)
  have lastSpeed : ‖z7.2‖ ≤ R := by
    simpa only [lastVelocity] using supported.1 ((presentations G).bottomEdgeAtSlot 1)
  have bottomSpeedG : ‖v6‖ ≤ R := by
    simpa only [bottomVelocityG] using supported.1 ((presentations G).bottomEdgeAtSlot 0)
  have perpendicularBound : ‖w‖ ≤ 2 * R := by
    change ‖(w : Velocity d)‖ ≤ 2 * R
    calc
      ‖(w : Velocity d)‖ = ‖(shared.2 + (w : Velocity d)) - shared.2‖ := by
        rw [add_sub_cancel_left]
      _ ≤ ‖shared.2 + (w : Velocity d)‖ + ‖shared.2‖ := norm_sub_le _ _
      _ ≤ R + R := add_le_add partnerSpeed commonSpeed
      _ = 2 * R := (two_mul R).symm
  have alphaBound : |alpha| ≤ 2 * R := by
    calc
      |alpha| = |inner ℝ (v6 - z7.2) (eta : Velocity d)| :=
        congrArg abs alphaRead.symm
      _ ≤ ‖v6 - z7.2‖ * ‖(eta : Velocity d)‖ := abs_real_inner_le_norm _ _
      _ = ‖v6 - z7.2‖ := by rw [HardSphere.CollisionNormal.norm_coe, mul_one]
      _ ≤ ‖v6‖ + ‖z7.2‖ := norm_sub_le _ _
      _ ≤ R + R := add_le_add bottomSpeedG lastSpeed
      _ = 2 * R := (two_mul R).symm
  have separated := ActualCrossBottomZetaSeparation.zeta_separation_of_actual_gaps
    he z1 z7 timeF timeG eta v6 upsilon residualZero clockGap lastGap
  have domain := (mem_definition73RealAssociatedTimeDomain_iff.mp supported.2.1).1
  have windowF := domain F
  have windowG := domain G
  rw [clockF] at windowF
  rw [clockG] at windowG
  exact ⟨⟨windowF.1.le, windowF.2.le⟩, ⟨windowG.1.le, windowG.2.le⟩,
    clockGap, firstGap, lastGap, perpendicularBound, alphaBound,
    separated.1, separated.2.1, separated.2.2, fixedRead, clockF, clockG⟩

end

end Boltzmann.Molecule.OriginalCrossBottomActualSupport

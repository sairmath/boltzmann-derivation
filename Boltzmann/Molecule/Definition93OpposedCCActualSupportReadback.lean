module

public import Boltzmann.Molecule.Definition93OpposedCCBoundaryReadback
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# Original Case 1 support in the actual native boundary coordinates



Locked arXiv:2408.07818v3, Proposition 9.3(2), printed pages 78--80,
(9.23) and (9.30)--(9.34). All hypotheses below concern the SAME complete
original raw state: its all-edge velocity support, original strict time
domain, original clock gap, and distinct edges incident to one atom.
In particular the separation hypothesis does not include self-pairs.

The actual terminal decoder reads both clocks without any distinct-clock
hypothesis. Their original support gap then proves they differ, before
the inverse boundary chart is used. Literal fixed-end and bond forms
prove the distinctness required by the two velocity-gap applications.
Original partner-slot velocity readbacks give both native perpendicular
cutoffs by the triangle inequality. Neither signed clock is reflected.

This pointwise support theorem imposes no contact, source, AE, L1,
measurable-profile or transformed-coordinate hypothesis. It does not
identify an every-fixed physical fiber or claim an integral estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OpposedCCActualSupportReadback

open FixedTopContactSurface SlotZeroOutputJoint SerialOutputBoundaryChart
open OpposedCCJointPairSource IncomingOMixedRawReadback OpposedCCBoundaryReadback
open HardSphere.ActualOutputNormal
open scoped ENNReal

noncomputable section

/-- Original support of the SAME decoded test gives the two signed layer
windows, the three literal Case 1 gaps and both intrinsic transverse
cutoffs. The original endpoint phases and clocks are retained explicitly. -/
theorem original_support_implies_native_windows_gaps_and_perpendicular_bounds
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
    (timeF timeG : ℝ) (anchor boundary : PhasePoint d)
    (omega0 : HardSphere.CollisionNormal d) :
    let yF := recoverFirstOutput timeF timeG anchor boundary.2 boundary.1
    ∀ wF : (Submodule.span ℝ {(outputNormal omega0 anchor.2 yF : Velocity d)})ᗮ,
    ∀ wG : (Submodule.span ℝ {(outputNormal omega0 yF boundary.2 : Velocity d)})ᗮ,
    let jointF := outputJoint epsilon anchor timeF (outputNormal omega0 anchor.2 yF)
      (yF + (wF : Velocity d)) yF
    let jointG := outputJoint epsilon jointF.2.1.1 timeG
      (outputNormal omega0 yF boundary.2) (boundary.2 + (wG : Velocity d)) boundary.2
    let state := terminalPairDecoder data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty schedule (jointF, jointG)
    Q state ≠ 0 →
      timeF ∈ Set.Icc ((((data.layers.atomLayer F).1 : ℝ) - 1) * (tau.1 : ℝ))
        (((data.layers.atomLayer F).1 : ℝ) * (tau.1 : ℝ)) ∧
      timeG ∈ Set.Icc ((((data.layers.atomLayer G).1 : ℝ) - 1) * (tau.1 : ℝ))
        (((data.layers.atomLayer G).1 : ℝ) * (tau.1 : ℝ)) ∧
      epsilon ^ upsilon ≤ |timeG - timeF| ∧
      epsilon ^ upsilon ≤ ‖boundary.2 - yF‖ ∧
      epsilon ^ upsilon ≤ ‖anchor.2 - yF‖ ∧
      ‖wF‖ ≤ 2 * R ∧ ‖wG‖ ≤ 2 * R ∧ timeF ≠ timeG ∧
      state.1 ((presentations F).topEdgeAtSlot 0) = anchor ∧
      state.1 ((presentations G).bottomEdgeAtSlot 0) = boundary ∧
      state.2 F = timeF ∧ state.2 G = timeG := by
  let yF := recoverFirstOutput timeF timeG anchor boundary.2 boundary.1
  dsimp only
  intro wF wG
  let jointF := outputJoint epsilon anchor timeF (outputNormal omega0 anchor.2 yF)
    (yF + (wF : Velocity d)) yF
  let jointG := outputJoint epsilon jointF.2.1.1 timeG
    (outputNormal omega0 yF boundary.2) (boundary.2 + (wG : Velocity d)) boundary.2
  let state := terminalPairDecoder data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty schedule (jointF, jointG)
  change Q state ≠ 0 →
    timeF ∈ Set.Icc ((((data.layers.atomLayer F).1 : ℝ) - 1) * (tau.1 : ℝ))
      (((data.layers.atomLayer F).1 : ℝ) * (tau.1 : ℝ)) ∧
    timeG ∈ Set.Icc ((((data.layers.atomLayer G).1 : ℝ) - 1) * (tau.1 : ℝ))
      (((data.layers.atomLayer G).1 : ℝ) * (tau.1 : ℝ)) ∧
    epsilon ^ upsilon ≤ |timeG - timeF| ∧
    epsilon ^ upsilon ≤ ‖boundary.2 - yF‖ ∧
    epsilon ^ upsilon ≤ ‖anchor.2 - yF‖ ∧
    ‖wF‖ ≤ 2 * R ∧ ‖wG‖ ≤ 2 * R ∧ timeF ≠ timeG ∧
    state.1 ((presentations F).topEdgeAtSlot 0) = anchor ∧
    state.1 ((presentations G).bottomEdgeAtSlot 0) = boundary ∧
    state.2 F = timeF ∧ state.2 G = timeG
  intro nonzero
  have supported := support state nonzero
  have reads := terminalRawChart_two_contact_readbacks data wellFormed F G different
    exhaustive presentations 0 bond bondForm uniqueBond firstBond secondBond noEmpty schedule
    (anchor, (jointF.2.2.2, jointG.2.2.2)) jointF.2.1 jointG.2.1 timeF timeG
  change (presentations F).incomingPhasePair state.1 = jointF.2.1 ∧
    (presentations F).outgoingPhasePair state.1 = jointF.2.2 ∧
    state.2 F = timeF ∧
    (presentations G).incomingPhasePair state.1 = jointG.2.1 ∧
    (presentations G).outgoingPhasePair state.1 = jointG.2.2 ∧
    state.2 G = timeG at reads
  have clockF : state.2 F = timeF := reads.2.2.1
  have clockG : state.2 G = timeG := reads.2.2.2.2.2
  have clockGap : epsilon ^ upsilon ≤ |timeG - timeF| := by
    simpa only [clockF, clockG, abs_sub_comm timeF timeG] using supported.2.2.1
  have differentTimes : timeF ≠ timeG := by
    intro same
    have positive := Real.rpow_pos_of_pos he upsilon
    rw [same, sub_self, abs_zero] at clockGap
    exact (not_lt_of_ge clockGap) positive
  have boundaryReads := terminalPairDecoder_output_boundary_readbacks data wellFormed
    F G different exhaustive presentations bond bondForm uniqueBond firstBond secondBond
    noEmpty schedule epsilon timeF timeG differentTimes anchor boundary.2 boundary.1
    (outputNormal omega0 anchor.2 yF) (outputNormal omega0 yF boundary.2)
    (yF + (wF : Velocity d)) (boundary.2 + (wG : Velocity d))
  have phaseF : state.1 ((presentations F).topEdgeAtSlot 0) = anchor := boundaryReads.1
  have phaseG : state.1 ((presentations G).bottomEdgeAtSlot 0) = boundary := boundaryReads.2.1
  have firstVelocity : (state.1 ((presentations F).topEdgeAtSlot 0)).2 = anchor.2 :=
    congrArg Prod.snd phaseF
  have lastVelocity : (state.1 ((presentations G).bottomEdgeAtSlot 0)).2 = boundary.2 :=
    congrArg Prod.snd phaseG
  have commonVelocity := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1.2)
    reads.1
  change (state.1 ((presentations F).bottomEdgeAtSlot 0)).2 = yF at commonVelocity
  have commonVelocityG := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1.2)
    reads.2.2.2.2.1
  change (state.1 ((presentations G).topEdgeAtSlot 0)).2 = yF at commonVelocityG
  have partnerVelocityF := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2)
    reads.2.1
  change (state.1 ((presentations F).topEdgeAtSlot 1)).2 =
    yF + (wF : Velocity d) at partnerVelocityF
  have partnerVelocityG := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2)
    reads.2.2.2.2.1
  change (state.1 ((presentations G).topEdgeAtSlot 1)).2 =
    boundary.2 + (wG : Velocity d) at partnerVelocityG
  have firstDistinct : (presentations F).topEdgeAtSlot 0 ≠
      (presentations F).bottomEdgeAtSlot 0 := by
    intro same
    have fixed : data.incidence.edgeForm ((presentations F).topEdgeAtSlot 0) =
        .nonemptyEnd .fixed := (data.incidence.mem_fixedEndEdges _).mp
      ((fixed_shape _).mpr (Or.inl rfl))
    rw [same, firstBond, bondForm] at fixed
    cases fixed
  have lastDistinct : (presentations G).bottomEdgeAtSlot 0 ≠
      (presentations G).topEdgeAtSlot 0 := by
    intro same
    have fixed : data.incidence.edgeForm ((presentations G).bottomEdgeAtSlot 0) =
        .nonemptyEnd .fixed := (data.incidence.mem_fixedEndEdges _).mp
      ((fixed_shape _).mpr (Or.inr rfl))
    rw [same, secondBond, bondForm] at fixed
    cases fixed
  have firstGap : epsilon ^ upsilon ≤ ‖anchor.2 - yF‖ := by
    have gap := supported.2.2.2 F ((presentations F).topEdgeAtSlot 0)
      ((presentations F).bottomEdgeAtSlot 0) firstDistinct
      ⟨.top, (presentations F).topEdgeAtSlot_incidence 0⟩
      ⟨.bottom, (presentations F).bottomEdgeAtSlot_incidence 0⟩
    simpa only [firstVelocity, commonVelocity] using gap
  have lastGap : epsilon ^ upsilon ≤ ‖boundary.2 - yF‖ := by
    have gap := supported.2.2.2 G ((presentations G).bottomEdgeAtSlot 0)
      ((presentations G).topEdgeAtSlot 0) lastDistinct
      ⟨.bottom, (presentations G).bottomEdgeAtSlot_incidence 0⟩
      ⟨.top, (presentations G).topEdgeAtSlot_incidence 0⟩
    simpa only [lastVelocity, commonVelocityG] using gap
  have commonSpeed : ‖yF‖ ≤ R := by
    simpa only [commonVelocity] using supported.1 ((presentations F).bottomEdgeAtSlot 0)
  have lastSpeed : ‖boundary.2‖ ≤ R := by
    simpa only [lastVelocity] using supported.1 ((presentations G).bottomEdgeAtSlot 0)
  have partnerSpeedF : ‖yF + (wF : Velocity d)‖ ≤ R := by
    simpa only [partnerVelocityF] using supported.1 ((presentations F).topEdgeAtSlot 1)
  have partnerSpeedG : ‖boundary.2 + (wG : Velocity d)‖ ≤ R := by
    simpa only [partnerVelocityG] using supported.1 ((presentations G).topEdgeAtSlot 1)
  have perpendicularF : ‖wF‖ ≤ 2 * R := by
    change ‖(wF : Velocity d)‖ ≤ 2 * R
    calc
      ‖(wF : Velocity d)‖ = ‖(yF + (wF : Velocity d)) - yF‖ := by
        rw [add_sub_cancel_left]
      _ ≤ ‖yF + (wF : Velocity d)‖ + ‖yF‖ := norm_sub_le _ _
      _ ≤ R + R := add_le_add partnerSpeedF commonSpeed
      _ = 2 * R := (two_mul R).symm
  have perpendicularG : ‖wG‖ ≤ 2 * R := by
    change ‖(wG : Velocity d)‖ ≤ 2 * R
    calc
      ‖(wG : Velocity d)‖ = ‖(boundary.2 + (wG : Velocity d)) - boundary.2‖ := by
        rw [add_sub_cancel_left]
      _ ≤ ‖boundary.2 + (wG : Velocity d)‖ + ‖boundary.2‖ := norm_sub_le _ _
      _ ≤ R + R := add_le_add partnerSpeedG lastSpeed
      _ = 2 * R := (two_mul R).symm
  have domain := (mem_definition73RealAssociatedTimeDomain_iff.mp supported.2.1).1
  have windowF := domain F
  have windowG := domain G
  rw [clockF] at windowF
  rw [clockG] at windowG
  exact ⟨⟨windowF.1.le, windowF.2.le⟩, ⟨windowG.1.le, windowG.2.le⟩,
    clockGap, lastGap, firstGap, perpendicularF, perpendicularG, differentTimes,
    phaseF, phaseG, clockF, clockG⟩

end

end Boltzmann.Molecule.OpposedCCActualSupportReadback

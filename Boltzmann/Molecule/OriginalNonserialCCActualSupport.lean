module

public import Boltzmann.Molecule.Definition93OpposedCCJointPairSource
public import Boltzmann.Molecule.Definition93IncomingOMixedFixedPairVolume
public import Boltzmann.Molecule.NativeTwoPartnerBoundaryReadback

/-!
# Original Case 3 support in the actual dependent partner coordinates


Locked arXiv:2408.07818v3, Proposition 9.3(2), printed pages 78--82,
(9.23) and Case 3, (9.41)--(9.45). The original bond is literally
F.bottom1 = G.top0, and the original fixed labels remain F.top0 and
G.bottom1. The second complete output joint is anchored at the actual
first bottom-second phase. The SAME complete terminal decoded state
supplies the original clock separation and both incident-edge velocity
separations; the two pairs of edges are proved distinct from their
original fixed-end and bond forms.

The clock readers are obtained before deriving a nonzero clock gap.
There is no supplied gap, contact, alignment, source, AE or measurable
profile premise. The coordinate statement permits arbitrary native
normals and partner parameters, so it also applies to the actual equator
and hemisphere-frame parametrizations without changing Q. Hemisphere
conditions are separate and are not inferred from original support.
This pointwise implication does not assert a fixed-fiber measure law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNonserialCCActualSupport

open FixedTopContactSurface SlotZeroOutputJoint OpposedCCJointPairSource
open IncomingOMixedRawReadback
open scoped ENNReal

noncomputable section

/-- The SAME original nonzero test yields the signed clock gap, both
literal partner-velocity gaps, and the unchanged original fixed and
clock readers. In particular the clock gap is derived, not assumed. -/
theorem original_support_implies_clock_and_partner_velocity_gaps
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    {epsilon : ℝ} (he : 0 < epsilon) (upsilon : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (support : ∀ originalState, Q originalState ≠ 0 →
      epsilon ^ upsilon ≤ |originalState.2 F - originalState.2 G| ∧
      (∀ (atom : data.incidence.Atom) (edge edge' : data.incidence.Edge),
        edge ≠ edge' →
        (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge) →
        (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge') →
        epsilon ^ upsilon ≤
          ‖(originalState.1 edge).2 - (originalState.1 edge').2‖))
    (initial : PhasePoint d) (timeF timeG : ℝ)
    (omega eta : HardSphere.CollisionNormal d)
    (a b : ℝ) (uF uG : Velocity d) :
    let chart := IncomingOMixedFixedPairVolume.fixedPairChart
      data wellFormed F G presentations fixed_shape d
    let first := outputJoint epsilon initial timeF omega
      (initial.2 + a • (omega : Velocity d) + uF)
      (initial.2 + a • (omega : Velocity d))
    let second := outputJoint epsilon first.2.1.2 timeG eta
      (first.2.1.2.2 + b • (eta : Velocity d) + uG)
      (first.2.1.2.2 + b • (eta : Velocity d))
    let state := terminalPairDecoder data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty schedule (first, second)
    Q state ≠ 0 →
      epsilon ^ upsilon ≤ |timeG - timeF| ∧
      epsilon ^ upsilon ≤ ‖first.2.1.2.2 - initial.2‖ ∧
      epsilon ^ upsilon ≤ ‖second.2.1.2.2 - first.2.1.2.2‖ ∧
      timeG - timeF ≠ 0 ∧
      definition73RestrictFixedPhase d data.incidence state.1 =
        chart.symm (initial, second.2.1.2) ∧
      state.2 F = timeF ∧ state.2 G = timeG := by
  let chart := IncomingOMixedFixedPairVolume.fixedPairChart
    data wellFormed F G presentations fixed_shape d
  let first := outputJoint epsilon initial timeF omega
    (initial.2 + a • (omega : Velocity d) + uF)
    (initial.2 + a • (omega : Velocity d))
  let second := outputJoint epsilon first.2.1.2 timeG eta
    (first.2.1.2.2 + b • (eta : Velocity d) + uG)
    (first.2.1.2.2 + b • (eta : Velocity d))
  let state := terminalPairDecoder data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty schedule (first, second)
  change Q state ≠ 0 →
    epsilon ^ upsilon ≤ |timeG - timeF| ∧
    epsilon ^ upsilon ≤ ‖first.2.1.2.2 - initial.2‖ ∧
    epsilon ^ upsilon ≤ ‖second.2.1.2.2 - first.2.1.2.2‖ ∧
    timeG - timeF ≠ 0 ∧
    definition73RestrictFixedPhase d data.incidence state.1 =
      chart.symm (initial, second.2.1.2) ∧
    state.2 F = timeF ∧ state.2 G = timeG
  intro nonzero
  have reads := terminalRawChart_two_contact_readbacks data wellFormed F G different
    exhaustive presentations 1 bond bondForm uniqueBond firstBond secondBond noEmpty schedule
    (initial, (first.2.2.2, second.2.2.2)) first.2.1 second.2.1 timeF timeG
  simp only [definition73PhasePairAtSlot_one] at reads
  change (presentations F).incomingPhasePair state.1 = first.2.1 ∧
    (presentations F).outgoingPhasePair state.1 = first.2.2 ∧
    state.2 F = timeF ∧
    (presentations G).incomingPhasePair state.1 = second.2.1 ∧
    (presentations G).outgoingPhasePair state.1 = second.2.2 ∧
    state.2 G = timeG at reads
  have clockF : state.2 F = timeF := reads.2.2.1
  have clockG : state.2 G = timeG := reads.2.2.2.2.2
  have firstPhase := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1)
    reads.2.1
  change state.1 ((presentations F).topEdgeAtSlot 0) = initial at firstPhase
  have lastPhase := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2)
    reads.2.2.2.1
  change state.1 ((presentations G).bottomEdgeAtSlot 1) = second.2.1.2 at lastPhase
  have sharedPhaseF := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2)
    reads.1
  change state.1 ((presentations F).bottomEdgeAtSlot 1) = first.2.1.2 at sharedPhaseF
  have sharedPhaseG := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1)
    reads.2.2.2.2.1
  change state.1 ((presentations G).topEdgeAtSlot 0) = first.2.1.2 at sharedPhaseG
  have fixedRead : definition73RestrictFixedPhase d data.incidence state.1 =
      chart.symm (initial, second.2.1.2) := by
    apply chart.injective
    calc
      chart (definition73RestrictFixedPhase d data.incidence state.1) =
          (state.1 ((presentations F).topEdgeAtSlot 0),
            state.1 ((presentations G).bottomEdgeAtSlot 1)) :=
        IncomingOMixedFixedPairVolume.fixedPairChart_restrict
          data wellFormed F G presentations fixed_shape d state.1
      _ = (initial, second.2.1.2) := Prod.ext firstPhase lastPhase
      _ = chart (chart.symm (initial, second.2.1.2)) :=
        (chart.apply_symm_apply _).symm
  have firstDistinct : (presentations F).topEdgeAtSlot 0 ≠
      (presentations F).bottomEdgeAtSlot 1 := by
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
  have supported := support state nonzero
  have clockGap : epsilon ^ upsilon ≤ |timeG - timeF| := by
    calc
      epsilon ^ upsilon ≤ |timeF - timeG| := by
        simpa only [clockF, clockG] using supported.1
      _ = |timeG - timeF| := abs_sub_comm _ _
  have firstGap : epsilon ^ upsilon ≤ ‖first.2.1.2.2 - initial.2‖ := by
    have gap := supported.2 F ((presentations F).bottomEdgeAtSlot 1)
      ((presentations F).topEdgeAtSlot 0) firstDistinct.symm
      ⟨.bottom, (presentations F).bottomEdgeAtSlot_incidence 1⟩
      ⟨.top, (presentations F).topEdgeAtSlot_incidence 0⟩
    simpa only [sharedPhaseF, firstPhase] using gap
  have secondGap : epsilon ^ upsilon ≤ ‖second.2.1.2.2 - first.2.1.2.2‖ := by
    have gap := supported.2 G ((presentations G).bottomEdgeAtSlot 1)
      ((presentations G).topEdgeAtSlot 0) lastDistinct
      ⟨.bottom, (presentations G).bottomEdgeAtSlot_incidence 1⟩
      ⟨.top, (presentations G).topEdgeAtSlot_incidence 0⟩
    simpa only [lastPhase, sharedPhaseG] using gap
  have clockNonzero : timeG - timeF ≠ 0 :=
    abs_pos.mp ((Real.rpow_pos_of_pos he upsilon).trans_le clockGap)
  exact ⟨clockGap, firstGap, secondGap, clockNonzero, fixedRead, clockF, clockG⟩

end

end Boltzmann.Molecule.OriginalNonserialCCActualSupport

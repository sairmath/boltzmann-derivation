module

public import Boltzmann.Molecule.Definition93OpposedCCJointPairSource
public import Boltzmann.Molecule.NativeTwoPartnerBoundaryReadback
public import Boltzmann.HardSphere.NativeEquatorHemispherePartition

/-!
# Four disjoint hemispheres of the original nonserial C/C raw state


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed
pages 81--82, (9.43)--(9.45). The two vectors are the original bond
velocity minus F.top0 velocity, and G.bottom1 velocity minus the bond
velocity. The first branch of each split is the closed nonpositive
halfspace; its complement is strictly positive. Thus a zero inner
product belongs to only one branch, not to two closed hemispheres.

The four branch tests preserve the SAME arbitrary nonnegative raw test.
Their integral decomposition holds for any raw-state measure, hence
directly for the unchanged original scheduled joint measure, without
test measurability or finiteness. Measurability of each branch test is
derived whenever the original test is measurable.

For the actual slot-one dependent output joints, the two original raw
vectors are exactly the two supplied relative velocities. This is
derived from the original pair readers and the polynomial partner
readback, with all signed clocks, scalar fluxes and fixed flags intact.
No support, contact, clock gap, alignment or source-law premise is added.
The fixed-reference sphere transport and physical boundary gain remain
separate; no conditional fiber law is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNonserialCCRawHemispherePartition

open MeasureTheory Set HardSphere FixedTopContactSurface SlotZeroOutputJoint
open OpposedCCJointPairSource IncomingOMixedRawReadback NativeTwoPartnerBoundaryReadback
open scoped ENNReal

noncomputable section

/-- False selects the nonpositive halfspace; true selects its strict
positive complement. The two coordinates are literal original edge readers. -/
def rawHemisphereBranch {d : ℕ} (data : MoleculeData)
    (F G : data.incidence.Atom)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge) (n0 : CollisionNormal d) (choice : Bool × Bool) :
    Set (Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
  {state |
    (if choice.1 then
      0 < inner ℝ (n0 : Velocity d)
        ((state.1 bond).2 - (state.1 ((presentations F).topEdgeAtSlot 0)).2)
    else
      inner ℝ (n0 : Velocity d)
        ((state.1 bond).2 - (state.1 ((presentations F).topEdgeAtSlot 0)).2) ≤ 0) ∧
    (if choice.2 then
      0 < inner ℝ (n0 : Velocity d)
        ((state.1 ((presentations G).bottomEdgeAtSlot 1)).2 - (state.1 bond).2)
    else
      inner ℝ (n0 : Velocity d)
        ((state.1 ((presentations G).bottomEdgeAtSlot 1)).2 - (state.1 bond).2) ≤ 0)}

private theorem hemisphere_choice_unique {x : ℝ} {i j : Bool}
    (hi : if i then 0 < x else x ≤ 0)
    (hj : if j then 0 < x else x ≤ 0) : i = j := by
  cases i <;> cases j
  · rfl
  · exact (not_lt_of_ge hi hj).elim
  · exact (not_lt_of_ge hj hi).elim
  · rfl

/-- Measurable, disjoint and exhaustive original raw branches, with the
exact SAME-test four-term decomposition. The measure and test are arbitrary;
only the separate branch-test measurability conclusion asks for measurable T. -/
theorem raw_hemisphere_partition {d : ℕ} (data : MoleculeData)
    (F G : data.incidence.Atom)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge) (n0 : CollisionNormal d)
    (T : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (mu : Measure (Definition73AllEdgeRealAssociatedVariables d data.incidence)) :
    let branch := rawHemisphereBranch data F G presentations bond n0
    (∀ choice, MeasurableSet (branch choice)) ∧
    Pairwise (fun i j : Bool × Bool => Disjoint (branch i) (branch j)) ∧
    (∀ state, ∃ choice, state ∈ branch choice) ∧
    (Measurable T → ∀ choice, Measurable ((branch choice).indicator T)) ∧
    (∀ state, T state =
      ((branch (false, false)).indicator T state +
        (branch (false, true)).indicator T state) +
      ((branch (true, false)).indicator T state +
        (branch (true, true)).indicator T state)) ∧
    (∫⁻ state, T state ∂mu) =
      ((∫⁻ state, (branch (false, false)).indicator T state ∂mu) +
        ∫⁻ state, (branch (false, true)).indicator T state ∂mu) +
      ((∫⁻ state, (branch (true, false)).indicator T state ∂mu) +
        ∫⁻ state, (branch (true, true)).indicator T state ∂mu) := by
  classical
  let first : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ :=
    fun state => inner ℝ (n0 : Velocity d)
      ((state.1 bond).2 - (state.1 ((presentations F).topEdgeAtSlot 0)).2)
  let last : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ :=
    fun state => inner ℝ (n0 : Velocity d)
      ((state.1 ((presentations G).bottomEdgeAtSlot 1)).2 - (state.1 bond).2)
  let A := {state | first state ≤ 0}
  let B := {state | last state ≤ 0}
  let branch := rawHemisphereBranch data F G presentations bond n0
  have firstMeasurable : Measurable first := by
    dsimp only [first]
    fun_prop
  have lastMeasurable : Measurable last := by
    dsimp only [last]
    fun_prop
  have hA : MeasurableSet A := measurableSet_le firstMeasurable measurable_const
  have hB : MeasurableSet B := measurableSet_le lastMeasurable measurable_const
  have branchEq (choice : Bool × Bool) :
      branch choice = (if choice.1 then Aᶜ else A) ∩ (if choice.2 then Bᶜ else B) := by
    rcases choice with ⟨i, j⟩
    cases i <;> cases j
    · rfl
    · ext state
      change (first state ≤ 0 ∧ 0 < last state) ↔
        (first state ≤ 0 ∧ ¬ last state ≤ 0)
      rw [not_le]
    · ext state
      change (0 < first state ∧ last state ≤ 0) ↔
        (¬ first state ≤ 0 ∧ last state ≤ 0)
      rw [not_le]
    · ext state
      change (0 < first state ∧ 0 < last state) ↔
        (¬ first state ≤ 0 ∧ ¬ last state ≤ 0)
      rw [not_le, not_le]
  have branchMeasurable : ∀ choice, MeasurableSet (branch choice) := by
    rintro ⟨i, j⟩
    rw [branchEq]
    cases i <;> cases j
    · exact hA.inter hB
    · exact hA.inter hB.compl
    · exact hA.compl.inter hB
    · exact hA.compl.inter hB.compl
  have disjointBranches : Pairwise
      (fun i j : Bool × Bool => Disjoint (branch i) (branch j)) := by
    intro i j different
    apply Set.disjoint_left.mpr
    intro state hi hj
    exact different (Prod.ext (hemisphere_choice_unique hi.1 hj.1)
      (hemisphere_choice_unique hi.2 hj.2))
  have covering : ∀ state, ∃ choice, state ∈ branch choice := by
    intro state
    by_cases hi : first state ≤ 0
    · by_cases hj : last state ≤ 0
      · exact ⟨(false, false), hi, hj⟩
      · exact ⟨(false, true), hi, lt_of_not_ge hj⟩
    · by_cases hj : last state ≤ 0
      · exact ⟨(true, false), lt_of_not_ge hi, hj⟩
      · exact ⟨(true, true), lt_of_not_ge hi, lt_of_not_ge hj⟩
  refine ⟨branchMeasurable, disjointBranches, covering,
    fun hT choice => hT.indicator (branchMeasurable choice), ?_, ?_⟩
  · intro state
    change T state =
      ((branch (false, false)).indicator T state +
        (branch (false, true)).indicator T state) +
      ((branch (true, false)).indicator T state +
        (branch (true, true)).indicator T state)
    simp only [branchEq]
    by_cases hi : state ∈ A <;> by_cases hj : state ∈ B <;> simp [hi, hj]
  · rw [lintegral_indicator (branchMeasurable (false, false)),
      lintegral_indicator (branchMeasurable (false, true)),
      lintegral_indicator (branchMeasurable (true, false)),
      lintegral_indicator (branchMeasurable (true, true))]
    simp only [branchEq, Bool.false_eq_true, ↓reduceIte]
    have splitA := lintegral_add_compl (μ := mu.restrict A) T hB
    have splitAc := lintegral_add_compl (μ := mu.restrict Aᶜ) T hB
    rw [Measure.restrict_restrict hB, Measure.restrict_restrict hB.compl,
      Set.inter_comm B A, Set.inter_comm Bᶜ A] at splitA
    rw [Measure.restrict_restrict hB, Measure.restrict_restrict hB.compl,
      Set.inter_comm B Aᶜ, Set.inter_comm Bᶜ Aᶜ] at splitAc
    exact (lintegral_add_compl (μ := mu) T hA).symm.trans
      (congrArg₂ (· + ·) splitA.symm splitAc.symm)

/-- The two raw relative velocities of the literal original slot-one
decoder are exactly uF and uG. Both clock readbacks are retained; no
support, contact, fixed-shape, kind or positive-radius premise is needed. -/
theorem raw_relative_velocities_two_partner_readback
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
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (epsilon : ℝ) (initial : PhasePoint d) (timeF timeG : ℝ)
    (omega eta : CollisionNormal d) (a b : ℝ) (uF uG : Velocity d) :
    let first := outputJoint epsilon initial timeF omega
      (initial.2 + a • (omega : Velocity d) + uF)
      (initial.2 + a • (omega : Velocity d))
    let second := outputJoint epsilon first.2.1.2 timeG eta
      (first.2.1.2.2 + b • (eta : Velocity d) + uG)
      (first.2.1.2.2 + b • (eta : Velocity d))
    let state := terminalPairDecoder data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty schedule (first, second)
    (state.1 bond).2 - (state.1 ((presentations F).topEdgeAtSlot 0)).2 = uF ∧
      (state.1 ((presentations G).bottomEdgeAtSlot 1)).2 - (state.1 bond).2 = uG ∧
      state.2 F = timeF ∧ state.2 G = timeG := by
  let first := outputJoint epsilon initial timeF omega
    (initial.2 + a • (omega : Velocity d) + uF)
    (initial.2 + a • (omega : Velocity d))
  let second := outputJoint epsilon first.2.1.2 timeG eta
    (first.2.1.2.2 + b • (eta : Velocity d) + uG)
    (first.2.1.2.2 + b • (eta : Velocity d))
  let state := terminalPairDecoder data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty schedule (first, second)
  change (state.1 bond).2 - (state.1 ((presentations F).topEdgeAtSlot 0)).2 = uF ∧
    (state.1 ((presentations G).bottomEdgeAtSlot 1)).2 - (state.1 bond).2 = uG ∧
    state.2 F = timeF ∧ state.2 G = timeG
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
  have initialRead := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1.2)
    reads.2.1
  change (state.1 ((presentations F).topEdgeAtSlot 0)).2 = initial.2 at initialRead
  have sharedRead := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2) reads.1
  change (state.1 ((presentations F).bottomEdgeAtSlot 1)).2 = first.2.1.2.2 at sharedRead
  rw [firstBond] at sharedRead
  have terminalRead := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2)
    reads.2.2.2.1
  change (state.1 ((presentations G).bottomEdgeAtSlot 1)).2 = second.2.1.2.2 at terminalRead
  have firstVelocity : first.2.1.2.2 = initial.2 + uF :=
    congrArg Prod.snd (bottomSecond_outputJoint_partner epsilon initial timeF omega a uF)
  have secondVelocity : second.2.1.2.2 = first.2.1.2.2 + uG :=
    congrArg Prod.snd (bottomSecond_outputJoint_partner epsilon first.2.1.2 timeG eta b uG)
  refine ⟨?_, ?_, reads.2.2.1, reads.2.2.2.2.2⟩
  · rw [sharedRead, initialRead, firstVelocity, add_sub_cancel_left]
  · rw [terminalRead, sharedRead, secondVelocity, add_sub_cancel_left]

end

end Boltzmann.Molecule.OriginalNonserialCCRawHemispherePartition

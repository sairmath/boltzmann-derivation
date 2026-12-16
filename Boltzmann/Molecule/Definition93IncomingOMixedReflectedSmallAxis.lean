module

public import Boltzmann.Molecule.Definition93IncomingOMixedContactWitness
public import Boltzmann.Molecule.Definition93IncomingOMixedFixedPairVolume
public import Boltzmann.Molecule.Definition93OriginalTwoTopSerialReflectedSmallAxis
public import Boltzmann.Molecule.Definition93OriginalTwoTopReflectedSmallAxis
public import Boltzmann.Molecule.Definition92ActualVelocityPairReadbacks

/-!
# Actual incoming mixed support in the reflected small-axis branch



Locked arXiv:2408.07818v3, Proposition 9.3(1), complete printed pages
78--79, especially the deduction from (9.22) and the two contacts (9.29).

The original fixed labels remain F.top0/G.bottom1. For either literal
F.bottom bond slot, a nonzero actual G=O fiber supplies ONE complete
original state on which the SAME Q is nonzero. Its original D, raw small
axis and literal alternative force the original time gap. The first
contact is derived by the existing actual reflected C-output lemmas;
the second contact and both signed clocks come from that one G witness.

The selected original velocity gap is bounded by
(3 + max(1,ellHi)*tau) * epsilon^(1-2*upsilon). For slot zero this gives
the normal scalar bound, and for slot one the perpendicular projection
bound, with no union factor. Only local velocities and clocks in the
angular parametrization are reflected; the original domain is unchanged.

No Q measurability, supplied contact, alignment, source law, AE, L1,
speed box or positive-dimension premise is used. This necessary support
implication is not a volume/source gain or a physical conditional-fiber
identification. The local output uses the actual F kind, specialized by
hC, rather than changing any original fixed flag or incidence label.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.IncomingOMixedReflectedSmallAxis

open Classical MeasureTheory
open IncomingOMixedTopChart IncomingOMixedFixedPairVolume OrientedTwoAtomSchedule
open BackwardPrefixBase BackwardPrefixSuccessor TerminalFixedTopRawSurface
open CollisionJointReversal
open scoped ENNReal InnerProductSpace

noncomputable section

private theorem reflected_selected_velocity_le
    {M : RawIncidence} {d : ℕ}
    (layers : LayerData M) (tau : PositiveLayerWidth) (first second : M.Atom)
    (times : Definition73RealAtomTimes M)
    (domain : times ∈ definition73RealAssociatedTimeDomain layers tau)
    {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (z₁ z₇ : PhasePoint d) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d)
    (phase : PhasePoint d) (slot : Fin 2) (upsilon : ℝ) (hupsilon : 0 ≤ upsilon)
    (member :
      let reflected : PhasePoint d := (z₁.1, -z₁.2)
      let partner : PhasePoint d :=
        (reflected.1 + (-times first) • (reflected.2 - v₂) -
          epsilon • (omega : Velocity d), v₂)
      phase = definition73PhasePairAtSlot
        (definition73SerialOutput .C epsilon (-times first, (reflected, partner))) slot)
    (contact : ‖phase.1 - z₇.1 + times second • (-phase.2 - z₇.2)‖ ≤ epsilon)
    (axis : ‖z₁.1 - z₇.1 + (-times first) • (-z₁.2 - -z₇.2)‖ <
      epsilon ^ (1 - upsilon) / 2)
    (speed :
      (2 * max 1 (max 1 (layers.bounds.ellHi : ℝ) * (tau.1 : ℝ))) *
        ‖z₁.2 - z₇.2‖ < epsilon ^ (1 - upsilon))
    (alternative : epsilon ^ (1 - upsilon) ≤
        max ‖z₁.1 - z₇.1‖ ‖z₁.2 - z₇.2‖ ∨
      epsilon ^ upsilon ≤ |times first - times second|) :
    epsilon ^ upsilon ≤ |times first - times second| ∧
      ‖-phase.2 - z₁.2‖ ≤
        (3 + max 1 (layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)) *
          epsilon ^ (1 - 2 * upsilon) := by
  fin_cases slot
  · exact OriginalTwoTopSerialReflectedSmallAxis.original_relative_velocity_le_of_reflected_C_small_axis
      layers tau first second times domain he heOne z₁ z₇ omega v₂ phase upsilon hupsilon
      (by simpa [definition73PhasePairAtSlot] using member) contact axis speed alternative
  · exact OriginalTwoTopReflectedSmallAxis.original_relative_velocity_le_of_reflected_C_small_axis
      layers tau first second times domain he heOne z₁ z₇ omega v₂ phase upsilon hupsilon
      (by simpa [definition73PhasePairAtSlot] using member) contact axis speed alternative

private theorem projections_of_selected_velocity_gap
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (z₁ : PhasePoint d) (time : ℝ) (omega : HardSphere.CollisionNormal d)
    (v₂ : Velocity d) (slot : Fin 2) (delta : ℝ) :
    let output := definition73SerialOutput .C epsilon
      (time, (z₁,
        (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)))
    ‖z₁.2 - (definition73PhasePairAtSlot output slot).2‖ ≤ delta →
      (slot = 0 → |⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ| ≤ delta) ∧
      (slot = 1 → ‖(z₁.2 - v₂) -
        ⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)‖ ≤ delta) := by
  let output := definition73SerialOutput .C epsilon
    (time, (z₁,
      (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)))
  dsimp only
  intro gap
  have pairs := ActualVelocityPairReadbacks.serialOutput_C_angular_remaining_velocity_pairs
    he z₁ time omega v₂
  constructor
  · intro first
    subst slot
    change ‖z₁.2 - output.1.2‖ ≤ delta at gap
    have normal : ‖z₁.2 - output.1.2‖ =
        |⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ| :=
      pairs.2.2.1.symm.trans pairs.2.2.2.1
    rw [← normal]
    exact gap
  · intro second
    subst slot
    change ‖z₁.2 - output.2.2‖ ≤ delta at gap
    have transverse : ‖z₁.2 - output.2.2‖ =
        ‖(z₁.2 - v₂) -
          ⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)‖ :=
      pairs.1.symm.trans pairs.2.1
    rw [← transverse]
    exact gap

/-- One nonzero actual inner fiber forces the original gap and the exact
selected C velocity constraint, without a supplied contact or readback.
Both projection alternatives retain the same original support witness. -/
theorem original_gap_and_velocity_constraints_of_inner_ne_zero
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot slot = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hC : data.incidence.atomKind F = .C) (hO : data.incidence.atomKind G = .O)
    {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (upsilon : ℝ) (hupsilon : 0 ≤ upsilon) (tau : PositiveLayerWidth)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
      ‖(state.1 ((presentations F).topEdgeAtSlot 0)).1 -
          (state.1 ((presentations G).bottomEdgeAtSlot 1)).1 +
        state.2 F • ((state.1 ((presentations F).topEdgeAtSlot 0)).2 -
          (state.1 ((presentations G).bottomEdgeAtSlot 1)).2)‖ <
        epsilon ^ (1 - upsilon) / 2 ∧
      (epsilon ^ (1 - upsilon) ≤
        max ‖(state.1 ((presentations F).topEdgeAtSlot 0)).1 -
            (state.1 ((presentations G).bottomEdgeAtSlot 1)).1‖
          ‖(state.1 ((presentations F).topEdgeAtSlot 0)).2 -
            (state.1 ((presentations G).bottomEdgeAtSlot 1)).2‖ ∨
        epsilon ^ upsilon ≤ |state.2 F - state.2 G|))
    (s : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
    let hp := wellFormed.linePathWellFormed
    let two := atomCount_eq_two F G different exhaustive
    let first := Fin.cast two.symm (0 : Fin 2)
    let last := Fin.cast two.symm (1 : Fin 2)
    let firstOwners := actualBottomOwnerPair schedule presentations first
    let lastOwners := actualBottomOwnerPair schedule presentations last
    let topChart := originalTopTripleChart data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty d
    let fixedPair := (fixedPairChart data wellFormed F G presentations fixed_shape d) fixed
    let reflected : PhasePoint d := (fixedPair.1.1, -fixedPair.1.2)
    let partner : PhasePoint d :=
      (reflected.1 + s • (reflected.2 - v₂) - epsilon • (omega : Velocity d), v₂)
    let output := definition73SerialOutput (data.incidence.atomKind F) epsilon
      (s, (reflected, partner))
    let selected := definition73PhasePairAtSlot output slot
    let bottomF := reversePair output
    let top := topChart.symm (fixedPair.1, ((partner.1, -partner.2), fixedPair.2))
    let previous := Function.update (Function.update top lastOwners.1 bottomF.1)
      lastOwners.2 bottomF.2
    let sharedPair := (definition73PhasePairAtSlot bottomF slot, fixedPair.2)
    let decode := fun backG : ℝ × (PhasePoint d × PhasePoint d) =>
      terminalRawChart schedule hp presentations last two.symm
        (definition73GrowingHistoryAppend 1
          (definition73GrowingHistoryAppend 0
            (backwardZeroHistory hp
              (Function.update (Function.update previous firstOwners.1 backG.2.1)
                firstOwners.2 backG.2.2), (sharedPair, backG.1)),
            ((fixedPair.1, (partner.1, -partner.2)), -s)))
    let T : ℝ := max 1 (data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)
    let delta : ℝ := (3 + T) * epsilon ^ (1 - 2 * upsilon)
    (2 * max 1 T) * ‖fixedPair.1.2 - fixedPair.2.2‖ < epsilon ^ (1 - upsilon) →
    (∫⁻ backG, Q (decode backG)
      ∂definition73RegularContactKernel d (data.incidence.atomKind G) (epsilon, sharedPair)) ≠ 0 →
      ∃ time : ℝ, let state := decode (time, sharedPair)
        Q state ≠ 0 ∧
        state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
        state.2 F = -s ∧ state.2 G = time ∧
        state.1 ((presentations F).topEdgeAtSlot 0) = fixedPair.1 ∧
        state.1 ((presentations G).bottomEdgeAtSlot 1) = fixedPair.2 ∧
        epsilon ^ upsilon ≤ |state.2 F - state.2 G| ∧
        ‖-selected.2 - fixedPair.1.2‖ ≤ delta ∧
        (slot = 0 → |⟪reflected.2 - v₂, (omega : Velocity d)⟫_ℝ| ≤ delta) ∧
        (slot = 1 → ‖(reflected.2 - v₂) -
          ⟪reflected.2 - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)‖ ≤ delta) := by
  let hp := wellFormed.linePathWellFormed
  let two := atomCount_eq_two F G different exhaustive
  let first := Fin.cast two.symm (0 : Fin 2)
  let last := Fin.cast two.symm (1 : Fin 2)
  let firstOwners := actualBottomOwnerPair schedule presentations first
  let lastOwners := actualBottomOwnerPair schedule presentations last
  let topChart := originalTopTripleChart data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty d
  let fixedPair := (fixedPairChart data wellFormed F G presentations fixed_shape d) fixed
  let reflected : PhasePoint d := (fixedPair.1.1, -fixedPair.1.2)
  let partner : PhasePoint d :=
    (reflected.1 + s • (reflected.2 - v₂) - epsilon • (omega : Velocity d), v₂)
  let output := definition73SerialOutput (data.incidence.atomKind F) epsilon
    (s, (reflected, partner))
  let selected := definition73PhasePairAtSlot output slot
  let bottomF := reversePair output
  let top := topChart.symm (fixedPair.1, ((partner.1, -partner.2), fixedPair.2))
  let previous := Function.update (Function.update top lastOwners.1 bottomF.1)
    lastOwners.2 bottomF.2
  let sharedPair := (definition73PhasePairAtSlot bottomF slot, fixedPair.2)
  let decode := fun backG : ℝ × (PhasePoint d × PhasePoint d) =>
    terminalRawChart schedule hp presentations last two.symm
      (definition73GrowingHistoryAppend 1
        (definition73GrowingHistoryAppend 0
          (backwardZeroHistory hp
            (Function.update (Function.update previous firstOwners.1 backG.2.1)
              firstOwners.2 backG.2.2), (sharedPair, backG.1)),
          ((fixedPair.1, (partner.1, -partner.2)), -s)))
  let T : ℝ := max 1 (data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)
  let delta : ℝ := (3 + T) * epsilon ^ (1 - 2 * upsilon)
  dsimp only
  intro small_speed nonzero
  change (2 * max 1 T) * ‖fixedPair.1.2 - fixedPair.2.2‖ <
    epsilon ^ (1 - upsilon) at small_speed
  change (∫⁻ backG, Q (decode backG)
    ∂definition73RegularContactKernel d (data.incidence.atomKind G) (epsilon, sharedPair)) ≠ 0
    at nonzero
  have witness :=
    IncomingOMixedContactWitness.exists_original_O_contact_witness_of_inner_integral_ne_zero
      data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
      firstBond secondBond noEmpty schedule hO epsilon
      (fixedPair.1, ((partner.1, -partner.2), fixedPair.2)) bottomF (-s) Q
  obtain ⟨time, _strict, _radius, reads⟩ := witness nonzero
  let state := decode (time, sharedPair)
  change Q state ≠ 0 ∧
    (presentations F).incomingPhasePair state.1 = bottomF ∧
    (presentations F).outgoingPhasePair state.1 =
      (fixedPair.1, (partner.1, -partner.2)) ∧
    state.2 F = -s ∧
    (presentations G).incomingPhasePair state.1 = sharedPair ∧
    (presentations G).outgoingPhasePair state.1 = sharedPair ∧
    state.2 G = time ∧
    state.1 ((presentations F).topEdgeAtSlot 0) = fixedPair.1 ∧
    state.1 ((presentations G).bottomEdgeAtSlot 1) = fixedPair.2 ∧
    ‖sharedPair.1.1 - sharedPair.2.1 +
      state.2 G • (sharedPair.1.2 - sharedPair.2.2)‖ = epsilon at reads
  obtain ⟨qNonzero, _incomingF, _outgoingF, timeF, _incomingG, _outgoingG, timeG,
    firstRead, lastRead, contact⟩ := reads
  obtain ⟨domain, axis, alternative⟩ := support state qNonzero
  rw [firstRead, lastRead] at axis alternative
  have selectedReversal : definition73PhasePairAtSlot bottomF slot =
      (selected.1, -selected.2) := by
    fin_cases slot <;> rfl
  have secondContact :
      ‖selected.1 - fixedPair.2.1 +
        state.2 G • (-selected.2 - fixedPair.2.2)‖ ≤ epsilon := by
    change ‖(definition73PhasePairAtSlot bottomF slot).1 - fixedPair.2.1 +
      state.2 G • ((definition73PhasePairAtSlot bottomF slot).2 - fixedPair.2.2)‖ = epsilon
      at contact
    rw [selectedReversal] at contact
    exact contact.le
  have axisVector : fixedPair.1.1 - fixedPair.2.1 +
      (-state.2 F) • (-fixedPair.1.2 - -fixedPair.2.2) =
      fixedPair.1.1 - fixedPair.2.1 + state.2 F • (fixedPair.1.2 - fixedPair.2.2) := by
    module
  have smallAxis : ‖fixedPair.1.1 - fixedPair.2.1 +
      (-state.2 F) • (-fixedPair.1.2 - -fixedPair.2.2)‖ < epsilon ^ (1 - upsilon) / 2 := by
    simpa only [axisVector] using axis
  have member : selected = definition73PhasePairAtSlot
      (definition73SerialOutput .C epsilon
        (-state.2 F, (reflected,
          (reflected.1 + (-state.2 F) • (reflected.2 - v₂) -
            epsilon • (omega : Velocity d), v₂)))) slot := by
    rw [timeF, neg_neg]
    simp only [selected, output, hC, partner]
  have gained := reflected_selected_velocity_le data.layers tau F G state.2 domain
    he heOne fixedPair.1 fixedPair.2 omega v₂ selected slot upsilon hupsilon
    member secondContact smallAxis small_speed alternative
  have velocityVector : -selected.2 - fixedPair.1.2 = reflected.2 - selected.2 := by
    dsimp only [reflected]
    module
  have localGap : ‖reflected.2 - selected.2‖ ≤ delta := by
    simpa only [velocityVector] using gained.2
  have actualCGap : ‖reflected.2 - (definition73PhasePairAtSlot
      (definition73SerialOutput .C epsilon (s, (reflected, partner))) slot).2‖ ≤ delta := by
    simpa only [selected, output, hC] using localGap
  have projections := projections_of_selected_velocity_gap he reflected s omega v₂ slot delta
    actualCGap
  exact ⟨time, qNonzero, domain, timeF, timeG, firstRead, lastRead,
    gained.1, gained.2, projections.1, projections.2⟩

end

end Boltzmann.Molecule.IncomingOMixedReflectedSmallAxis

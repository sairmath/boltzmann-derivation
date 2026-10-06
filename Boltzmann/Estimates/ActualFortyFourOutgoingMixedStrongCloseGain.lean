module

public import Boltzmann.Estimates.OutgoingMixedStrongCloseJointBound
public import Boltzmann.Molecule.ActualFortyFourFixedCarriers
public import Boltzmann.Molecule.FixedEndMarkMoleculeData
public import Boltzmann.Molecule.Definition73SharedBondReadAfterWrite
public import Boltzmann.Molecule.FixedEndMarkOriginalTimeDomain
public import Boltzmann.Molecule.FixedEndMarkNormalization
public import Boltzmann.Molecule.Definition93TwoAtomSevenEdgeNoEmpty
public import Boltzmann.Estimates.StrongCloseNormalizedVolume

/-!
# The actual outgoing-mixed whole-{44} strong-close joint bound and gain


Locked arXiv:2408.07818v3, Proposition 9.3(3), printed78--79/83.
The literal outgoing-mixed pair is F.bottom0 and G.top1, with the unique
bond F.top(slot) = G.bottom0. G is O and F may have either kind.

Whole-{44} proves fullness; actual port incidence and the unique bond
prove the selected labels are distinct free nonempty ends. The literal
two-atom/seven-edge hypothesis, not fullness alone, removes empty edges.
The existing marked-data construction derives well-formedness and the
exact fixed carrier, preserving layers, schedules, branch presentations,
all original edge labels and signed clocks.

The SAME original Q is tested against the actual marked regular JOINT
source. Its proved equality with the original JOINT source transfers
raw L1 and the finite pair-volume bound. The crude coefficient K contains
B exactly once; the original normalization contributes the inverse
two-end factor exactly once. The final bound retains every real support
exponent and all five native velocity/endpoint-ball constants.

No endpoint admissibility, marked regularity, no-empty, source identity,
source L1, far/time-gap or gained-case premise is supplied. Original
all-edge velocity and strict-time support remain explicit. This proves
the outgoing-mixed regular-joint orientation, not all orientations or a
physical Delta identification or the complete Proposition9.3/Section6.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFortyFourOutgoingMixedStrongCloseGain

open Classical MeasureTheory
open FixedEndMarkMoleculeData FixedEndMarkRegularSource
open StrongClosePhasePairVolume
open scoped ENNReal

noncomputable section

private theorem free_of_full_incident_nonbond {M : RawIncidence}
    (path : M.LinePathWellFormed) (full : M.IsFull)
    (atom : M.Atom) (side : Side) (edge : M.Edge)
    (incident : M.EdgeAtAtomOnSide atom side edge)
    (nonbond : M.edgeForm edge ≠ .bond) :
    M.edgeForm edge = .nonemptyEnd .free := by
  cases form : M.edgeForm edge with
  | bond => exact False.elim (nonbond form)
  | nonemptyEnd status =>
      cases status with
      | free => rfl
      | fixed =>
          exact False.elim ((M.isFull_iff_no_fixedEnd.mp full) edge form)
  | emptyEnd =>
      exact False.elim
        (path.not_edgeAtAtomOnSide_of_emptyEnd form atom side incident)

private theorem outgoing_mixed_free_and_distinct
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (shape : data.incidence.PieceIsFortyFour Finset.univ Finset.univ)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (uniqueBond : ∀ edge, data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).topEdgeAtSlot slot = bond)
    (secondBond : (presentations G).bottomEdgeAtSlot 0 = bond) :
    data.incidence.edgeForm ((presentations F).bottomEdgeAtSlot 0) =
        .nonemptyEnd .free ∧
      data.incidence.edgeForm ((presentations G).topEdgeAtSlot 1) =
        .nonemptyEnd .free ∧
      (presentations F).bottomEdgeAtSlot 0 ≠ (presentations G).topEdgeAtSlot 1 := by
  have full := ActualFortyFourFixedCarriers.full_of_whole_shape data.incidence
    wellFormed.linePathWellFormed wellFormed.atomsHaveTwoTopPorts
    wellFormed.atomsHaveTwoBottomPorts shape
  have firstNonbond :
      data.incidence.edgeForm ((presentations F).bottomEdgeAtSlot 0) ≠ .bond := by
    intro form
    have same : (presentations F).bottomEdgeAtSlot 0 =
        (presentations G).bottomEdgeAtSlot 0 :=
      (uniqueBond _ form).trans secondBond.symm
    have lastIncident := (presentations G).bottomEdgeAtSlot_incidence (0 : Fin 2)
    rw [← same] at lastIncident
    exact different (wellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
      ((presentations F).bottomEdgeAtSlot_incidence 0) lastIncident)
  have lastNonbond :
      data.incidence.edgeForm ((presentations G).topEdgeAtSlot 1) ≠ .bond := by
    intro form
    have same : (G, (1 : Fin 2)) = (F, slot) :=
      RawIncidence.definition73TopEdgeAtSlot_injective wellFormed.linePathWellFormed
        presentations ((uniqueBond _ form).trans firstBond.symm)
    exact different (congrArg Prod.fst same).symm
  have firstFree := free_of_full_incident_nonbond wellFormed.linePathWellFormed
    full F .bottom _ ((presentations F).bottomEdgeAtSlot_incidence 0) firstNonbond
  have lastFree := free_of_full_incident_nonbond wellFormed.linePathWellFormed
    full G .top _ ((presentations G).topEdgeAtSlot_incidence 1) lastNonbond
  refine ⟨firstFree, lastFree, ?_⟩
  intro equal
  have endMember := (data.incidence.mem_endEdges _).mpr (Or.inl lastFree)
  have top : data.incidence.IsTopEnd ((presentations G).topEdgeAtSlot 1) := by
    exact (data.incidence.isTopEnd_iff _).mpr
      ⟨endMember, Or.inr ⟨(presentations G).topPortAtSlot 1,
        (data.incidence.mem_portsOfEdge _ _).mpr rfl,
        ((data.incidence.mem_topPortsAt G _).mp
          ((presentations G).topPortAtSlot_mem 1)).2⟩⟩
  have nonempty :
      data.incidence.edgeForm ((presentations G).topEdgeAtSlot 1) ≠ .emptyEnd := by
    rw [lastFree]
    simp
  have incidence := (presentations F).bottomEdgeAtSlot_incidence (0 : Fin 2)
  rw [equal] at incidence
  exact wellFormed.linePathWellFormed.not_edgeAtAtomOnSide_bottom_of_topEnd
    top nonempty F incidence

/-- The SAME original whole-{44} outgoing-mixed joint source inherits the
actual marked bound, with both endpoint admissibility and absence of
empty edges derived and exactly one inverse two-end normalization. -/
theorem integrable_and_abs_original_jointIntegral_le_marked_pair_volume
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (shape : data.incidence.PieceIsFortyFour Finset.univ Finset.univ)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ original : data.incidence.Atom, original = F ∨ original = G)
    (seven : data.incidence.edgeCount = 7)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).topEdgeAtSlot slot = bond)
    (secondBond : (presentations G).bottomEdgeAtSlot 0 = bond)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hO : data.incidence.atomKind G = .O)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth) (center : Position d) (Rbox r Rv B : ℝ)
    (hRv : 0 ≤ Rv)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ Rv) ∧
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (pairSupport : ∀ state, Q state ≠ 0 →
      (state.1 ((presentations F).bottomEdgeAtSlot 0),
        state.1 ((presentations G).topEdgeAtSlot 1)) ∈ pairRegion d center Rbox r) :
    let source := schedule.definition73ScheduledRegularJointMeasure presentations epsilon
    let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
    let ratio := epsilon ^ (-((d - 1 : ℕ) : ℤ) * 2)
    let K := (ENNReal.ofReal (2 * Rv) * ENNReal.ofReal B) *
      (HardSphere.collisionSphereMeasure d Set.univ *
        volume (Metric.closedBall (0 : Velocity d) Rv)) * ENNReal.ofReal (tau.1 : ℝ)
    let regionVolume := (volume : Measure (PhasePoint d × PhasePoint d))
      (pairRegion d center Rbox r)
    Integrable Q source ∧
      ENNReal.ofReal factor * (∫⁻ state, ENNReal.ofReal |Q state| ∂source) ≤
        ENNReal.ofReal ratio * (K * regionVolume) ∧
      |factor * ∫ state, Q state ∂source| ≤
        (ENNReal.ofReal ratio * (K * regionVolume)).toReal := by
  obtain ⟨firstFree, lastFree, endDifferent⟩ :=
    outgoing_mixed_free_and_distinct data wellFormed shape F G different presentations slot bond
      uniqueBond firstBond secondBond
  let marks : Finset data.incidence.Edge :=
    {(presentations F).bottomEdgeAtSlot 0, (presentations G).topEdgeAtSlot 1}
  have free : ∀ edge ∈ marks,
      data.incidence.edgeForm edge = .nonemptyEnd .free := by
    intro edge member
    change edge ∈ ({(presentations F).bottomEdgeAtSlot 0,
      (presentations G).topEdgeAtSlot 1} : Finset data.incidence.Edge) at member
    simp only [Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with rfl | rfl
    · exact firstFree
    · exact lastFree
  let marked := markedData data marks free
  have markedWF : marked.WellFormed :=
    markedData_wellFormed data marks free wellFormed
  have fixedShape : ∀ edge : marked.incidence.Edge,
      edge ∈ marked.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1 := by
    intro edge
    change edge ∈ (data.incidence.withFixedEndMarks marks).fixedEndEdges ↔ _
    exact ActualFortyFourFixedCarriers.marked_fixed_iff data.incidence
      wellFormed.linePathWellFormed wellFormed.atomsHaveTwoTopPorts
      wellFormed.atomsHaveTwoBottomPorts shape
      ((presentations F).bottomEdgeAtSlot 0) ((presentations G).topEdgeAtSlot 1) edge
  have two : data.incidence.atomCount = 2 :=
    OrientedTwoAtomSchedule.atomCount_eq_two F G different exhaustive
  have noEmpty := TwoAtomSevenEdgeNoEmpty.no_empty_of_two_atoms_seven_edges
    data.incidence wellFormed.linePathWellFormed wellFormed.atomsHaveTwoTopPorts
    wellFormed.atomsHaveTwoBottomPorts two seven bond bondForm uniqueBond
  let markedPresentations : marked.incidence.Definition73AtomBranchPresentationFamily :=
    fun atom => markedPresentation marks (presentations atom)
  let markedOrder : marked.incidence.Definition73AtomLinearization :=
    markedSchedule marks free schedule
  have bondIff (edge : data.incidence.Edge) :
      marked.incidence.edgeForm edge = .bond ↔ data.incidence.edgeForm edge = .bond := by
    change (if edge ∈ marks then EdgeForm.nonemptyEnd .fixed else data.incidence.edgeForm edge) =
      .bond ↔ data.incidence.edgeForm edge = .bond
    by_cases member : edge ∈ marks
    · simp only [ite_eq_left member, free edge member, reduceCtorEq]
    · simp only [ite_eq_right member]
  have markedBond : marked.incidence.edgeForm bond = .bond :=
    (bondIff bond).mpr bondForm
  have markedUnique : ∀ edge : marked.incidence.Edge,
      marked.incidence.edgeForm edge = .bond → edge = bond :=
    fun edge form => uniqueBond edge ((bondIff edge).mp form)
  have markedNoEmpty : ∀ edge : marked.incidence.Edge,
      marked.incidence.edgeForm edge ≠ .emptyEnd := by
    intro edge
    change (if edge ∈ marks then EdgeForm.nonemptyEnd .fixed else data.incidence.edgeForm edge) ≠
      .emptyEnd
    by_cases member : edge ∈ marks
    · simp only [ite_eq_left member, ne_eq, reduceCtorEq, not_false_eq_true]
    · simpa only [ite_eq_right member] using noEmpty edge
  have markedSupport : ∀ state, Q state ≠ 0 →
      (∀ edge : marked.incidence.Edge, ‖(state.1 edge).2‖ ≤ Rv) ∧
      state.2 ∈ definition73RealAssociatedTimeDomain marked.layers tau := by
    intro state nonzero
    have original := support state nonzero
    refine ⟨original.1, ?_⟩
    rw [FixedEndMarkOriginalTimeDomain.realTimeDomain_eq data marks free tau]
    exact original.2
  have markedFacts :=
    OutgoingMixedStrongCloseJointBound.integrable_and_abs_normalized_jointIntegral_le_pair_volume
      marked markedWF F G different exhaustive markedPresentations slot bond markedBond markedUnique
      firstBond secondBond fixedShape markedNoEmpty markedOrder hO hd he tau center Rbox r Rv B
      hRv Q hQ bound markedSupport pairSupport
  let source := schedule.definition73ScheduledRegularJointMeasure (d := d)
    presentations epsilon
  have sourceEq :
      markedOrder.definition73ScheduledRegularJointMeasure markedPresentations epsilon =
        source :=
    scheduledRegularJointMeasure_eq marks free schedule presentations epsilon
  let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
  let markedFactor := definition73AssociatedEpsilonFactor d marked.incidence epsilon
  let ratio := epsilon ^ (-((d - 1 : ℕ) : ℤ) * 2)
  let K := (ENNReal.ofReal (2 * Rv) * ENNReal.ofReal B) *
    (HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall (0 : Velocity d) Rv)) * ENNReal.ofReal (tau.1 : ℝ)
  let regionVolume := (volume : Measure (PhasePoint d × PhasePoint d))
    (pairRegion d center Rbox r)
  have actualFacts : Integrable Q source ∧
      ENNReal.ofReal markedFactor * (∫⁻ state, ENNReal.ofReal |Q state| ∂source) ≤
        K * regionVolume ∧
      |markedFactor * ∫ state, Q state ∂source| ≤ (K * regionVolume).toReal := by
    rw [← sourceEq]
    exact markedFacts
  have normalization : factor = ratio * markedFactor :=
    FixedEndMarkNormalization.twoFreeEnds_originalFactor_eq d data.incidence
      ((presentations F).bottomEdgeAtSlot 0) ((presentations G).topEdgeAtSlot 1)
      endDifferent firstFree lastFree he.ne'
  have ratioPositive : 0 < ratio := zpow_pos he _
  refine ⟨actualFacts.1, ?_, ?_⟩
  · change ENNReal.ofReal factor * (∫⁻ state, ENNReal.ofReal |Q state| ∂source) ≤
      ENNReal.ofReal ratio * (K * regionVolume)
    rw [normalization, ENNReal.ofReal_mul ratioPositive.le, mul_assoc]
    exact mul_le_mul_right actualFacts.2.1 (ENNReal.ofReal ratio)
  · change |factor * ∫ state, Q state ∂source| ≤
      (ENNReal.ofReal ratio * (K * regionVolume)).toReal
    calc
      _ = ratio * |markedFactor * ∫ state, Q state ∂source| := by
        rw [normalization, mul_assoc, abs_mul, abs_of_pos ratioPositive]
      _ ≤ ratio * (K * regionVolume).toReal :=
        mul_le_mul_of_nonneg_left actualFacts.2.2 ratioPositive.le
      _ = _ := by simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal ratioPositive.le]


private theorem coefficient_eq {d : ℕ} (hd : 0 < d)
    {L : ℝ} (hL : 0 < L) (Cstar B : ℝ) (hB : 0 ≤ B)
    (tau : PositiveLayerWidth) :
    (((ENNReal.ofReal (2 * L ^ Cstar) * ENNReal.ofReal B) *
      (HardSphere.collisionSphereMeasure d Set.univ *
        volume (Metric.closedBall (0 : Velocity d) (L ^ Cstar))) *
      ENNReal.ofReal (tau.1 : ℝ)).toReal *
      ((Estimates.euclideanBallVolumeConstant d).toReal ^ 4 *
        L ^ (2 * (d : ℝ) * Cstar))) =
      (2 * B * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (Estimates.euclideanBallVolumeConstant d).toReal ^ 5) *
      L ^ ((3 * (d : ℝ) + 1) * Cstar) := by
  haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have radius : 0 ≤ L ^ Cstar := Real.rpow_nonneg hL.le _
  have widthNonnegative : 0 ≤ (tau.1 : ℝ) := by exact_mod_cast tau.2.le
  have ball : (volume (Metric.closedBall (0 : Velocity d) (L ^ Cstar))).toReal =
      (Estimates.euclideanBallVolumeConstant d).toReal * L ^ ((d : ℝ) * Cstar) := by
    rw [EuclideanSpace.volume_closedBall (Fin d) (0 : Velocity d) (L ^ Cstar),
      Fintype.card_fin]
    change ((ENNReal.ofReal (L ^ Cstar)) ^ d *
      Estimates.euclideanBallVolumeConstant d).toReal = _
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal radius,
      ← Real.rpow_mul_natCast hL.le Cstar d, mul_comm Cstar (d : ℝ)]
    exact mul_comm _ _
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB,
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) radius),
    ENNReal.toReal_ofReal widthNonnegative, ball]
  have powers : L ^ ((3 * (d : ℝ) + 1) * Cstar) =
      L ^ Cstar * L ^ ((d : ℝ) * Cstar) * L ^ (2 * (d : ℝ) * Cstar) := by
    rw [show (3 * (d : ℝ) + 1) * Cstar =
      (Cstar + (d : ℝ) * Cstar) + 2 * (d : ℝ) * Cstar by ring]
    simp only [Real.rpow_add hL]
  rw [powers]
  ring

/-- The actual outgoing-mixed whole-{44} source gains the printed epsilon
power with G of kind O, either F kind, the SAME signed Q and every
real support exponent. All native constants remain explicit. -/
theorem integrable_and_abs_original_jointIntegral_le_upsilon
    {d : ℕ} (hd : 2 ≤ d) (data : MoleculeData) (wellFormed : data.WellFormed)
    (shape : data.incidence.PieceIsFortyFour Finset.univ Finset.univ)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ original : data.incidence.Atom, original = F ∨ original = G)
    (seven : data.incidence.edgeCount = 7)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).topEdgeAtSlot slot = bond)
    (secondBond : (presentations G).bottomEdgeAtSlot 0 = bond)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hO : data.incidence.atomKind G = .O)
    {epsilon L : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1) (hL : 0 < L)
    (tau : PositiveLayerWidth) (center : Position d) (Cstar upsilon B : ℝ)
    (hupsilon : 0 < upsilon ∧ upsilon < 1 / (4 * (d : ℝ)))
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ L ^ Cstar) ∧
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (pairSupport : ∀ state, Q state ≠ 0 →
      (state.1 ((presentations F).bottomEdgeAtSlot 0),
        state.1 ((presentations G).topEdgeAtSlot 1)) ∈
          pairRegion d center (L ^ Cstar) (epsilon ^ (1 - upsilon))) :
    let source := schedule.definition73ScheduledRegularJointMeasure presentations epsilon
    let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
    Integrable Q source ∧
      |factor * ∫ state, Q state ∂source| ≤
        (2 * B * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
          (Estimates.euclideanBallVolumeConstant d).toReal ^ 5) *
        L ^ ((3 * (d : ℝ) + 1) * Cstar) * epsilon ^ upsilon := by
  have dimension : 0 < d := by omega
  have radius : 0 ≤ L ^ Cstar := Real.rpow_nonneg hL.le _
  have hB : 0 ≤ B := (abs_nonneg (Q (0, 0))).trans (bound (0, 0))
  have actual :=
    integrable_and_abs_original_jointIntegral_le_marked_pair_volume
      data wellFormed shape F G different exhaustive seven presentations slot bond bondForm uniqueBond
      firstBond secondBond schedule hO dimension he tau center (L ^ Cstar)
      (epsilon ^ (1 - upsilon)) (L ^ Cstar) B radius Q hQ bound support pairSupport
  let ratio := epsilon ^ (-((d - 1 : ℕ) : ℤ) * 2)
  let K := (ENNReal.ofReal (2 * L ^ Cstar) * ENNReal.ofReal B) *
    (HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall (0 : Velocity d) (L ^ Cstar))) *
    ENNReal.ofReal (tau.1 : ℝ)
  let V := (volume : Measure (PhasePoint d × PhasePoint d))
    (pairRegion d center (L ^ Cstar) (epsilon ^ (1 - upsilon)))
  refine ⟨actual.1, actual.2.2.trans ?_⟩
  change (ENNReal.ofReal ratio * (K * V)).toReal ≤ _
  calc
    _ = K.toReal * (ratio * V.toReal) := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (zpow_pos he _).le]
      ring
    _ ≤ K.toReal * ((Estimates.euclideanBallVolumeConstant d).toReal ^ 4 *
        L ^ (2 * (d : ℝ) * Cstar) * epsilon ^ upsilon) :=
      mul_le_mul_of_nonneg_left
        (StrongCloseNormalizedVolume.normalized_pair_volume_le
          hd hL he heOne center Cstar upsilon hupsilon) ENNReal.toReal_nonneg
    _ = _ := by
      rw [← mul_assoc]
      exact congrArg (fun a : ℝ => a * epsilon ^ upsilon)
        (coefficient_eq dimension hL Cstar B hB tau)

end

end Boltzmann.Molecule.ActualFortyFourOutgoingMixedStrongCloseGain

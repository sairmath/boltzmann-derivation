module

public import Boltzmann.HardSphere.Section5ActualSourcePieceState
public import Boltzmann.Molecule.Section5ActualLifespanShears
public import Boltzmann.HardSphere.Equation588CandidateOccurringLineEquiv

/-!
# The actual physical bottom of every original source piece

Each nonempty source bottom targets an actual edge of the structural splice.
The edge's lower atom is strictly in an earlier layer and its upper atom is
in the source piece's layer. Thus the true layer start is in its time cell.
Zero-port source lines read the actual layer-start phase directly.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5SourcePieceState
open Classical Boltzmann.Molecule MeasureTheory
open scoped NNReal
noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

private theorem equation588CandidateRaw_edgeAtAtomOnSide_iff_of_represents
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (atom : (sequence.pieces piece).1.data.incidence.Atom)
    (side : Side)
    (localEdge : (sequence.pieces piece).1.data.incidence.Edge)
    (rawEdge : (equation588CandidateRawIncidence sequence).Edge)
    (represents : Equation588CandidateRawEdgeRepresentsLocal piece localEdge rawEdge) :
    (equation588CandidateRawIncidence sequence).EdgeAtAtomOnSide
        (equation588CandidateRawAtom piece atom) side rawEdge ↔
      (sequence.pieces piece).1.data.incidence.EdgeAtAtomOnSide atom side localEdge := by
  rcases represents with ⟨representingPort, representingEdge, representingTarget⟩
  rw [(equation588CandidateRawIncidence sequence).edgeAtAtomOnSide_iff,
    (sequence.pieces piece).1.data.incidence.edgeAtAtomOnSide_iff]
  constructor
  · rintro ⟨rawPort, rawAtomEqual, rawSideEqual, rawEdgeEqual⟩
    obtain ⟨⟨sourcePiece, sourcePort⟩, rfl⟩ :=
      (equation588TaggedPortEquivIdentity sequence).surjective rawPort
    change (equation588CandidateRawIncidence sequence).portAtom
      (equation588CandidateRawPort sourcePiece sourcePort) =
      equation588CandidateRawAtom piece atom at rawAtomEqual
    rw [equation588CandidateRawPort_atom] at rawAtomEqual
    have taggedAtomEqual :=
      (equation588TaggedAtomEquivIdentity sequence).injective rawAtomEqual
    have sourcePieceEqual := congrArg Sigma.fst taggedAtomEqual
    dsimp at sourcePieceEqual
    subst sourcePiece
    have sourceAtomEqual :
        (sequence.pieces piece).1.data.incidence.portAtom sourcePort = atom :=
      eq_of_heq (Sigma.mk.inj_iff.mp taggedAtomEqual).2
    change (equation588CandidateRawIncidence sequence).portSide
      (equation588CandidateRawPort piece sourcePort) = side at rawSideEqual
    rw [equation588CandidateRawPort_side] at rawSideEqual
    change (equation588CandidateRawIncidence sequence).portEdge
      (equation588CandidateRawPort piece sourcePort) = rawEdge at rawEdgeEqual
    rw [equation588CandidateRawPort_edge] at rawEdgeEqual
    refine ⟨sourcePort, sourceAtomEqual, rawSideEqual, ?_⟩
    have portEdgesEqual :=
      (equation588CandidateRawPortTargetEdge_eq_iff_localPortEdge_eq
        piece sourcePort representingPort).mp
        (rawEdgeEqual.trans representingTarget)
    exact portEdgesEqual.trans representingEdge
  · rintro ⟨sourcePort, sourceAtomEqual, sourceSideEqual, sourceEdgeEqual⟩
    refine ⟨equation588CandidateRawPort piece sourcePort, ?_, ?_, ?_⟩
    · rw [equation588CandidateRawPort_atom, sourceAtomEqual]
    · rw [equation588CandidateRawPort_side, sourceSideEqual]
    · rw [equation588CandidateRawPort_edge]
      have portTargetsEqual :=
        (equation588CandidateRawPortTargetEdge_eq_iff_localPortEdge_eq
          piece sourcePort representingPort).mpr
          (sourceEdgeEqual.trans representingEdge.symm)
      exact portTargetsEqual.trans representingTarget.symm

variable (sequence : Section15StructuralSequence parameters ell H)
variable (piece : PositiveCumulantLayerIndex ell.1)

private theorem state_port {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d (equation588CandidateMoleculeData sequence).incidence)
    (emptyPhases : (sequence.pieces piece).1.data.incidence.Line → PhasePoint d)
    (port : (sequence.pieces piece).1.data.incidence.Port) :
    (structuralSourcePieceState sequence piece state emptyPhases).1
      ((sequence.pieces piece).1.data.incidence.portEdge port) =
        state.1 ((equation588CandidateMoleculeData sequence).incidence.portEdge
          (equation588CandidateRawPort piece port)) := by
  have hasPort : ∃ other, (sequence.pieces piece).1.data.incidence.portEdge other =
      (sequence.pieces piece).1.data.incidence.portEdge port := ⟨port, rfl⟩
  simp only [structuralSourcePieceState, dite_eq_left hasPort]
  change state.1 (equation588CandidateRawPortTargetEdge piece hasPort.choose) =
    state.1 ((equation588CandidateRawIncidence sequence).portEdge _)
  rw [equation588CandidateRawPort_edge,
    equation588CandidateRawPortTargetEdge_eq_of_localPortEdge_eq piece _ _ hasPort.choose_spec]


private theorem bottom_target_lower_layer
    (line : (sequence.pieces piece).1.data.incidence.Line)
    (nonempty : (sequence.pieces piece).1.data.incidence.edgeForm
      ((sequence.pieces piece).1.wellFormed.lineEndWellFormed.bottomEndOf line).1 ≠ .emptyEnd)
    (port : (sequence.pieces piece).1.data.incidence.Port)
    (portEdge : (sequence.pieces piece).1.data.incidence.portEdge port =
      ((sequence.pieces piece).1.wellFormed.lineEndWellFormed.bottomEndOf line).1)
    (parent : (sequence.pieces piece).1.data.incidence.Atom)
    (upper : (equation588CandidateMoleculeData sequence).incidence.EdgeAtAtomOnSide
      (equation588CandidateRawAtom piece parent) .bottom (equation588CandidateRawPortTargetEdge piece port))
    (child : (equation588CandidateMoleculeData sequence).incidence.Atom)
    (lower : (equation588CandidateMoleculeData sequence).incidence.EdgeAtAtomOnSide
      child .top (equation588CandidateRawPortTargetEdge piece port)) :
    ((equation588CandidateMoleculeData sequence).layers.atomLayer child).1 < piece.1 := by
  let wf := equation588CandidateMoleculeData_wellFormed sequence
  have parentRelation : (equation588CandidateMoleculeData sequence).incidence.Parent
      (equation588CandidateRawAtom piece parent) child :=
    ⟨_, wf.linePathWellFormed.edgeForm_eq_bond_of_bottom_top_incidence upper lower, upper, lower⟩
  have monotone := wf.layerWellFormed.parentLayersMonotone parentRelation
  have parentLayer : ((equation588CandidateMoleculeData sequence).layers.atomLayer
      (equation588CandidateRawAtom piece parent)).1 = piece.1 :=
    congrArg Subtype.val (equation588CandidateAtomLayer_tagged sequence ⟨piece, parent⟩)
  have atMost : ((equation588CandidateMoleculeData sequence).layers.atomLayer child).1 ≤ piece.1 := by
    simpa only [parentLayer] using monotone
  apply lt_of_le_of_ne atMost
  intro same
  have inLayer : child ∈ (equation588CandidateLayerData sequence).atomsAt ⟨piece.1, piece.2⟩ := by
    apply (LayerData.mem_atomsAt _ _ _).mpr
    exact Subtype.ext same
  obtain ⟨original, named⟩ := (equation588PieceAtomEquivCandidateAtomsAt sequence piece).surjective ⟨child, inLayer⟩
  have name : equation588CandidateRawAtom piece original = child := congrArg Subtype.val named
  have localLower := (equation588CandidateRaw_edgeAtAtomOnSide_iff_of_represents
    sequence piece original .top _ (equation588CandidateRawPortTargetEdge piece port)
    ⟨port, portEdge, rfl⟩).mp (name.symm ▸ lower)
  exact (sequence.pieces piece).1.wellFormed.linePathWellFormed.not_edgeAtAtomOnSide_top_of_bottomEnd
    ((sequence.pieces piece).1.wellFormed.lineEndWellFormed.bottomEndOf line).2 nonempty original localLower

private theorem bottom_target_cell
    {d : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {gamma : RawTrajectory d (equation588CandidateMoleculeData sequence).incidence.lineCount}
    (r : AssociatedTopologicalReduction (equation588CandidateMoleculeData sequence) epsilon gamma tau.1)
    (domain : r.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain
      (equation588CandidateMoleculeData sequence).layers tau)
    (line : (sequence.pieces piece).1.data.incidence.Line)
    (nonempty : (sequence.pieces piece).1.data.incidence.edgeForm
      ((sequence.pieces piece).1.wellFormed.lineEndWellFormed.bottomEndOf line).1 ≠ .emptyEnd)
    (port : (sequence.pieces piece).1.data.incidence.Port)
    (portEdge : (sequence.pieces piece).1.data.incidence.portEdge port =
      ((sequence.pieces piece).1.wellFormed.lineEndWellFormed.bottomEndOf line).1)
    (parent : (sequence.pieces piece).1.data.incidence.Atom)
    (upper : (equation588CandidateMoleculeData sequence).incidence.EdgeAtAtomOnSide
      (equation588CandidateRawAtom piece parent) .bottom (equation588CandidateRawPortTargetEdge piece port)) :
    (((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1) ∈ definition73EdgeTimeCell
      (fun atom => (r.events.eventTime atom : ℝ)) (equation588CandidateRawPortTargetEdge piece port) := by
  have originZero : r.realClockOrigin = 0 := by
    simp only [AssociatedTopologicalReduction.realClockOrigin,
      show (equation588CandidateMoleculeData sequence).layers.bounds.ellLo = 1 from rfl,
      Nat.cast_one, sub_self, zero_mul]
  have timeEq (atom) : r.absoluteClockAtomTimes atom = (r.events.eventTime atom : ℝ) := by
    simp only [AssociatedTopologicalReduction.absoluteClockAtomTimes, originZero, add_zero]
  have startCast : ((((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1 : ℝ≥0) : ℝ) =
      ((piece.1 : ℝ) - 1) * (tau.1 : ℝ) := by
    rw [NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_sub (Finset.mem_Icc.mp piece.2).1, Nat.cast_one]
  constructor
  · intro child lower
    have before := bottom_target_lower_layer sequence piece line nonempty port portEdge parent upper child lower
    have endBound := (domain.1 child).2
    rw [timeEq] at endBound
    apply lt_of_lt_of_le endBound
    rw [startCast]
    apply mul_le_mul_of_nonneg_right _ (NNReal.coe_nonneg _)
    have natural : ((equation588CandidateMoleculeData sequence).layers.atomLayer child).1 ≤ piece.1 - 1 := by omega
    have cast : (((equation588CandidateMoleculeData sequence).layers.atomLayer child).1 : ℝ) ≤
        ((piece.1 - 1 : ℕ) : ℝ) := by exact_mod_cast natural
    simpa only [Nat.cast_sub (Finset.mem_Icc.mp piece.2).1, Nat.cast_one] using cast
  · intro atom incident
    have equal := r.moleculeWellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide incident upper
    subst atom
    have layer : ((equation588CandidateMoleculeData sequence).layers.atomLayer
        (equation588CandidateRawAtom piece parent)).1 = piece.1 :=
      congrArg Subtype.val (equation588CandidateAtomLayer_tagged sequence ⟨piece, parent⟩)
    have bound := (domain.1 (equation588CandidateRawAtom piece parent)).1.le
    rw [timeEq] at bound
    simpa only [startCast, layer] using bound

private theorem start_bound (tau : PositiveLayerWidth) :
    ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1 ≤
      associatedTransportTime (equation588CandidateMoleculeData sequence) tau.1 := by
  have positive := (Finset.mem_Icc.mp ell.2).1
  have indexBound : piece.1 - 1 ≤ ell.1 := (Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2
  change _ ≤ ((ell.1 - 1 + 1 : ℕ) : ℝ≥0) * tau.1
  rw [Nat.sub_add_cancel positive]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast indexBound) zero_le

/-- The actual original source bottom tuple reads the whole trajectory at
its physical layer start, after precisely the inverse absolute clock.
The proof includes consumed end targets and every zero-port particle line. -/
theorem actualReduction_sourcePiece_bottomPhases
    {d : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {gamma : RawTrajectory d (equation588CandidateMoleculeData sequence).incidence.lineCount}
    (r : AssociatedTopologicalReduction (equation588CandidateMoleculeData sequence) epsilon gamma tau.1)
    (domain : r.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain
      (equation588CandidateMoleculeData sequence).layers tau) :
    let start : ℝ≥0 := ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1
    let emptyPhases := fun line => Kinetic.freeTransport (-(start : ℝ))
      (gamma start (r.lineParticleEquiv (equation588PieceLineToCandidateRaw sequence piece line)))
    let state := structuralSourcePieceState sequence piece
      (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes) emptyPhases
    ∀ line : (sequence.pieces piece).1.data.incidence.Line,
      Kinetic.freeTransport (start : ℝ)
        (state.1 ((sequence.pieces piece).1.wellFormed.lineEndWellFormed.bottomEndOf line).1) =
      gamma start (r.lineParticleEquiv (equation588PieceLineToCandidateRaw sequence piece line)) := by
  let start : ℝ≥0 := ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1
  let emptyPhases := fun line => Kinetic.freeTransport (-(start : ℝ))
    (gamma start (r.lineParticleEquiv (equation588PieceLineToCandidateRaw sequence piece line)))
  let state := structuralSourcePieceState sequence piece
    (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes) emptyPhases
  dsimp only
  intro line
  let bottom := (sequence.pieces piece).1.wellFormed.lineEndWellFormed.bottomEndOf line
  have bottomOwner : (sequence.pieces piece).1.data.incidence.lineOfEdge bottom.1 = line :=
    (sequence.pieces piece).1.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf line
  by_cases empty : (sequence.pieces piece).1.data.incidence.edgeForm bottom.1 = .emptyEnd
  · have noPort : ¬ ∃ port, (sequence.pieces piece).1.data.incidence.portEdge port = bottom.1 := by
      rintro ⟨port, atEdge⟩
      have member := (RawIncidence.mem_portsOfEdge _ _ _).mpr atEdge
      rw [RawIncidence.portsOfEdge_eq_empty_of_emptyEnd _
        (sequence.pieces piece).1.wellFormed.linePathWellFormed.emptyEndArity empty] at member
      exact Finset.notMem_empty _ member
    change Kinetic.freeTransport (start : ℝ) (state.1 bottom.1) = _
    simp only [state, structuralSourcePieceState, dite_eq_right noPort, emptyPhases,
      bottomOwner, ← Kinetic.freeTransport_add, add_neg_cancel, Kinetic.freeTransport_zero]
    rfl
  · obtain ⟨_, parent, walk, _⟩ :=
      (sequence.pieces piece).1.wellFormed.linePathWellFormed.exists_traversal_of_bottom_not_emptyEnd line empty
    obtain ⟨port, portAtom, portSide, portEdge⟩ :=
      (RawIncidence.edgeAtAtomOnSide_iff _ _ _ _).mp walk.edgeAtAtomOnSide_incoming
    have represents : Equation588CandidateRawEdgeRepresentsLocal piece bottom.1
        (equation588CandidateRawPortTargetEdge piece port) := ⟨port, portEdge, rfl⟩
    have upper := (equation588CandidateRaw_edgeAtAtomOnSide_iff_of_represents
      sequence piece parent .bottom bottom.1 (equation588CandidateRawPortTargetEdge piece port)
      represents).mpr walk.edgeAtAtomOnSide_incoming
    have cell := bottom_target_cell sequence piece r domain line empty port portEdge parent upper
    have owner : (equation588CandidateMoleculeData sequence).incidence.lineOfEdge
        (equation588CandidateRawPortTargetEdge piece port) =
        equation588PieceLineToCandidateRaw sequence piece line := by
      change (equation588CandidateRawIncidence sequence).lineOfEdge _ = _
      rw [equation588CandidateRawPortTargetEdge_owner, portEdge]
      rw [(sequence.pieces piece).1.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf line]
      rfl
    have order : ∀ parent child, (equation588CandidateMoleculeData sequence).incidence.Parent parent child →
        (r.events.eventTime child : ℝ) < (r.events.eventTime parent : ℝ) := by
      intro parent child related
      exact NNReal.coe_lt_coe.mpr (r.parent_time_order related)
    have recovered := congrFun
      (r.eqOn_definition73AssembledTrajectory_localClock ⟨zero_le, start_bound sequence piece tau⟩)
      (r.lineParticleEquiv (equation588PieceLineToCandidateRaw sequence piece line))
    have read := r.moleculeWellFormed.linePathWellFormed.definition73AssembledTrajectory_of_mem_edgeTimeCell
      r.lineParticleEquiv r.localClockEdgePhase (fun atom => (r.events.eventTime atom : ℝ))
      order (equation588CandidateRawPortTargetEdge piece port) start cell
    rw [owner] at read
    have actual := recovered.trans read
    have originZero : r.realClockOrigin = 0 := by
      simp only [AssociatedTopologicalReduction.realClockOrigin,
        show (equation588CandidateMoleculeData sequence).layers.bounds.ellLo = 1 from rfl,
        Nat.cast_one, sub_self, zero_mul]
    change Kinetic.freeTransport (start : ℝ) (state.1 bottom.1) = _
    rw [← portEdge]
    erw [state_port sequence piece]
    change Kinetic.freeTransport (start : ℝ) (r.absoluteClockEdgePhase
      ((equation588CandidateRawIncidence sequence).portEdge _)) = _
    rw [equation588CandidateRawPort_edge]
    simpa only [AssociatedTopologicalReduction.absoluteClockEdgePhase, originZero,
      neg_zero, Kinetic.freeTransport_zero] using actual.symm


/-- Every actual global reduction gives a genuine original source-piece
reduction starting at the SAME original layer-start subconfiguration.
Every original atom's absolute time and the supplied piece labeling are
retained, after one original-initial conull set. -/
theorem ae_actualReduction_sourcePiece_physicalSupport
    (labels : NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d (equation588CandidateMoleculeData sequence).incidence.lineCount)
        (r : AssociatedTopologicalReduction (equation588CandidateMoleculeData sequence) epsilon gamma tau.1),
        gamma 0 = initial →
        ∃ (pieceGamma : RawTrajectory d (sequence.pieces piece).1.data.incidence.lineCount)
          (pieceReduction : AssociatedTopologicalReduction (sequence.pieces piece).1.data epsilon pieceGamma tau.1),
          pieceGamma 0 = (fun particle => gamma (((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)
            (r.lineParticleEquiv (equation588PieceLineToCandidateRaw sequence piece (labels.symm particle)))) ∧
          pieceReduction.lineParticleEquiv = labels ∧
          pieceReduction.absoluteClockAtomTimes =
            fun atom => r.absoluteClockAtomTimes (equation588CandidateRawAtom piece atom) := by
  let wf := equation588CandidateMoleculeData_wellFormed sequence
  let presentations := fun atom => RawIncidence.Definition73AtomBranchPresentation.ofBottomPortPair
    wf.linePathWellFormed ((equation588CandidateMoleculeData sequence).incidence.bottomPortPair
      wf.atomsHaveTwoBottomPorts atom)
  filter_upwards [ae_actualReduction_sourcePiece_assembledReduction sequence piece labels hd positive tau,
    wf.parentAcyclic.definition73AtomLinearization.ae_definition73PhysicalInitial_actualReduction_regularContact_domain_injective
      wf.linePathWellFormed presentations (lt_of_lt_of_le (by decide : 0 < 2) hd) positive tau]
    with initial constructed generic
  intro gamma r initialized
  let start : ℝ≥0 := ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1
  let emptyPhases := fun line => Kinetic.freeTransport (-(start : ℝ))
    (gamma start (r.lineParticleEquiv (equation588PieceLineToCandidateRaw sequence piece line)))
  obtain ⟨actual, named, phases, times⟩ := constructed gamma r initialized emptyPhases
  refine ⟨_, actual, ?_, named, times⟩
  funext particle
  obtain ⟨line, rfl⟩ := labels.surjective particle
  simp only [Equiv.symm_apply_apply]
  have bottom := actualReduction_sourcePiece_bottomPhases sequence piece r
    (generic gamma r initialized).2.1 line
  have clock : actual.realClockOrigin = (start : ℝ) := by
    unfold AssociatedTopologicalReduction.realClockOrigin
    rw [(sequence.piece_singleLayer piece).1]
    simp only [start, NNReal.coe_mul, NNReal.coe_natCast,
      Nat.cast_sub (Finset.mem_Icc.mp piece.2).1, Nat.cast_one]
  have read := congrArg (Kinetic.freeTransport actual.realClockOrigin)
    (actual.absoluteClockEdgePhase_bottomEndOf_eq_initial line)
  rw [← Kinetic.freeTransport_add, add_neg_cancel, Kinetic.freeTransport_zero] at read
  have particleName : actual.lineParticle line = labels line := by
    change actual.lineParticleEquiv line = labels line
    rw [named]
  rw [clock, phases, particleName] at read
  exact read.symm.trans bottom

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5SourcePieceState

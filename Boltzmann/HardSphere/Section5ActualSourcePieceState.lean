module

public import Boltzmann.HardSphere.Equation588CandidateAtomLayerEquiv
public import Boltzmann.HardSphere.Equation588CandidateMoleculeData
public import Boltzmann.HardSphere.Equation588CandidateSourceEdgeNodup
public import Boltzmann.Molecule.Definition73PhysicalInitialActualReductionGenericity
public import Boltzmann.Molecule.Definition73RegularPresentationInvariance
public import Boltzmann.Molecule.Definition73ConstructedReductionInitialCoordinates

/-!
# Actual source-piece regular coordinates

The literal port redirection of the structural splice restricts its actual
absolute-clock edge phases and atom times to each original source piece.
The port-edge kernel makes this independent of the port used to read an
edge. Zero-port edges retain their own freely specified line phase.
Actual original reductions then supply strict regular contact, the whole
piece time domain and injective clocks after one original-initial null set.
These states construct complete actual piece reductions with exact
coordinate roundtrips. Their identification with the original history
restart and the corresponding support equivalence remain separate.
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
variable (sequence : Section15StructuralSequence parameters ell H)
variable (piece : PositiveCumulantLayerIndex ell.1)

private theorem atom_injective :
    Function.Injective (equation588CandidateRawAtom (sequence := sequence) piece) := by
  intro first second equal
  have tagged := (equation588TaggedAtomEquivIdentity sequence).injective equal
  exact eq_of_heq (Sigma.mk.inj_iff.mp tagged).2

private theorem port_injective :
    Function.Injective (equation588CandidateRawPort (sequence := sequence) piece) := by
  intro first second equal
  have tagged := (equation588TaggedPortEquivIdentity sequence).injective equal
  exact eq_of_heq (Sigma.mk.inj_iff.mp tagged).2

private theorem port_mem (atom : (sequence.pieces piece).1.data.incidence.Atom)
    (port : (sequence.pieces piece).1.data.incidence.Port) (side : Side) :
    equation588CandidateRawPort piece port ∈
      (equation588CandidateMoleculeData sequence).incidence.portsAtAtomOnSide
        (equation588CandidateRawAtom piece atom) side ↔
      port ∈ (sequence.pieces piece).1.data.incidence.portsAtAtomOnSide atom side := by
  change equation588CandidateRawPort piece port ∈
    (equation588CandidateRawIncidence sequence).portsAtAtomOnSide
      (equation588CandidateRawAtom piece atom) side ↔ _
  simp only [RawIncidence.mem_portsAtAtomOnSide, equation588CandidateRawPort_atom,
    equation588CandidateRawPort_side, (atom_injective sequence piece).eq_iff]

private theorem port_at_image (atom : (sequence.pieces piece).1.data.incidence.Atom)
    (port : (equation588CandidateMoleculeData sequence).incidence.Port)
    (atAtom : (equation588CandidateMoleculeData sequence).incidence.portAtom port =
      equation588CandidateRawAtom piece atom) :
    ∃ original : (sequence.pieces piece).1.data.incidence.Port,
      equation588CandidateRawPort piece original = port := by
  obtain ⟨⟨otherPiece, original⟩, rfl⟩ :=
    (equation588TaggedPortEquivIdentity sequence).surjective port
  change (equation588CandidateRawIncidence sequence).portAtom
    (equation588CandidateRawPort otherPiece original) = _ at atAtom
  rw [equation588CandidateRawPort_atom] at atAtom
  have tagged := (equation588TaggedAtomEquivIdentity sequence).injective atAtom
  have same := congrArg Sigma.fst tagged
  dsimp at same
  subst otherPiece
  exact ⟨original, rfl⟩

private theorem serial {atom : (sequence.pieces piece).1.data.incidence.Atom}
    {bottom top : (sequence.pieces piece).1.data.incidence.Port}
    (paired : (sequence.pieces piece).1.data.incidence.Definition73SerialPairAt atom bottom top) :
    (equation588CandidateMoleculeData sequence).incidence.Definition73SerialPairAt
      (equation588CandidateRawAtom piece atom)
      (equation588CandidateRawPort piece bottom) (equation588CandidateRawPort piece top) := by
  refine ⟨(port_mem sequence piece atom bottom .bottom).mpr paired.1,
    (port_mem sequence piece atom top .top).mpr paired.2.1, ?_⟩
  change (equation588CandidateRawIncidence sequence).lineOfEdge
    ((equation588CandidateRawIncidence sequence).portEdge _) =
    (equation588CandidateRawIncidence sequence).lineOfEdge
      ((equation588CandidateRawIncidence sequence).portEdge _)
  rw [equation588CandidateRawPort_edge, equation588CandidateRawPort_edge,
    equation588CandidateRawPortTargetEdge_owner, equation588CandidateRawPortTargetEdge_owner,
    paired.2.2]

private def liftPresentation {atom : (sequence.pieces piece).1.data.incidence.Atom}
    (presentation : (sequence.pieces piece).1.data.incidence.Definition73AtomBranchPresentation atom) :
    (equation588CandidateMoleculeData sequence).incidence.Definition73AtomBranchPresentation
      (equation588CandidateRawAtom piece atom) where
  bottomFirst := equation588CandidateRawPort piece presentation.bottomFirst
  bottomSecond := equation588CandidateRawPort piece presentation.bottomSecond
  topFirst := equation588CandidateRawPort piece presentation.topFirst
  topSecond := equation588CandidateRawPort piece presentation.topSecond
  bottomFirst_mem := (port_mem sequence piece _ _ .bottom).mpr presentation.bottomFirst_mem
  bottomSecond_mem := (port_mem sequence piece _ _ .bottom).mpr presentation.bottomSecond_mem
  topFirst_mem := (port_mem sequence piece _ _ .top).mpr presentation.topFirst_mem
  topSecond_mem := (port_mem sequence piece _ _ .top).mpr presentation.topSecond_mem
  bottomFirst_ne_second := (port_injective sequence piece).ne presentation.bottomFirst_ne_second
  topFirst_ne_second := (port_injective sequence piece).ne presentation.topFirst_ne_second
  first_serial := serial sequence piece presentation.first_serial
  second_serial := serial sequence piece presentation.second_serial
  bottom_exhaustive port member := by
    obtain ⟨original, rfl⟩ := port_at_image sequence piece atom port
      ((RawIncidence.mem_portsAtAtomOnSide _ _ _ _).mp member).1
    exact (presentation.bottom_exhaustive original
      ((port_mem sequence piece atom original .bottom).mp member)).imp (congrArg _) (congrArg _)
  top_exhaustive port member := by
    obtain ⟨original, rfl⟩ := port_at_image sequence piece atom port
      ((RawIncidence.mem_portsAtAtomOnSide _ _ _ _).mp member).1
    exact (presentation.top_exhaustive original
      ((port_mem sequence piece atom original .top).mp member)).imp (congrArg _) (congrArg _)

/-- Restrict the actual global port phases and absolute atom clocks to the
original source piece. Each zero-port edge reads its own line phase. -/
def structuralSourcePieceState {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d (equation588CandidateMoleculeData sequence).incidence)
    (emptyPhases : (sequence.pieces piece).1.data.incidence.Line → PhasePoint d) :
    Definition73AllEdgeRealAssociatedVariables d (sequence.pieces piece).1.data.incidence :=
  (fun edge => if hasPort : ∃ port, (sequence.pieces piece).1.data.incidence.portEdge port = edge then
      state.1 (equation588CandidateRawPortTargetEdge piece hasPort.choose)
    else emptyPhases ((sequence.pieces piece).1.data.incidence.lineOfEdge edge),
   fun atom => state.2 (equation588CandidateRawAtom piece atom))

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

private theorem state_time {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d (equation588CandidateMoleculeData sequence).incidence)
    (emptyPhases : (sequence.pieces piece).1.data.incidence.Line → PhasePoint d)
    (atom : (sequence.pieces piece).1.data.incidence.Atom) :
    (structuralSourcePieceState sequence piece state emptyPhases).2 atom =
      state.2 (equation588CandidateRawAtom piece atom) := rfl

private theorem state_regular {d : ℕ} {epsilon : ℝ}
    (state : Definition73AllEdgeRealAssociatedVariables d (equation588CandidateMoleculeData sequence).incidence)
    (emptyPhases : (sequence.pieces piece).1.data.incidence.Line → PhasePoint d)
    (presentations : (equation588CandidateMoleculeData sequence).incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (piecePresentations : (sequence.pieces piece).1.data.incidence.Definition73AtomBranchPresentationFamily) :
    ∀ atom, structuralSourcePieceState sequence piece state emptyPhases ∈
      (piecePresentations atom).definition73RegularContactStateSet epsilon := by
  intro atom
  have lifted := regular (equation588CandidateRawAtom piece atom)
  rw [RawIncidence.Definition73AtomBranchPresentation.definition73RegularContactStateSet_eq_of_presentation
    (equation588CandidateMoleculeData_wellFormed sequence).linePathWellFormed
    (presentations _) (liftPresentation sequence piece (piecePresentations atom)) epsilon] at lifted
  have kind : (equation588CandidateMoleculeData sequence).incidence.atomKind
      (equation588CandidateRawAtom piece atom) = (sequence.pieces piece).1.data.incidence.atomKind atom :=
    equation588CandidateRawIncidence_atomKind_naming sequence ⟨piece, atom⟩
  simpa only [RawIncidence.Definition73AtomBranchPresentation.definition73RegularContactStateSet,
    Set.mem_ofPred_eq, RawIncidence.Definition73AtomBranchPresentation.incomingPhasePair,
    RawIncidence.Definition73AtomBranchPresentation.outgoingPhasePair,
    liftPresentation, state_port, state_time, kind] using lifted

private theorem parent_forward {parent child : (sequence.pieces piece).1.data.incidence.Atom}
    (relation : (sequence.pieces piece).1.data.incidence.Parent parent child) :
    (equation588CandidateMoleculeData sequence).incidence.Parent
      (equation588CandidateRawAtom piece parent) (equation588CandidateRawAtom piece child) := by
  obtain ⟨edge, _form, bottom, top⟩ := relation
  obtain ⟨bottomPort, bottomAtom, bottomSide, bottomEdge⟩ :=
    (RawIncidence.edgeAtAtomOnSide_iff _ _ _ _).mp bottom
  obtain ⟨topPort, topAtom, topSide, topEdge⟩ :=
    (RawIncidence.edgeAtAtomOnSide_iff _ _ _ _).mp top
  have bottom' : (equation588CandidateMoleculeData sequence).incidence.EdgeAtAtomOnSide
      (equation588CandidateRawAtom piece parent) .bottom
      (equation588CandidateRawPortTargetEdge piece bottomPort) := by
    apply (RawIncidence.edgeAtAtomOnSide_iff _ _ _ _).mpr
    exact ⟨equation588CandidateRawPort piece bottomPort,
      (equation588CandidateRawPort_atom piece bottomPort).trans (congrArg _ bottomAtom),
      (equation588CandidateRawPort_side piece bottomPort).trans bottomSide,
      equation588CandidateRawPort_edge piece bottomPort⟩
  have top' : (equation588CandidateMoleculeData sequence).incidence.EdgeAtAtomOnSide
      (equation588CandidateRawAtom piece child) .top
      (equation588CandidateRawPortTargetEdge piece bottomPort) := by
    apply (RawIncidence.edgeAtAtomOnSide_iff _ _ _ _).mpr
    refine ⟨equation588CandidateRawPort piece topPort,
      (equation588CandidateRawPort_atom piece topPort).trans (congrArg _ topAtom),
      (equation588CandidateRawPort_side piece topPort).trans topSide, ?_⟩
    exact (equation588CandidateRawPort_edge piece topPort).trans
      (equation588CandidateRawPortTargetEdge_eq_of_localPortEdge_eq piece _ _
        (topEdge.trans bottomEdge.symm))
  exact ⟨_, (equation588CandidateMoleculeData_wellFormed sequence).linePathWellFormed.edgeForm_eq_bond_of_bottom_top_incidence bottom' top', bottom', top'⟩

private theorem state_domain {d : ℕ} (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d (equation588CandidateMoleculeData sequence).incidence)
    (emptyPhases : (sequence.pieces piece).1.data.incidence.Line → PhasePoint d)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain
      (equation588CandidateMoleculeData sequence).layers tau) :
    (structuralSourcePieceState sequence piece state emptyPhases).2 ∈
      definition73RealAssociatedTimeDomain (sequence.pieces piece).1.data.layers tau := by
  refine ⟨?_, ?_⟩
  · intro atom
    have localLayer : ((sequence.pieces piece).1.data.layers.atomLayer atom).1 = piece.1 := by
      have low := AtomLayer.le_upper ((sequence.pieces piece).1.data.layers.atomLayer atom)
      have high := AtomLayer.lower_le ((sequence.pieces piece).1.data.layers.atomLayer atom)
      have lowest := (sequence.piece_singleLayer piece).1
      have highest := (sequence.piece_singleLayer piece).2
      omega
    have globalLayer : ((equation588CandidateMoleculeData sequence).layers.atomLayer
        (equation588CandidateRawAtom piece atom)).1 = piece.1 :=
      congrArg Subtype.val (equation588CandidateAtomLayer_tagged sequence ⟨piece, atom⟩)
    have bounds := domain.1 (equation588CandidateRawAtom piece atom)
    change (((((sequence.pieces piece).1.data.layers.atomLayer atom).1 : ℕ) : ℝ) - 1) * _ < _ ∧ _ < _
    rw [localLayer]
    simpa only [globalLayer, state_time] using bounds
  · intro parent child relation
    exact domain.2 _ _ (parent_forward sequence piece relation)

/-- One original-initial conull set supplies the actual complete regular
state of every original source piece, with its original absolute clocks,
strict whole domain and time injectivity. Every genuine piece presentation
is allowed, as are arbitrary phases on zero-port edges. -/
theorem ae_actualReduction_sourcePiece_regularState
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d (equation588CandidateMoleculeData sequence).incidence.lineCount)
        (r : AssociatedTopologicalReduction (equation588CandidateMoleculeData sequence) epsilon gamma tau.1),
        gamma 0 = initial →
        ∀ (emptyPhases : (sequence.pieces piece).1.data.incidence.Line → PhasePoint d)
          (presentations : (sequence.pieces piece).1.data.incidence.Definition73AtomBranchPresentationFamily),
        let state := structuralSourcePieceState sequence piece
          (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes) emptyPhases
        (∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon) ∧
          state.2 ∈ definition73RealAssociatedTimeDomain (sequence.pieces piece).1.data.layers tau ∧
          Function.Injective state.2 := by
  let wf := equation588CandidateMoleculeData_wellFormed sequence
  let globalPresentations := fun atom => RawIncidence.Definition73AtomBranchPresentation.ofBottomPortPair
    wf.linePathWellFormed ((equation588CandidateMoleculeData sequence).incidence.bottomPortPair
      wf.atomsHaveTwoBottomPorts atom)
  filter_upwards [wf.parentAcyclic.definition73AtomLinearization.ae_definition73PhysicalInitial_actualReduction_regularContact_domain_injective
      wf.linePathWellFormed globalPresentations
      (lt_of_lt_of_le (by decide : 0 < 2) hd) positive tau] with initial generic
  intro gamma r initialized emptyPhases presentations
  have properties := generic gamma r initialized
  exact ⟨state_regular sequence piece _ emptyPhases _ properties.1 presentations,
    state_domain sequence piece tau _ emptyPhases properties.2.1,
    properties.2.2.comp (atom_injective sequence piece)⟩


/-- The restricted state constructs a genuine complete associated reduction
of the original piece's inverse-clock assembly. Its complete edge phases,
all C/O atom clocks and particle labels are recovered exactly. Identification
of this assembly with the original history's layer restart is separate. -/
theorem ae_actualReduction_sourcePiece_assembledReduction
    (labels : NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d (equation588CandidateMoleculeData sequence).incidence.lineCount)
        (r : AssociatedTopologicalReduction (equation588CandidateMoleculeData sequence) epsilon gamma tau.1),
        gamma 0 = initial →
        ∀ emptyPhases : (sequence.pieces piece).1.data.incidence.Line → PhasePoint d,
        let data := (sequence.pieces piece).1.data
        let wf := (sequence.pieces piece).1.wellFormed
        let state := structuralSourcePieceState sequence piece
          (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes) emptyPhases
        let shifted := (definition73AllEdgeClockOriginMeasurableEquiv
          (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm state
        ∃ actual : AssociatedTopologicalReduction data epsilon
          (wf.linePathWellFormed.definition73AssembledTrajectory labels shifted.1 shifted.2) tau.1,
          actual.lineParticleEquiv = labels ∧ actual.absoluteClockEdgePhase = state.1 ∧
            actual.absoluteClockAtomTimes = state.2 := by
  filter_upwards [ae_actualReduction_sourcePiece_regularState sequence piece hd positive tau]
    with initial generic
  intro gamma r initialized emptyPhases
  let data := (sequence.pieces piece).1.data
  let wf := (sequence.pieces piece).1.wellFormed
  let presentations := fun atom => RawIncidence.Definition73AtomBranchPresentation.ofBottomPortPair
    wf.linePathWellFormed (data.incidence.bottomPortPair wf.atomsHaveTwoBottomPorts atom)
  let state := structuralSourcePieceState sequence piece
    (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes) emptyPhases
  have regular := generic gamma r initialized emptyPhases presentations
  have lowest : 1 ≤ data.layers.bounds.ellLo := by
    change 1 ≤ (sequence.pieces piece).1.data.layers.bounds.ellLo
    rw [(sequence.piece_singleLayer piece).1]
    exact (Finset.mem_Icc.mp piece.2).1
  refine ⟨wf.definition73AssembledGeneralAssociatedReduction hd lowest labels presentations tau
    positive state regular.1 regular.2.1 regular.2.2, ?_, ?_, ?_⟩
  · exact wf.definition73AssembledGeneralAssociatedReduction_lineParticleEquiv
      hd lowest labels presentations tau positive state regular.1 regular.2.1 regular.2.2
  · exact wf.definition73AssembledGeneralAssociatedReduction_absoluteClockEdgePhase
      hd lowest labels presentations tau positive state regular.1 regular.2.1 regular.2.2
  · exact wf.definition73AssembledGeneralAssociatedReduction_absoluteClockAtomTimes
      hd lowest labels presentations tau positive state regular.1 regular.2.1 regular.2.2

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5SourcePieceState

module

public import Boltzmann.HardSphere.Section5ActualSourcePieceState

/-!
# Gluing original regular source-piece coordinates

The actual structural splice descends edge phases through its literal port
quotient. The only cross-piece identification is the equality of absolute
phases at the two true ends of each compression bond. Original atom clocks
are tagged without changing their values. Strict original piece domains
separate different layers and supply the whole global strict domain.

This module constructs a genuine assembled global reduction from compatible
regular coordinates. Deriving compression-end compatibility from ordered
prescribed piece flows is a separate physical gluing obligation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5SpliceState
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


private def taggedPhase {d : ℕ}
    (states : ∀ piece, Definition73AllEdgeRealAssociatedVariables d (sequence.pieces piece).1.data.incidence)
    (edge : Equation588TaggedEdge sequence) : PhasePoint d := (states edge.1).1 edge.2

private theorem port_phases_eq {d : ℕ}
    (states : ∀ piece, Definition73AllEdgeRealAssociatedVariables d (sequence.pieces piece).1.data.incidence)
    (compatible : ∀ bond : Equation588GlobalCompressionBond sequence,
      taggedPhase sequence states (equation588GlobalCompressionBoundaryEdgeByRole bond .leftTop) =
        taggedPhase sequence states (equation588GlobalCompressionBoundaryEdgeByRole bond .rightBottom))
    (first second : Equation588TaggedPort sequence)
    (same : (equation588CandidateRawIncidence sequence).portEdge
        (equation588TaggedPortEquivIdentity sequence first) =
      (equation588CandidateRawIncidence sequence).portEdge
        (equation588TaggedPortEquivIdentity sequence second)) :
    taggedPhase sequence states (equation588TaggedPortEdge sequence first) =
      taggedPhase sequence states (equation588TaggedPortEdge sequence second) := by
  rw [equation588CandidateRawIncidence_portEdge_naming,
    equation588CandidateRawIncidence_portEdge_naming] at same
  rcases (equation588CandidateRawPortTargetEdge_eq_iff_targetCollision first second).mp same with
    source | ⟨bond, firstRole, secondRole, firstEq, secondEq⟩
  · exact congrArg (taggedPhase sequence states) source.2.2
  · rw [firstEq, secondEq, equation588GlobalCompressionBoundaryPort_edge,
      equation588GlobalCompressionBoundaryPort_edge]
    cases firstRole <;> cases secondRole
    · rfl
    · exact compatible bond
    · exact (compatible bond).symm
    · rfl

/-- The actual global edge phase is the common original port phase when a
port exists, or the specified phase of its true global empty line. Every
original atom retains its piece's absolute clock without time translation. -/
def structuralSpliceState {d : ℕ}
    (states : ∀ piece, Definition73AllEdgeRealAssociatedVariables d (sequence.pieces piece).1.data.incidence)
    (emptyPhases : (equation588CandidateMoleculeData sequence).incidence.Line → PhasePoint d) :
    Definition73AllEdgeRealAssociatedVariables d (equation588CandidateMoleculeData sequence).incidence :=
  (fun edge => if hasPort : ∃ port, (equation588CandidateRawIncidence sequence).portEdge port = edge then
      taggedPhase sequence states (equation588TaggedPortEdge sequence
        ((equation588TaggedPortEquivIdentity sequence).symm hasPort.choose))
    else emptyPhases ((equation588CandidateMoleculeData sequence).incidence.lineOfEdge edge),
   fun atom => let tagged := (equation588TaggedAtomEquivIdentity sequence).symm atom
     (states tagged.1).2 tagged.2)

private theorem state_port {d : ℕ}
    (states : ∀ piece, Definition73AllEdgeRealAssociatedVariables d (sequence.pieces piece).1.data.incidence)
    (emptyPhases : (equation588CandidateMoleculeData sequence).incidence.Line → PhasePoint d)
    (compatible : ∀ bond : Equation588GlobalCompressionBond sequence,
      taggedPhase sequence states (equation588GlobalCompressionBoundaryEdgeByRole bond .leftTop) =
        taggedPhase sequence states (equation588GlobalCompressionBoundaryEdgeByRole bond .rightBottom))
    (port : (sequence.pieces piece).1.data.incidence.Port) :
    (structuralSpliceState sequence states emptyPhases).1
      ((equation588CandidateMoleculeData sequence).incidence.portEdge (equation588CandidateRawPort piece port)) =
      (states piece).1 ((sequence.pieces piece).1.data.incidence.portEdge port) := by
  have hasPort : ∃ other, (equation588CandidateRawIncidence sequence).portEdge other =
      (equation588CandidateRawIncidence sequence).portEdge (equation588CandidateRawPort piece port) :=
    ⟨_, rfl⟩
  change (if hasPort : ∃ other, (equation588CandidateRawIncidence sequence).portEdge other =
      (equation588CandidateRawIncidence sequence).portEdge (equation588CandidateRawPort piece port) then
      taggedPhase sequence states (equation588TaggedPortEdge sequence
        ((equation588TaggedPortEquivIdentity sequence).symm hasPort.choose)) else _) = _
  rw [dite_eq_left hasPort]
  have equal := port_phases_eq sequence states compatible
    ((equation588TaggedPortEquivIdentity sequence).symm hasPort.choose) ⟨piece, port⟩
    (by simpa only [Equiv.apply_symm_apply, equation588CandidateRawPort] using hasPort.choose_spec)
  exact equal

private theorem state_time {d : ℕ}
    (states : ∀ piece, Definition73AllEdgeRealAssociatedVariables d (sequence.pieces piece).1.data.incidence)
    (emptyPhases : (equation588CandidateMoleculeData sequence).incidence.Line → PhasePoint d)
    (atom : (sequence.pieces piece).1.data.incidence.Atom) :
    (structuralSpliceState sequence states emptyPhases).2 (equation588CandidateRawAtom piece atom) =
      (states piece).2 atom := by
  exact congrArg (fun tagged : Equation588TaggedAtom sequence => (states tagged.1).2 tagged.2)
    ((equation588TaggedAtomEquivIdentity sequence).symm_apply_apply ⟨piece, atom⟩)

private theorem state_regular {d : ℕ} {epsilon : ℝ}
    (states : ∀ piece, Definition73AllEdgeRealAssociatedVariables d (sequence.pieces piece).1.data.incidence)
    (emptyPhases : (equation588CandidateMoleculeData sequence).incidence.Line → PhasePoint d)
    (compatible : ∀ bond : Equation588GlobalCompressionBond sequence,
      taggedPhase sequence states (equation588GlobalCompressionBoundaryEdgeByRole bond .leftTop) =
        taggedPhase sequence states (equation588GlobalCompressionBoundaryEdgeByRole bond .rightBottom))
    (piecePresentations : ∀ piece, (sequence.pieces piece).1.data.incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ piece atom, states piece ∈
      (piecePresentations piece atom).definition73RegularContactStateSet epsilon)
    (presentations : (equation588CandidateMoleculeData sequence).incidence.Definition73AtomBranchPresentationFamily) :
    ∀ atom, structuralSpliceState sequence states emptyPhases ∈
      (presentations atom).definition73RegularContactStateSet epsilon := by
  intro atom
  obtain ⟨⟨piece, original⟩, rfl⟩ := (equation588TaggedAtomEquivIdentity sequence).surjective atom
  change structuralSpliceState sequence states emptyPhases ∈
    (presentations (equation588CandidateRawAtom piece original)).definition73RegularContactStateSet epsilon
  rw [RawIncidence.Definition73AtomBranchPresentation.definition73RegularContactStateSet_eq_of_presentation
    (equation588CandidateMoleculeData_wellFormed sequence).linePathWellFormed
    (presentations _) (liftPresentation sequence piece (piecePresentations piece original)) epsilon]
  have kind : (equation588CandidateMoleculeData sequence).incidence.atomKind
      (equation588CandidateRawAtom piece original) = (sequence.pieces piece).1.data.incidence.atomKind original :=
    equation588CandidateRawIncidence_atomKind_naming sequence ⟨piece, original⟩
  simpa only [RawIncidence.Definition73AtomBranchPresentation.definition73RegularContactStateSet,
    Set.mem_ofPred_eq, RawIncidence.Definition73AtomBranchPresentation.incomingPhasePair,
    RawIncidence.Definition73AtomBranchPresentation.outgoingPhasePair,
    liftPresentation, state_port sequence _ states emptyPhases compatible, state_time, kind]
    using regular piece original


private theorem piece_atom_layer (atom : (sequence.pieces piece).1.data.incidence.Atom) :
    ((sequence.pieces piece).1.data.layers.atomLayer atom).1 = piece.1 := by
  have lower := AtomLayer.lower_le ((sequence.pieces piece).1.data.layers.atomLayer atom)
  have upper := AtomLayer.le_upper ((sequence.pieces piece).1.data.layers.atomLayer atom)
  have lowest := (sequence.piece_singleLayer piece).1
  have highest := (sequence.piece_singleLayer piece).2
  omega

private theorem piece_time_before {d : ℕ} (tau : PositiveLayerWidth)
    (states : ∀ piece, Definition73AllEdgeRealAssociatedVariables d (sequence.pieces piece).1.data.incidence)
    (domains : ∀ piece, (states piece).2 ∈
      definition73RealAssociatedTimeDomain (sequence.pieces piece).1.data.layers tau)
    (first second : PositiveCumulantLayerIndex ell.1) (ordered : first.1 < second.1)
    (firstAtom : (sequence.pieces first).1.data.incidence.Atom)
    (secondAtom : (sequence.pieces second).1.data.incidence.Atom) :
    (states first).2 firstAtom < (states second).2 secondAtom := by
  have firstBound := ((domains first).1 firstAtom).2
  have secondBound := ((domains second).1 secondAtom).1
  rw [piece_atom_layer sequence first] at firstBound
  rw [piece_atom_layer sequence second] at secondBound
  apply lt_trans firstBound
  apply lt_of_le_of_lt _ secondBound
  apply mul_le_mul_of_nonneg_right _ (NNReal.coe_nonneg _)
  have natural : first.1 + 1 ≤ second.1 := ordered
  have cast : (first.1 : ℝ) + 1 ≤ (second.1 : ℝ) := by exact_mod_cast natural
  linarith

private theorem parent_reflect {parent child : (sequence.pieces piece).1.data.incidence.Atom}
    (relation : (equation588CandidateMoleculeData sequence).incidence.Parent
      (equation588CandidateRawAtom piece parent) (equation588CandidateRawAtom piece child)) :
    (sequence.pieces piece).1.data.incidence.Parent parent child := by
  obtain ⟨edge, _form, bottom, top⟩ := relation
  obtain ⟨rawBottom, bottomAtom, bottomSide, bottomEdge⟩ :=
    (RawIncidence.edgeAtAtomOnSide_iff _ _ _ _).mp bottom
  obtain ⟨rawTop, topAtom, topSide, topEdge⟩ :=
    (RawIncidence.edgeAtAtomOnSide_iff _ _ _ _).mp top
  obtain ⟨bottomPort, bottomName⟩ := port_at_image sequence piece parent rawBottom bottomAtom
  obtain ⟨topPort, topName⟩ := port_at_image sequence piece child rawTop topAtom
  rw [← bottomName] at bottomAtom bottomSide bottomEdge
  rw [← topName] at topAtom topSide topEdge
  change (equation588CandidateRawIncidence sequence).portAtom _ = _ at bottomAtom topAtom
  change (equation588CandidateRawIncidence sequence).portSide _ = _ at bottomSide topSide
  change (equation588CandidateRawIncidence sequence).portEdge _ = _ at bottomEdge topEdge
  rw [equation588CandidateRawPort_atom] at bottomAtom topAtom
  rw [equation588CandidateRawPort_side] at bottomSide topSide
  rw [equation588CandidateRawPort_edge] at bottomEdge topEdge
  have sameEdge := (equation588CandidateRawPortTargetEdge_eq_iff_localPortEdge_eq piece topPort bottomPort).mp
    (topEdge.trans bottomEdge.symm)
  have bottom' : (sequence.pieces piece).1.data.incidence.EdgeAtAtomOnSide parent .bottom
      ((sequence.pieces piece).1.data.incidence.portEdge bottomPort) :=
    (RawIncidence.edgeAtAtomOnSide_iff _ _ _ _).mpr
      ⟨bottomPort, atom_injective sequence piece bottomAtom, bottomSide, rfl⟩
  have top' : (sequence.pieces piece).1.data.incidence.EdgeAtAtomOnSide child .top
      ((sequence.pieces piece).1.data.incidence.portEdge bottomPort) :=
    (RawIncidence.edgeAtAtomOnSide_iff _ _ _ _).mpr
      ⟨topPort, atom_injective sequence piece topAtom, topSide, sameEdge⟩
  exact ⟨_, (sequence.pieces piece).1.wellFormed.linePathWellFormed.edgeForm_eq_bond_of_bottom_top_incidence
    bottom' top', bottom', top'⟩

theorem state_domain {d : ℕ} (tau : PositiveLayerWidth)
    (states : ∀ piece, Definition73AllEdgeRealAssociatedVariables d (sequence.pieces piece).1.data.incidence)
    (emptyPhases : (equation588CandidateMoleculeData sequence).incidence.Line → PhasePoint d)
    (domains : ∀ piece, (states piece).2 ∈
      definition73RealAssociatedTimeDomain (sequence.pieces piece).1.data.layers tau) :
    (structuralSpliceState sequence states emptyPhases).2 ∈
      definition73RealAssociatedTimeDomain (equation588CandidateMoleculeData sequence).layers tau := by
  constructor
  · intro atom
    obtain ⟨⟨piece, original⟩, rfl⟩ := (equation588TaggedAtomEquivIdentity sequence).surjective atom
    have bounds := (domains piece).1 original
    rw [piece_atom_layer sequence piece] at bounds
    have time : (structuralSpliceState sequence states emptyPhases).2
        (equation588TaggedAtomEquivIdentity sequence ⟨piece, original⟩) = (states piece).2 original :=
      state_time sequence piece states emptyPhases original
    have layer : ((equation588CandidateMoleculeData sequence).layers.atomLayer
        (equation588TaggedAtomEquivIdentity sequence ⟨piece, original⟩)).1 = piece.1 :=
      congrArg Subtype.val (equation588CandidateAtomLayer_tagged sequence ⟨piece, original⟩)
    simpa only [layer, time] using bounds
  · intro parent child relation
    obtain ⟨⟨parentPiece, parentAtom⟩, rfl⟩ :=
      (equation588TaggedAtomEquivIdentity sequence).surjective parent
    obtain ⟨⟨childPiece, childAtom⟩, rfl⟩ :=
      (equation588TaggedAtomEquivIdentity sequence).surjective child
    change (structuralSpliceState sequence states emptyPhases).2 (equation588CandidateRawAtom childPiece childAtom) <
      (structuralSpliceState sequence states emptyPhases).2 (equation588CandidateRawAtom parentPiece parentAtom)
    rw [state_time, state_time]
    by_cases same : childPiece = parentPiece
    · subst childPiece
      exact (domains parentPiece).2 parentAtom childAtom (parent_reflect sequence parentPiece relation)
    · have monotone := (equation588CandidateMoleculeData_wellFormed sequence).layerWellFormed.parentLayersMonotone relation
      have before : childPiece.1 ≤ parentPiece.1 := by
        simpa only [equation588CandidateMoleculeData_layers, equation588CandidateAtomLayer_tagged] using monotone
      have different : childPiece.1 ≠ parentPiece.1 := fun equal => same (Subtype.ext equal)
      exact piece_time_before sequence tau states domains childPiece parentPiece
        (lt_of_le_of_ne before different) childAtom parentAtom

private theorem state_injective {d : ℕ} (tau : PositiveLayerWidth)
    (states : ∀ piece, Definition73AllEdgeRealAssociatedVariables d (sequence.pieces piece).1.data.incidence)
    (emptyPhases : (equation588CandidateMoleculeData sequence).incidence.Line → PhasePoint d)
    (domains : ∀ piece, (states piece).2 ∈
      definition73RealAssociatedTimeDomain (sequence.pieces piece).1.data.layers tau)
    (injective : ∀ piece, Function.Injective (states piece).2) :
    Function.Injective (structuralSpliceState sequence states emptyPhases).2 := by
  intro first second equal
  obtain ⟨⟨firstPiece, firstAtom⟩, rfl⟩ := (equation588TaggedAtomEquivIdentity sequence).surjective first
  obtain ⟨⟨secondPiece, secondAtom⟩, rfl⟩ := (equation588TaggedAtomEquivIdentity sequence).surjective second
  change (structuralSpliceState sequence states emptyPhases).2 (equation588CandidateRawAtom firstPiece firstAtom) =
    (structuralSpliceState sequence states emptyPhases).2 (equation588CandidateRawAtom secondPiece secondAtom) at equal
  rw [state_time, state_time] at equal
  rcases lt_trichotomy firstPiece.1 secondPiece.1 with before | same | after
  · exact False.elim ((ne_of_lt (piece_time_before sequence tau states domains
      firstPiece secondPiece before firstAtom secondAtom)) equal)
  · have samePiece : firstPiece = secondPiece := Subtype.ext same
    subst secondPiece
    have sameAtom := injective firstPiece equal
    subst secondAtom
    rfl
  · exact False.elim ((ne_of_gt (piece_time_before sequence tau states domains
      secondPiece firstPiece after secondAtom firstAtom)) equal)


/-- Literal compatible source-piece coordinates produce a complete actual
reduction of the original structural splice. The compatibility concerns
only the true lower-top/upper-bottom ends of each compression bond; regular
contact and clocks are supplied on the original source pieces. All global
reduction fields and their exact coordinate readers are then constructed.
Physical ordered-flow compatibility remains a separate obligation. -/
theorem structuralSpliceState_actualReduction
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (states : ∀ piece, Definition73AllEdgeRealAssociatedVariables d (sequence.pieces piece).1.data.incidence)
    (emptyPhases : (equation588CandidateMoleculeData sequence).incidence.Line → PhasePoint d)
    (compatible : ∀ bond : Equation588GlobalCompressionBond sequence,
      let first := equation588GlobalCompressionBoundaryEdgeByRole bond .leftTop
      let second := equation588GlobalCompressionBoundaryEdgeByRole bond .rightBottom
      (states first.1).1 first.2 = (states second.1).1 second.2)
    (presentations : ∀ piece, (sequence.pieces piece).1.data.incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ piece atom, states piece ∈
      (presentations piece atom).definition73RegularContactStateSet epsilon)
    (domains : ∀ piece, (states piece).2 ∈
      definition73RealAssociatedTimeDomain (sequence.pieces piece).1.data.layers tau)
    (injective : ∀ piece, Function.Injective (states piece).2) :
    let source := equation588CandidateMoleculeData sequence
    let wf := equation588CandidateMoleculeData_wellFormed sequence
    let state := structuralSpliceState sequence states emptyPhases
    let shifted := (definition73AllEdgeClockOriginMeasurableEquiv
      (((source.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm state
    ∃ actual : AssociatedTopologicalReduction source epsilon
      (wf.linePathWellFormed.definition73AssembledTrajectory labels shifted.1 shifted.2) tau.1,
      actual.lineParticleEquiv = labels ∧ actual.absoluteClockEdgePhase = state.1 ∧
        actual.absoluteClockAtomTimes = state.2 := by
  let source := equation588CandidateMoleculeData sequence
  let wf := equation588CandidateMoleculeData_wellFormed sequence
  let globalPresentations := fun atom => RawIncidence.Definition73AtomBranchPresentation.ofBottomPortPair
    wf.linePathWellFormed (source.incidence.bottomPortPair wf.atomsHaveTwoBottomPorts atom)
  let state := structuralSpliceState sequence states emptyPhases
  have wholeRegular := state_regular sequence states emptyPhases compatible presentations regular globalPresentations
  have wholeDomain := state_domain sequence tau states emptyPhases domains
  have wholeInjective := state_injective sequence tau states emptyPhases domains injective
  have lowest : 1 ≤ source.layers.bounds.ellLo := le_rfl
  refine ⟨wf.definition73AssembledGeneralAssociatedReduction hd lowest labels globalPresentations tau
    positive state wholeRegular wholeDomain wholeInjective, ?_, ?_, ?_⟩
  · exact wf.definition73AssembledGeneralAssociatedReduction_lineParticleEquiv
      hd lowest labels globalPresentations tau positive state wholeRegular wholeDomain wholeInjective
  · exact wf.definition73AssembledGeneralAssociatedReduction_absoluteClockEdgePhase
      hd lowest labels globalPresentations tau positive state wholeRegular wholeDomain wholeInjective
  · exact wf.definition73AssembledGeneralAssociatedReduction_absoluteClockAtomTimes
      hd lowest labels globalPresentations tau positive state wholeRegular wholeDomain wholeInjective

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5SpliceState

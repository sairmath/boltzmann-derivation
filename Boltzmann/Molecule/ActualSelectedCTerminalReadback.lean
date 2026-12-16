module

public import Boltzmann.Molecule.ActualMixedParameterReader
public import Boltzmann.Molecule.SmallSoleComponentIso
public import Boltzmann.Molecule.ActualTopCNativeGeometry
public import Boltzmann.Molecule.ActualSelectedTerminalPartnerHead

/-!
# Actual selected-C fixed-terminal factory readback

The fixed output has one atom and no empty edges by the actual C geometry.
Its sole-component isomorphism is the canonical complete-component reader.
The factory's fixed H slot forces its side and complete serial ordering to
agree with the chosen native presentation; its F slot is therefore the
actual C head partner. Original regular contact supplies the affected-bond
diagonal and the C serial relation at that SAME current original state.

This is pointwise on arbitrary original regular states, not just angular
restorations. The reader's signed normal gives the factory's forward C
reflection, including TOP's sign correction. No source law, restoration
surjectivity, normal-matching assumption, Y theorem or angular AE transfer
is used. Original free empty components remain untouched.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSelectedCTerminalReadback

open Classical
open ComponentRestrictionConstruction
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOutputVolume MoleculeData.GeneralCutOrderedCoordinates
open MoleculeData.GeneralCutAnchoredIntegral
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularContactSupport
open RawIncidence.Definition73AtomBranchPresentation
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualComponentProfileDensity ActualNativeFreeSpine
open ActualNormalCFixedReadback ActualNormalCNativeState
open ActualNormalCBottomAngular (chosenPresentations)
open ActualMixedNormalAngularPrefix (CGeometry)
open ActualMixedParameterReader (cHeadParameterReader)

noncomputable section

private theorem restriction_port_edge {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (r : ComponentRestrictionRealization source target components)
    (port : target.incidence.Port) :
    source.incidence.portEdge (r.portEquiv.symm port).val =
      (r.edgeEquiv.symm (target.incidence.portEdge port)).val := by
  have same : (r.portEquiv.symm port).edge =
      r.edgeEquiv.symm (target.incidence.portEdge port) := by
    apply r.edgeEquiv.injective
    rw [← r.portEdge_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact congrArg Subtype.val same

/-- One actual fixed end pins both its side and the serial branch order. -/
private theorem direct_of_fixed_slot {M : RawIncidence} (path : M.LinePathWellFormed)
    {atom : M.Atom} (q native : M.Definition73AtomBranchPresentation atom)
    (side nativeSide : Side)
    (fixed : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = if nativeSide = .bottom then native.bottomEdgeAtSlot 0 else native.topEdgeAtSlot 0)
    (qFixed : M.edgeForm
      (if side = .bottom then q.bottomEdgeAtSlot 0 else q.topEdgeAtSlot 0) = .nonemptyEnd .fixed) :
    side = nativeSide ∧ Direct q native := by
  let q0 := if side = .bottom then q.bottomPortAtSlot 0 else q.topPortAtSlot 0
  let n0 := if nativeSide = .bottom then native.bottomPortAtSlot 0 else native.topPortAtSlot 0
  have qForm : M.edgeForm (M.portEdge q0) = .nonemptyEnd .fixed := by
    cases side <;> exact qFixed
  have edgeEq : M.portEdge q0 = M.portEdge n0 := by
    have member := (M.mem_fixedEndEdges (M.portEdge q0)).mpr qForm
    have same := (fixed (M.portEdge q0)).mp member
    cases nativeSide <;> exact same
  have portEq : q0 = n0 := M.nonemptyEnd_unique_port path qForm rfl edgeEq.symm
  have qSide : M.portSide q0 = side := by
    cases side with
    | bottom => exact ((M.mem_bottomPortsAt atom _).mp (q.bottomPortAtSlot_mem 0)).2
    | top => exact ((M.mem_topPortsAt atom _).mp (q.topPortAtSlot_mem 0)).2
  have nSide : M.portSide n0 = nativeSide := by
    cases nativeSide with
    | bottom => exact ((M.mem_bottomPortsAt atom _).mp (native.bottomPortAtSlot_mem 0)).2
    | top => exact ((M.mem_topPortsAt atom _).mp (native.topPortAtSlot_mem 0)).2
  have sideEq : side = nativeSide := qSide.symm.trans ((congrArg M.portSide portEq).trans nSide)
  refine ⟨sideEq, ?_⟩
  rcases direct_or_simultaneouslySwapped path q native with direct | swapped
  · exact direct
  · exfalso
    have fixedSlotEq :
        (if nativeSide = .bottom then q.bottomPortAtSlot 0 else q.topPortAtSlot 0) =
        (if nativeSide = .bottom then native.bottomPortAtSlot 0 else native.topPortAtSlot 0) := by
      simpa only [q0, n0, sideEq] using portEq
    cases nativeSide with
    | bottom =>
        change q.bottomFirst = native.bottomFirst at fixedSlotEq
        exact native.bottomFirst_ne_second (fixedSlotEq.symm.trans swapped.1)
    | top =>
        change q.topFirst = native.topFirst at fixedSlotEq
        exact native.topFirst_ne_second (fixedSlotEq.symm.trans swapped.2.2.1)

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "S" => Finset.univ.erase site
local notation "B" => generalCutOutputData source wf S false
local notation "bwf" => generalCutOutputData_wellFormed source wf S false

private abbrev componentData (component : (B).incidence.MoleculeComponent) : MoleculeData :=
  componentRestrictionData B bwf {component}

private abbrev componentRealization (component : (B).incidence.MoleculeComponent) :
    ComponentRestrictionRealization B (componentData source wf site component) {component} :=
  canonicalComponentRestrictionRealization bwf {component}

private def componentIso
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ)
    (component : (B).incidence.MoleculeComponent) :
    RawIncidenceIso (B).incidence (componentData source wf site component).incidence :=
  SmallSoleComponentIso.soleComponentIso B bwf
    (by rw [fixed_one source wf site shape])
    (fixed_noEmpty source wf site) component

private def componentState
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ)
    (component : (B).incidence.MoleculeComponent) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    Definition73AllEdgeRealAssociatedVariables d (componentData source wf site component).incidence :=
  (componentIso source wf site shape component).definition73RealStateMeasurableEquiv d
    (actualFixedReader source wf site state)

private theorem componentState_eq_pullback
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ)
    (component : (B).incidence.MoleculeComponent) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    componentState source wf site shape component state =
      (componentRealization source wf site component).pullbackAllEdgeRealAssociatedState
        (actualFixedReader source wf site state) :=
  SmallSoleComponentIso.soleComponentIso_rawState B bwf
    (by rw [fixed_one source wf site shape])
    (fixed_noEmpty source wf site) component _

/-- The literal fixed-leaf terminal; the free subtree is not specialized. -/
abbrev fixedTerminal
    (free : CutTree (generalCutOutputData source wf S true)
      (generalCutOutputData_wellFormed source wf S true))
    (component : (B).incidence.MoleculeComponent) :
    TerminalComponent (CutTree.cut (data := source) (wellFormed := wf) S free (.leaf B bwf)) :=
  @Sum.inr (TerminalComponent free) (B).incidence.MoleculeComponent component

private theorem componentState_eq_fixedTerminal
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ)
    (free : CutTree (generalCutOutputData source wf S true)
      (generalCutOutputData_wellFormed source wf S true))
    (component : (B).incidence.MoleculeComponent) (d : ℕ)
    (fixed : Definition73FixedPhaseConfiguration d source.incidence)
    (input : Definition73RealAssociatedVariables d source.incidence) :
    componentState source wf site shape component
        (definition73GlueFixedPhase d source.incidence fixed input.1, input.2) =
      terminalState (CutTree.cut (data := source) (wellFormed := wf) S free (.leaf B bwf))
        d fixed input (fixedTerminal source wf site free component) := by
  rw [componentState_eq_pullback]
  let pair := generalCutOutputRealAssociatedMeasurableEquiv source wf S d input
  let copied := generalCutOutputFixedParameters source wf S d false
    (generalCutAnchoredParameters source wf S d fixed pair.1)
  have anchored := generalCutAnchoredOutputState_eq_phaseReader source wf S d fixed input false
  simp only [generalCutOutputParameterizedState, generalCutOutputIntegratedInput,
    generalCutWholeOutputMeasurableEquiv_original] at anchored
  have restricted := congrArg
    (fun state => (componentRealization source wf site component).pullbackAllEdgeRealAssociatedState state)
    anchored
  exact (restricted.trans (pullback_glue B bwf d copied pair.2 component)).trans
    (terminalState_inr source wf S free (.leaf B bwf) d fixed input component).symm

private theorem component_fixed_slot
    (component : (B).incidence.MoleculeComponent)
    (atom : (componentData source wf site component).incidence.Atom)
    (p : (componentData source wf site component).incidence.Definition73AtomBranchPresentation atom)
    (side : Side)
    (H : Definition73FixedEdge (componentData source wf site component).incidence)
    (slotH : H.val = if side = .bottom then p.bottomEdgeAtSlot 0 else p.topEdgeAtSlot 0) :
    let q := (componentRealization source wf site component).sourceAtomBranchPresentation p
    (B).incidence.edgeForm
      (if side = .bottom then q.bottomEdgeAtSlot 0 else q.topEdgeAtSlot 0) = .nonemptyEnd .fixed := by
  let r := componentRealization source wf site component
  have hForm := ((componentData source wf site component).incidence.mem_fixedEndEdges H.val).mp H.property
  rw [slotH] at hForm
  have form (port : (componentData source wf site component).incidence.Port) :
      (B).incidence.edgeForm ((B).incidence.portEdge (r.portEquiv.symm port).val) =
        (componentData source wf site component).incidence.edgeForm
          ((componentData source wf site component).incidence.portEdge port) := by
    rw [restriction_port_edge r]
    have mapped := r.edgeForm_map (r.edgeEquiv.symm
      ((componentData source wf site component).incidence.portEdge port))
    simpa only [Equiv.apply_symm_apply] using mapped.symm
  cases side with
  | bottom => exact (form p.bottomFirst).trans hForm
  | top => exact (form p.topFirst).trans hForm

private theorem component_pairs_and_side
    (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : CGeometry source site)
    (component : (B).incidence.MoleculeComponent)
    (atom : (componentData source wf site component).incidence.Atom)
    (p : (componentData source wf site component).incidence.Definition73AtomBranchPresentation atom)
    (side : Side)
    (H : Definition73FixedEdge (componentData source wf site component).incidence)
    (slotH : H.val = if side = .bottom then p.bottomEdgeAtSlot 0 else p.topEdgeAtSlot 0)
    {d : ℕ} (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ original, state ∈
      (presentations original).definition73RegularContactStateSet epsilon) :
    let P := chosenPresentations source wf site full kind shape (canonicalFamily wf)
    let localState := componentState source wf site shape component state
    side = (match geometry with | .inl _ => .top | .inr _ => .bottom) ∧
      p.incomingPhasePair localState.1 = (P site).incomingPhasePair state.1 ∧
      p.outgoingPhasePair localState.1 = (P site).outgoingPhasePair state.1 := by
  let r := componentRealization source wf site component
  let q := r.sourceAtomBranchPresentation p
  let a := (r.atomEquiv.symm atom).val
  let P := chosenPresentations source wf site full kind shape (canonicalFamily wf)
  let native := nativePresentations source wf site full kind shape (canonicalFamily wf) a
  have fixed := component_fixed_slot source wf site component atom p side H slotH
  have alignment : side = (match geometry with | .inl _ => .top | .inr _ => .bottom) ∧
      Direct q native := by
    cases geometry with
    | inl first =>
        exact direct_of_fixed_slot (bwf).linePathWellFormed q native side .top
          (ActualTopCNativeGeometry.fixedShape source wf site full kind shape
            first.val first.property (canonicalFamily wf) a) fixed
    | inr last =>
        exact direct_of_fixed_slot (bwf).linePathWellFormed q native side .bottom
          (ActualNormalCNativeState.fixedShape source wf site full kind shape
            last.val last.property (canonicalFamily wf) a) fixed
  have diagonal := originalAffectedBondDiagonal_of_regularContact
    wf.linePathWellFormed S d presentations epsilon state regular
  have sourcePairs := actualFixedReader_phasePairs source wf site P state diagonal a
  have incoming := r.sourceAtomBranchPresentation_incomingPhasePair p
    (actualFixedReader source wf site state)
  have outgoing := r.sourceAtomBranchPresentation_outgoingPhasePair p
    (actualFixedReader source wf site state)
  rw [← componentState_eq_pullback source wf site shape component state] at incoming outgoing
  exact ⟨alignment.1,
    incoming.symm.trans ((incomingPhasePair_eq_of_direct alignment.2 _).trans sourcePairs.1),
    outgoing.symm.trans ((outgoingPhasePair_eq_of_direct alignment.2 _).trans sourcePairs.2)⟩

private theorem contactNormal_serial {d : ℕ} (epsilon time : ℝ)
    (incoming : PhasePoint d × PhasePoint d) :
    definition73ContactNormal epsilon (time, definition73SerialOutput .C epsilon (time, incoming)) =
      definition73ContactNormal epsilon (time, incoming) := by
  dsimp only [definition73ContactNormal, definition73SerialOutput]
  congr 1
  module

private theorem source_reflection_with_reader
    (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : CGeometry source site) (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ original, state ∈
      (presentations original).definition73RegularContactStateSet epsilon) :
    let P := chosenPresentations source wf site full kind shape (canonicalFamily wf)
    let incoming := (P site).incomingPhasePair state.1
    let outgoing := (P site).outgoingPhasePair state.1
    let omega := (cHeadParameterReader source wf site full kind shape geometry d epsilon state).2.2
    outgoing.1.2 = HardSphere.postVelocity incoming.1.2 incoming.2.2 omega ∧
      outgoing.2.2 = HardSphere.postPartnerVelocity incoming.1.2 incoming.2.2 omega := by
  let P := chosenPresentations source wf site full kind shape (canonicalFamily wf)
  have chosen : state ∈ (P site).definition73RegularContactStateSet epsilon := by
    rw [definition73RegularContactStateSet_eq_of_presentation wf.linePathWellFormed
      (P site) (presentations site) epsilon]
    exact regular site
  have output := chosen.2.2
  rw [kind] at output
  have normal : definition73ContactNormal epsilon (state.2 site, (P site).outgoingPhasePair state.1) =
      definition73ContactNormal epsilon (state.2 site, (P site).incomingPhasePair state.1) := by
    rw [output]
    exact contactNormal_serial epsilon (state.2 site) _
  cases geometry with
  | inl first =>
      dsimp only [cHeadParameterReader]
      rw [normal, HardSphere.postVelocity_neg, HardSphere.postPartnerVelocity_neg]
      exact ⟨congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1.2) output,
        congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2) output⟩
  | inr last =>
      dsimp only [cHeadParameterReader]
      exact ⟨congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1.2) output,
        congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2) output⟩

/-- Actual factory F and forward C reflection with the SAME head-reader
normal, pointwise on arbitrary original regular states. H/F slot equations
are the existing factory output; partner or normal matching is not assumed.
No positivity of epsilon or dimension is needed for these identities. -/
theorem fixedTerminal_F_and_reflection_of_regular
    (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : CGeometry source site)
    (free : CutTree (generalCutOutputData source wf S true)
      (generalCutOutputData_wellFormed source wf S true))
    (component : (B).incidence.MoleculeComponent)
    (atom : (componentData source wf site component).incidence.Atom)
    (p : (componentData source wf site component).incidence.Definition73AtomBranchPresentation atom)
    (side : Side)
    (H : Definition73FixedEdge (componentData source wf site component).incidence)
    (F : Definition73StarEdge (componentData source wf site component).incidence)
    (slotH : H.val = if side = .bottom then p.bottomEdgeAtSlot 0 else p.topEdgeAtSlot 0)
    (slotF : F.val = if side = .bottom then p.bottomEdgeAtSlot 1 else p.topEdgeAtSlot 1)
    (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ original, state ∈
      (presentations original).definition73RegularContactStateSet epsilon) :
    let localState := terminalState
      (CutTree.cut (data := source) (wellFormed := wf) S free (.leaf B bwf)) d
      (definition73RestrictFixedPhase d source.incidence state.1)
      (definition73RestrictStarPhase d source.incidence state.1, state.2)
      (fixedTerminal source wf site free component)
    let reader := cHeadParameterReader source wf site full kind shape geometry d epsilon state
    (localState.1 F.val).2 = reader.2.1 ∧
      (p.outgoingPhasePair localState.1).1.2 =
        HardSphere.postVelocity (p.incomingPhasePair localState.1).1.2
          (p.incomingPhasePair localState.1).2.2 reader.2.2 ∧
      (p.outgoingPhasePair localState.1).2.2 =
        HardSphere.postPartnerVelocity (p.incomingPhasePair localState.1).1.2
          (p.incomingPhasePair localState.1).2.2 reader.2.2 := by
  have glue : definition73GlueFixedPhase d source.incidence
      (definition73RestrictFixedPhase d source.incidence state.1)
      (definition73RestrictStarPhase d source.incidence state.1) = state.1 :=
    (definition73StarFixedPhaseMeasurableEquiv d source.incidence).apply_symm_apply state.1
  have terminal := componentState_eq_fixedTerminal source wf site shape free component d
    (definition73RestrictFixedPhase d source.incidence state.1)
    (definition73RestrictStarPhase d source.incidence state.1, state.2)
  rw [glue] at terminal
  dsimp only
  rw [← terminal]
  have pairs := component_pairs_and_side source wf site full kind shape geometry
    component atom p side H slotH epsilon state presentations regular
  refine ⟨?_, ?_⟩
  · rw [slotF, pairs.1]
    cases geometry with
    | inl first => exact congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2) pairs.2.2
    | inr last => exact congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2) pairs.2.1
  · rw [pairs.2.1, pairs.2.2]
    exact source_reflection_with_reader source wf site full kind shape geometry d epsilon
      state presentations regular

end

end Boltzmann.Molecule.ActualSelectedCTerminalReadback

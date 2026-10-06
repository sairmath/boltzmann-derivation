module

public import Boltzmann.Molecule.ActualSelectedOriginalPartnerSlot
public import Boltzmann.Molecule.Definition814GeneralCutRegularContactSupport
public import Boltzmann.Molecule.ActualCutTreeRegularContact

/-!
# The SAME original-selected partner at its actual fixed-leaf terminal

Lift a genuine component presentation through its canonical complete-component
restriction and the actual fixed-output restriction. Original regular contact
supplies the affected-bond diagonal. The local C2341 original-port theorem
then identifies same-side slot1 with the SAME IncomingWitness's head reader.
The existing anchored chart and component gluing give the literal terminal.

The final theorem takes the actual factory's H/F slot equations and derives
the fixed slot0 premise from H's type. It has no partner/F alignment, restored
state, source-AE, positivity or component-connectivity premise. All empty
spectators remain in the fixed leaf.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSelectedTerminalPartnerHead

open Classical
open ComponentRestrictionConstruction
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open RawIncidence.OvSegment.GeneralCutRaw RawIncidence.OvSegment.GeneralCutLinePath
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutPhaseReader
open RawIncidence.OvSegment.GeneralCutRegularContactSupport
open ActualProfileCutTree ActualCutTreeRegularContact ActualComponentProfileDensity
open ActualCutTreeFinalComponentOrder ActualNativeFreeSpine ActualSelectedFreeSpineAngular
open ActualSelectedSpineParameterReader ActualSelectedOriginalPartnerSlot
open MoleculeData.GeneralCutOutputVolume MoleculeData.GeneralCutOrderedCoordinates
open MoleculeData.GeneralCutAnchoredIntegral

noncomputable section

private theorem restriction_port_edge
    {source target : MoleculeData}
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

private theorem restriction_port_side
    {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (r : ComponentRestrictionRealization source target components)
    (port : target.incidence.Port) :
    source.incidence.portSide (r.portEquiv.symm port).val =
      target.incidence.portSide port :=
  (r.portSide_map (r.portEquiv.symm port)).symm.trans
    (congrArg target.incidence.portSide (r.portEquiv.apply_symm_apply port))

private theorem restriction_port_form
    {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (r : ComponentRestrictionRealization source target components)
    (port : target.incidence.Port) :
    source.incidence.edgeForm (source.incidence.portEdge (r.portEquiv.symm port).val) =
      target.incidence.edgeForm (target.incidence.portEdge port) := by
  rw [restriction_port_edge]
  have same := r.edgeForm_map (r.edgeEquiv.symm (target.incidence.portEdge port))
  simpa only [Equiv.apply_symm_apply] using same.symm

variable {source target : MoleculeData} (deletion : ODeletion source target)

local notation "S" => Finset.univ.erase deletion.site.atom
local notation "B" => generalCutOutputData source deletion.sourceWellFormed S false
local notation "wfB" => generalCutOutputData_wellFormed source deletion.sourceWellFormed S false
local notation "cutR" => generalCutOutputRealization source deletion.sourceWellFormed S false

/-- The literal right-summand component of the fixed leaf. Its fully typed,
transparent definition keeps the actual tree visible to dependent readers. -/
abbrev fixedTerminal
    (free : CutTree (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true)
      (generalCutOutputData_wellFormed source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true))
    (component : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.MoleculeComponent) :
    TerminalComponent (CutTree.cut (data := source) (wellFormed := deletion.sourceWellFormed)
      (Finset.univ.erase deletion.site.atom) free
      (.leaf (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false)
        (generalCutOutputData_wellFormed source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) false))) :=
  @Sum.inr (TerminalComponent free)
    ((generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.MoleculeComponent) component

private abbrev componentData
    (component : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.MoleculeComponent) : MoleculeData :=
  componentRestrictionData B wfB
    (Singleton.singleton component : Finset ((B).incidence.MoleculeComponent))

private abbrev componentRealization
    (component : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.MoleculeComponent) :
    ComponentRestrictionRealization B (componentData deletion component)
      (Singleton.singleton component : Finset ((B).incidence.MoleculeComponent)) :=
  canonicalComponentRestrictionRealization (source := B) wfB
    (Singleton.singleton component : Finset ((B).incidence.MoleculeComponent))

private def originalPort (component : (B).incidence.MoleculeComponent)
    (port : (componentData deletion component).incidence.Port) : source.incidence.Port :=
  (generalCutOutputPortEquiv source deletion.sourceWellFormed S false
    ((componentRealization deletion component).portEquiv.symm port).val).val

private theorem originalPort_based (component : (B).incidence.MoleculeComponent)
    (port : (componentData deletion component).incidence.Port) :
    source.incidence.portAtom (originalPort deletion component port) = deletion.site.atom := by
  have outside := of_decide_eq_false
    (generalCutOutputPortEquiv source deletion.sourceWellFormed S false
      ((componentRealization deletion component).portEquiv.symm port).val).property
  by_contra different
  exact outside (Finset.mem_erase.mpr ⟨different, Finset.mem_univ _⟩)

private theorem originalPort_side (component : (B).incidence.MoleculeComponent)
    (port : (componentData deletion component).incidence.Port) :
    source.incidence.portSide (originalPort deletion component port) =
      (componentData deletion component).incidence.portSide port :=
  (restriction_port_side cutR
    ((componentRealization deletion component).portEquiv.symm port).val).trans
      (restriction_port_side (componentRealization deletion component) port)

private theorem originalPort_injective (component : (B).incidence.MoleculeComponent) :
    Function.Injective (originalPort deletion component) := by
  intro first second same
  have child : ((componentRealization deletion component).portEquiv.symm first).val =
      ((componentRealization deletion component).portEquiv.symm second).val :=
    (generalCutOutputPortEquiv source deletion.sourceWellFormed S false).injective
      (Subtype.ext same)
  exact (componentRealization deletion component).portEquiv.symm.injective (Subtype.ext child)

private theorem originalPort_form (component : (B).incidence.MoleculeComponent)
    (port : (componentData deletion component).incidence.Port) :
    (generalCutRaw deletion.sourceWellFormed.linePathWellFormed
      deletion.sourceWellFormed.parentAcyclic S).edgeForm
        ((generalCutRaw deletion.sourceWellFormed.linePathWellFormed
          deletion.sourceWellFormed.parentAcyclic S).portEdge
            (originalPort deletion component port)) =
      (componentData deletion component).incidence.edgeForm
        ((componentData deletion component).incidence.portEdge port) :=
  (restriction_port_form cutR
    ((componentRealization deletion component).portEquiv.symm port).val).trans
      (restriction_port_form (componentRealization deletion component) port)

private def componentState (component : (B).incidence.MoleculeComponent) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    Definition73AllEdgeRealAssociatedVariables d (componentData deletion component).incidence :=
  (componentRealization deletion component).pullbackAllEdgeRealAssociatedState
    (generalCutOutputState source deletion.sourceWellFormed S false
      (generalCutOriginalState deletion.sourceWellFormed.linePathWellFormed
        deletion.sourceWellFormed.parentAcyclic S state))

private theorem componentState_port (component : (B).incidence.MoleculeComponent) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (diagonal : OriginalAffectedBondDiagonal deletion.sourceWellFormed.linePathWellFormed
      S d state.1) (port : (componentData deletion component).incidence.Port) :
    (componentState deletion component state).1
        ((componentData deletion component).incidence.portEdge port) =
      state.1 (source.incidence.portEdge (originalPort deletion component port)) := by
  change generalCutPhaseReader deletion.sourceWellFormed.linePathWellFormed
    deletion.sourceWellFormed.parentAcyclic S d state.1
      ((cutR).edgeEquiv.symm ((componentRealization deletion component).edgeEquiv.symm
        ((componentData deletion component).incidence.portEdge port)).val).val = _
  rw [← restriction_port_edge (componentRealization deletion component) port,
    ← restriction_port_edge cutR ((componentRealization deletion component).portEquiv.symm port).val]
  exact generalCutPhaseReader_port deletion.sourceWellFormed.linePathWellFormed
    deletion.sourceWellFormed.parentAcyclic S d state.1 diagonal
      (originalPort deletion component port)

private theorem componentState_eq_fixedTerminal
    (free : CutTree (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true)
      (generalCutOutputData_wellFormed source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true))
    (component : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.MoleculeComponent)
    (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d source.incidence)
    (input : Definition73RealAssociatedVariables d source.incidence) :
    componentState deletion component
        (definition73GlueFixedPhase d source.incidence fixed input.1, input.2) =
      terminalState (CutTree.cut (data := source) (wellFormed := deletion.sourceWellFormed)
        S free (.leaf B wfB)) d fixed input (fixedTerminal deletion free component) := by
  let pair := generalCutOutputRealAssociatedMeasurableEquiv
    source deletion.sourceWellFormed S d input
  let copied := generalCutOutputFixedParameters source deletion.sourceWellFormed S d false
    (generalCutAnchoredParameters source deletion.sourceWellFormed S d fixed pair.1)
  have anchored := generalCutAnchoredOutputState_eq_phaseReader
    source deletion.sourceWellFormed S d fixed input false
  simp only [generalCutOutputParameterizedState, generalCutOutputIntegratedInput,
    generalCutWholeOutputMeasurableEquiv_original] at anchored
  have restricted := congrArg
    (fun state => (componentRealization deletion component).pullbackAllEdgeRealAssociatedState state)
      anchored
  exact (restricted.trans (pullback_glue B wfB d copied pair.2 component)).trans
    (terminalState_inr source deletion.sourceWellFormed S free (.leaf B wfB)
      d fixed input component).symm

section SelectedHead

variable (shape : (generalCutOutputData source deletion.sourceWellFormed
    (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
    Finset.univ Finset.univ)
  (free : CutTree (generalCutOutputData source deletion.sourceWellFormed
    (Finset.univ.erase deletion.site.atom) true)
    (generalCutOutputData_wellFormed source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true))
  (rest : FreeSpine free) (next : Mask rest)
  (choices : Choices (.normalSelect deletion shape free rest next))
  (orientations : Orientations (.normalSelect deletion shape free rest next))
  (witness : IncomingWitness (.normalSelect deletion shape free rest next) choices orientations)

include choices witness

private theorem component_partner_velocity_of_regular
    (component : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.MoleculeComponent)
    (atom : (componentData deletion component).incidence.Atom)
    (p : (componentData deletion component).incidence.Definition73AtomBranchPresentation atom)
    (side : Side)
    (fixed : (componentData deletion component).incidence.edgeForm
      (if side = .bottom then p.bottomEdgeAtSlot 0 else p.topEdgeAtSlot 0) = .nonemptyEnd .fixed)
    {d : ℕ} (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ original, state ∈
      (presentations original).definition73RegularContactStateSet epsilon) :
    ((componentState deletion component state).1
      (if side = .bottom then p.bottomEdgeAtSlot 1 else p.topEdgeAtSlot 1)).2 =
        (headParameterReader source deletion.sourceWellFormed deletion.site.atom
          orientations.1 d state).2 := by
  let port0 := if side = .bottom then p.bottomPortAtSlot 0 else p.topPortAtSlot 0
  let port1 := if side = .bottom then p.bottomPortAtSlot 1 else p.topPortAtSlot 1
  have side0 : (componentData deletion component).incidence.portSide port0 = side := by
    cases side with
    | bottom => exact (((componentData deletion component).incidence.mem_bottomPortsAt _ _).mp
        (p.bottomPortAtSlot_mem 0)).2
    | top => exact (((componentData deletion component).incidence.mem_topPortsAt _ _).mp
        (p.topPortAtSlot_mem 0)).2
  have side1 : (componentData deletion component).incidence.portSide port1 = side := by
    cases side with
    | bottom => exact (((componentData deletion component).incidence.mem_bottomPortsAt _ _).mp
        (p.bottomPortAtSlot_mem 1)).2
    | top => exact (((componentData deletion component).incidence.mem_topPortsAt _ _).mp
        (p.topPortAtSlot_mem 1)).2
  have different : port0 ≠ port1 := by
    cases side with
    | bottom =>
        intro same
        exact (by decide : (0 : Fin 2) ≠ 1) (p.bottomPortAtSlot_injective same)
    | top =>
        intro same
        exact (by decide : (0 : Fin 2) ≠ 1) (p.topPortAtSlot_injective same)
  have fixedPort : (componentData deletion component).incidence.edgeForm
      ((componentData deletion component).incidence.portEdge port0) = .nonemptyEnd .fixed := by
    cases side <;> exact fixed
  have localRead := sameSide_partner_original_velocity_of_regular deletion shape free rest next
    choices orientations witness side
    (originalPort deletion component port0) (originalPort deletion component port1)
    (originalPort_based deletion component port0) (originalPort_based deletion component port1)
    ((originalPort_side deletion component port0).trans side0)
    ((originalPort_side deletion component port1).trans side1)
    (fun same => different (originalPort_injective deletion component same))
    ((originalPort_form deletion component port0).trans fixedPort)
    epsilon state presentations regular
  have diagonal := originalAffectedBondDiagonal_of_regularContact
    deletion.sourceWellFormed.linePathWellFormed S d presentations epsilon state regular
  have componentRead := congrArg Prod.snd
    (componentState_port deletion component state diagonal port1)
  have result := componentRead.trans localRead
  cases side <;> exact result

/-- The actual fixed-leaf terminal's same-side slot1 is the SAME original
head partner on every genuine original regular state, not merely a restore. -/
theorem fixedTerminal_partner_velocity_of_regular
    (component : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.MoleculeComponent)
    (atom : (componentData deletion component).incidence.Atom)
    (p : (componentData deletion component).incidence.Definition73AtomBranchPresentation atom)
    (side : Side)
    (fixed : (componentData deletion component).incidence.edgeForm
      (if side = .bottom then p.bottomEdgeAtSlot 0 else p.topEdgeAtSlot 0) = .nonemptyEnd .fixed)
    {d : ℕ} (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ original, state ∈
      (presentations original).definition73RegularContactStateSet epsilon) :
    ((terminalState (CutTree.cut (data := source) (wellFormed := deletion.sourceWellFormed)
      S free (.leaf B wfB)) d
      (definition73RestrictFixedPhase d source.incidence state.1)
      (definition73RestrictStarPhase d source.incidence state.1, state.2)
      (fixedTerminal deletion free component)).1
        (if side = .bottom then p.bottomEdgeAtSlot 1 else p.topEdgeAtSlot 1)).2 =
      (headParameterReader source deletion.sourceWellFormed deletion.site.atom
        orientations.1 d state).2 := by
  have glue : definition73GlueFixedPhase d source.incidence
      (definition73RestrictFixedPhase d source.incidence state.1)
      (definition73RestrictStarPhase d source.incidence state.1) = state.1 :=
    (definition73StarFixedPhaseMeasurableEquiv d source.incidence).apply_symm_apply state.1
  have same := componentState_eq_fixedTerminal deletion free component d
    (definition73RestrictFixedPhase d source.incidence state.1)
    (definition73RestrictStarPhase d source.incidence state.1, state.2)
  rw [glue] at same
  exact (congrArg (fun value : Definition73AllEdgeRealAssociatedVariables d
      (componentData deletion component).incidence =>
        (value.1 (if side = .bottom then p.bottomEdgeAtSlot 1 else p.topEdgeAtSlot 1)).2)
      same.symm).trans
    (component_partner_velocity_of_regular deletion shape free rest next choices orientations
      witness component atom p side fixed epsilon state presentations regular)

/-- Direct adapter for the actual velocity-image factory's SAME H/F slots.
Fixedness is derived from H's fixed-edge membership; partner/F matching is
the conclusion. Other components, including all empty spectators, remain. -/
theorem fixedTerminal_F_velocity_of_regular
    (component : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.MoleculeComponent)
    (atom : (componentData deletion component).incidence.Atom)
    (p : (componentData deletion component).incidence.Definition73AtomBranchPresentation atom)
    (side : Side)
    (H : Definition73FixedEdge (componentData deletion component).incidence)
    (F : Definition73StarEdge (componentData deletion component).incidence)
    (slotH : H.val = if side = .bottom then p.bottomEdgeAtSlot 0 else p.topEdgeAtSlot 0)
    (slotF : F.val = if side = .bottom then p.bottomEdgeAtSlot 1 else p.topEdgeAtSlot 1)
    {d : ℕ} (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ original, state ∈
      (presentations original).definition73RegularContactStateSet epsilon) :
    ((terminalState (CutTree.cut (data := source) (wellFormed := deletion.sourceWellFormed)
      S free (.leaf B wfB)) d
      (definition73RestrictFixedPhase d source.incidence state.1)
      (definition73RestrictStarPhase d source.incidence state.1, state.2)
      (fixedTerminal deletion free component)).1 F.val).2 =
      (headParameterReader source deletion.sourceWellFormed deletion.site.atom
        orientations.1 d state).2 := by
  have fixed : (componentData deletion component).incidence.edgeForm
      (if side = .bottom then p.bottomEdgeAtSlot 0 else p.topEdgeAtSlot 0) = .nonemptyEnd .fixed := by
    rw [← slotH]
    exact ((componentData deletion component).incidence.mem_fixedEndEdges H.val).mp H.property
  rw [slotF]
  exact fixedTerminal_partner_velocity_of_regular deletion shape free rest next choices orientations
    witness component atom p side fixed epsilon state presentations regular

end SelectedHead

end

end Boltzmann.Molecule.ActualSelectedTerminalPartnerHead

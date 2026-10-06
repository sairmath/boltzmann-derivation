module

public import Boltzmann.Molecule.ActualMixedParameterCoordinates
public import Boltzmann.Molecule.ActualSelectedCTerminalReadback
public import Boltzmann.Molecule.ActualRawTerminalFreeDescent

/-!
# SAME factory F and collision normal at every mixed selected terminal

The seven-case induction follows the actual selected original-site index.
Every inherited terminal uses the complete current freeReader, including
its actual fixed restriction. Selected C uses the actual chosen geometry;
selected O reuses the established head theorem with a dummy free leaf and
then the proved independence of the fixed-terminal state from that leaf.
No O-only FreeSpine is required of a mixed subtree.

The original choices and IncomingWitness are inputs, not reselected. The
only slot equations are the genuine terminal factory H/F equations. F and
SAME-normal reflection are conclusions on arbitrary original regular states.
No source identity, angular AE transfer, Y construction or coverage premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMixedTerminalReadback

open Classical
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalLocalLaws ActualTerminalAtomPartition ActualComponentCarrierPartition
open ActualTerminalCutClass
open ActualMixedSelectedSpine ActualMixedSelectedSource ActualMixedSelectedTerminalMap
open ActualMixedParameterReader ActualMixedParameterCoordinates ActualSelectedAngularSiteOrder
open ActualNativeFreeSpine ActualNativeKeptFreeReadback ActualRawTerminalFreeDescent
open ActualGeneralFreeFullness
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open RawIncidence.Definition73AtomBranchPresentation

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}

/-- Private evaluation of the existing nested tuple; no new coordinate carrier. -/
private def valueAt {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (selection : Selection tree) (d : ℕ)
    (parameters : Parameters selection d) :
    Fin (selectedCount selection) → ℝ × (Velocity d × Velocity d) :=
  match selection with
  | .leaf _ _ => Fin.elim0
  | .normalKeep _ _ _ next => valueAt next d parameters
  | .normalSelect _ _ _ next => Fin.cons parameters.1 (valueAt next d parameters.2)
  | .sameSideTwo _ _ _ _ next => valueAt next d parameters
  | .mixedTwo _ _ _ _ _ _ _ _ _ next => valueAt next d parameters
  | .collisionKeep _ _ _ _ _ next => valueAt next d parameters
  | .collisionSelect _ _ _ _ _ next => Fin.cons parameters.1 (valueAt next d parameters.2)

private theorem coordinates_valueAt (selection : Selection tree) (d : ℕ)
    (parameters : Parameters selection d) (index : Fin (selectedCount selection)) :
    parameterCoordinates selection d parameters (selectedAtomEquiv selection index) =
      valueAt selection d parameters index := by
  change (MeasurableEquiv.piCongrLeft
    (fun _ : ↥(selectedOriginalAtoms selection) => ℝ × (Velocity d × Velocity d))
    (selectedAtomEquiv selection)) _ (selectedAtomEquiv selection index) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  induction selection with
  | leaf _ _ => exact Fin.elim0 index
  | normalKeep _ _ _ next ih => exact ih parameters index
  | normalSelect _ _ _ next ih =>
      cases index using Fin.cases with
      | zero => rfl
      | succ index => exact ih parameters.2 index
  | sameSideTwo _ _ _ _ next ih => exact ih parameters index
  | mixedTwo _ _ _ _ _ _ _ _ _ next ih => exact ih parameters index
  | collisionKeep _ _ _ _ _ next ih => exact ih parameters index
  | collisionSelect _ _ _ _ _ next ih =>
      cases index using Fin.cases with
      | zero => rfl
      | succ index => exact ih parameters.2 index

/-- Local proof predicate, universally quantified over genuine factory slots. -/
private def FactoryReadback (tree : CutTree data wf) (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (original : data.incidence.Atom) (value : ℝ × (Velocity d × Velocity d)) : Prop :=
  ∀ (atom : (terminalData tree (terminalOfOriginalAtom tree original)).incidence.Atom)
    (p : (terminalData tree (terminalOfOriginalAtom tree original)).incidence.Definition73AtomBranchPresentation atom)
    (side : Side)
    (H : Definition73FixedEdge (terminalData tree (terminalOfOriginalAtom tree original)).incidence)
    (F : Definition73StarEdge (terminalData tree (terminalOfOriginalAtom tree original)).incidence),
    H.val = (if side = .bottom then p.bottomEdgeAtSlot 0 else p.topEdgeAtSlot 0) →
    F.val = (if side = .bottom then p.bottomEdgeAtSlot 1 else p.topEdgeAtSlot 1) →
    let localState := terminalState tree d
      (definition73RestrictFixedPhase d data.incidence state.1)
      (definition73RestrictStarPhase d data.incidence state.1, state.2)
      (terminalOfOriginalAtom tree original)
    (localState.1 F.val).2 = value.2.1 ∧
      (data.incidence.atomKind original = .C →
        (p.outgoingPhasePair localState.1).1.2 =
          HardSphere.postVelocity (p.incomingPhasePair localState.1).1.2
            (p.incomingPhasePair localState.1).2.2 value.2.2 ∧
        (p.outgoingPhasePair localState.1).2.2 =
          HardSphere.postPartnerVelocity (p.incomingPhasePair localState.1).1.2
            (p.incomingPhasePair localState.1).2.2 value.2.2)

private theorem factoryReadback_free
    (data : MoleculeData) (wf : data.WellFormed) (cut : Finset data.incidence.Atom)
    (free : CutTree (generalCutOutputData data wf cut true)
      (generalCutOutputData_wellFormed data wf cut true))
    (fixed : CutTree (generalCutOutputData data wf cut false)
      (generalCutOutputData_wellFormed data wf cut false))
    (d : ℕ) (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (original : (generalCutOutputData data wf cut true).incidence.Atom)
    (value : ℝ × (Velocity d × Velocity d))
    (read : FactoryReadback free d (freeReader data wf cut d state) original value) :
    FactoryReadback (.cut cut free fixed) d state
      (generalCutOutputAtomEquiv data wf cut true original).val value := by
  unfold FactoryReadback at read ⊢
  rw [terminalOfOriginalAtom_inl]
  intro atom p side H F slotH slotF
  dsimp only
  rw [terminalState_inl_raw]
  have child := read atom p side H F slotH slotF
  refine ⟨child.1, fun kind => child.2 ?_⟩
  exact (generalCutOutput_atomKind data wf cut true original).trans kind

private def headComponent (source : MoleculeData) (path : source.WellFormed)
    (site : source.incidence.Atom) :
    (generalCutOutputData source path (Finset.univ.erase site) false).incidence.MoleculeComponent :=
  let B := generalCutOutputData source path (Finset.univ.erase site) false
  let bwf := generalCutOutputData_wellFormed source path (Finset.univ.erase site) false
  let atom := (generalCutOutputAtomEquiv source path (Finset.univ.erase site) false).symm
    ⟨site, by simp⟩
  ((atomSigmaEquiv B bwf).symm atom).1

private theorem head_owner (source : MoleculeData) (path : source.WellFormed)
    (site : source.incidence.Atom)
    (free : CutTree (generalCutOutputData source path (Finset.univ.erase site) true)
      (generalCutOutputData_wellFormed source path (Finset.univ.erase site) true)) :
    terminalOfOriginalAtom
      (.cut (Finset.univ.erase site) free
        (.leaf (generalCutOutputData source path (Finset.univ.erase site) false)
          (generalCutOutputData_wellFormed source path (Finset.univ.erase site) false))) site =
      Sum.inr (headComponent source path site) := by
  let S := Finset.univ.erase site
  let B := generalCutOutputData source path S false
  let bwf := generalCutOutputData_wellFormed source path S false
  let fixed : CutTree B bwf := .leaf B bwf
  let atom := (generalCutOutputAtomEquiv source path S false).symm ⟨site, by simp [S]⟩
  have decoded : (generalCutOutputAtomEquiv source path S false atom).val = site :=
    congrArg Subtype.val ((generalCutOutputAtomEquiv source path S false).apply_symm_apply _)
  have same := congrArg (terminalOfOriginalAtom (.cut S free fixed)) decoded.symm
  exact same.trans (terminalOfOriginalAtom_inr S free fixed atom)

private theorem selectedO_head
    {source target : MoleculeData} (deletion : ODeletion source target)
    (shape : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree Finset.univ Finset.univ)
    (free : CutTree (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true)
      (generalCutOutputData_wellFormed source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true))
    (next : Selection free)
    (choices : Choices (.normalSelect deletion shape free next))
    (orientations : Orientations (.normalSelect deletion shape free next))
    (witness : IncomingWitness (.normalSelect deletion shape free next) choices orientations)
    (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ original, state ∈
      (presentations original).definition73RegularContactStateSet epsilon) :
    FactoryReadback
      (.cut (Finset.univ.erase deletion.site.atom) free
        (.leaf (generalCutOutputData source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) false)
          (generalCutOutputData_wellFormed source deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) false))) d state deletion.site.atom
      (oHeadParameterReader source deletion.sourceWellFormed deletion.site.atom
        orientations.1 d state) := by
  let S := Finset.univ.erase deletion.site.atom
  let A := generalCutOutputData source deletion.sourceWellFormed S true
  let awf := generalCutOutputData_wellFormed source deletion.sourceWellFormed S true
  let B := generalCutOutputData source deletion.sourceWellFormed S false
  let bwf := generalCutOutputData_wellFormed source deletion.sourceWellFormed S false
  let dummy : CutTree A awf := .leaf A awf
  let rest : FreeSpine dummy := .leaf A awf
  let mask : ActualSelectedFreeSpineAngular.Mask rest := .leaf A awf
  let old := ActualSelectedFreeSpineAngular.Mask.normalSelect deletion shape dummy rest mask
  let oldChoices : ActualSelectedFreeSpineAngular.Choices old := (choices.1, PUnit.unit)
  let oldOrientations : ActualSelectedFreeSpineAngular.Orientations old :=
    (orientations.1, PUnit.unit)
  have oldWitness : ActualSelectedFreeSpineAngular.IncomingWitness old oldChoices oldOrientations :=
    ⟨witness.1, trivial⟩
  unfold FactoryReadback
  rw [head_owner]
  intro atom p side H F slotH slotF
  dsimp only
  have partner := ActualSelectedTerminalPartnerHead.fixedTerminal_F_velocity_of_regular
    deletion shape dummy rest mask oldChoices oldOrientations oldWitness
    (headComponent source deletion.sourceWellFormed deletion.site.atom)
    atom p side H F slotH slotF epsilon state presentations regular
  change ((terminalState (.cut S dummy (.leaf B bwf)) d
    (definition73RestrictFixedPhase d source.incidence state.1)
    (definition73RestrictStarPhase d source.incidence state.1, state.2)
    (Sum.inr (headComponent source deletion.sourceWellFormed deletion.site.atom))).1 F.val).2 =
      (oHeadParameterReader source deletion.sourceWellFormed deletion.site.atom
        orientations.1 d state).2.1 at partner
  refine ⟨?_, ?_⟩
  · have sameState := (terminalState_inr source deletion.sourceWellFormed S free
        (.leaf B bwf) d (definition73RestrictFixedPhase d source.incidence state.1)
        (definition73RestrictStarPhase d source.incidence state.1, state.2)
        (headComponent source deletion.sourceWellFormed deletion.site.atom)).trans
        (terminalState_inr source deletion.sourceWellFormed S dummy
          (.leaf B bwf) d (definition73RestrictFixedPhase d source.incidence state.1)
          (definition73RestrictStarPhase d source.incidence state.1, state.2)
          (headComponent source deletion.sourceWellFormed deletion.site.atom)).symm
    exact (congrArg (fun raw : Definition73AllEdgeRealAssociatedVariables d
      (terminalData (.leaf B bwf)
        (headComponent source deletion.sourceWellFormed deletion.site.atom)).incidence =>
      (raw.1 F.val).2) sameState).trans partner
  · intro kind
    rw [deletion.site.isO] at kind
    cases kind

private theorem selectedC_head
    (source : MoleculeData) (path : source.WellFormed) (site : source.incidence.Atom)
    (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
    (shape : (generalCutOutputData source path (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry source site)
    (free : CutTree (generalCutOutputData source path (Finset.univ.erase site) true)
      (generalCutOutputData_wellFormed source path (Finset.univ.erase site) true))
    (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ original, state ∈
      (presentations original).definition73RegularContactStateSet epsilon) :
    FactoryReadback
      (.cut (Finset.univ.erase site) free
        (.leaf (generalCutOutputData source path (Finset.univ.erase site) false)
          (generalCutOutputData_wellFormed source path (Finset.univ.erase site) false)))
      d state site (cHeadParameterReader source path site full kind shape geometry d epsilon state) := by
  unfold FactoryReadback
  rw [head_owner]
  intro atom p side H F slotH slotF
  have read := ActualSelectedCTerminalReadback.fixedTerminal_F_and_reflection_of_regular
    source path site full kind shape geometry free (headComponent source path site)
    atom p side H F slotH slotF d epsilon state presentations regular
  exact ⟨read.1, fun _ => read.2⟩

private theorem selected_readback (selection : Selection tree) (d : ℕ) :
    ∀ (choices : Choices selection) (orientations : Orientations selection)
      (full : data.IsFull), IncomingWitness selection choices orientations →
      ∀ (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
        (presentations : data.incidence.Definition73AtomBranchPresentationFamily),
        (∀ original, state ∈
          (presentations original).definition73RegularContactStateSet epsilon) →
        ∀ index : Fin (selectedCount selection),
          FactoryReadback tree d state (selectedAtomAt selection index)
            (valueAt selection d
              (parameterReader selection choices orientations full d epsilon state) index) := by
  induction selection with
  | leaf _ _ =>
      intro choices orientations full witness epsilon state presentations regular index
      exact Fin.elim0 index
  | normalKeep deletion shape free next ih =>
      intro choices orientations full witness epsilon state presentations regular index
      exact factoryReadback_free _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) free _ d state _ _
        (ih choices orientations
          (generalCutOutput_free_isFull _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) full) witness epsilon
          (freeReader _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) d state)
          (canonicalFamily (generalCutOutputData_wellFormed _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) true))
          (freeReader_regularContact _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) d epsilon state presentations _ regular) index)
  | normalSelect deletion shape free next ih =>
      intro choices orientations full witness epsilon state presentations regular index
      cases index using Fin.cases with
      | zero =>
          exact selectedO_head deletion shape free next choices orientations witness
            d epsilon state presentations regular
      | succ index =>
          exact factoryReadback_free _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) free _ d state _ _
            (ih choices.2 orientations.2
              (generalCutOutput_free_isFull _ deletion.sourceWellFormed
                (Finset.univ.erase deletion.site.atom) full) witness.2 epsilon
              (freeReader _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) d state)
              (canonicalFamily (generalCutOutputData_wellFormed _ deletion.sourceWellFormed
                (Finset.univ.erase deletion.site.atom) true))
              (freeReader_regularContact _ deletion.sourceWellFormed
                (Finset.univ.erase deletion.site.atom) d epsilon state presentations _ regular) index)
  | sameSideTwo deletion shape sameSide free next ih =>
      intro choices orientations full witness epsilon state presentations regular index
      exact factoryReadback_free _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) free _ d state _ _
        (ih choices orientations
          (generalCutOutput_free_isFull _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) full) witness epsilon
          (freeReader _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) d state)
          (canonicalFamily (generalCutOutputData_wellFormed _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) true))
          (freeReader_regularContact _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) d epsilon state presentations _ regular) index)
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed free next ih =>
      intro choices orientations full witness epsilon state presentations regular index
      exact factoryReadback_free _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) free _ d state _ _
        (ih choices orientations
          (generalCutOutput_free_isFull _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) full) witness epsilon
          (freeReader _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) d state)
          (canonicalFamily (generalCutOutputData_wellFormed _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) true))
          (freeReader_regularContact _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) d epsilon state presentations _ regular) index)
  | collisionKeep path site kind shape free next ih =>
      intro choices orientations full witness epsilon state presentations regular index
      exact factoryReadback_free _ path (Finset.univ.erase site) free _ d state _ _
        (ih choices.2 orientations (generalCutOutput_free_isFull _ path
          (Finset.univ.erase site) full) witness epsilon
          (freeReader _ path (Finset.univ.erase site) d state)
          (canonicalFamily (generalCutOutputData_wellFormed _ path (Finset.univ.erase site) true))
          (freeReader_regularContact _ path (Finset.univ.erase site) d epsilon state
            presentations _ regular) index)
  | collisionSelect path site kind shape free next ih =>
      intro choices orientations full witness epsilon state presentations regular index
      cases index using Fin.cases with
      | zero =>
          exact selectedC_head _ path site full kind shape choices.1 free
            d epsilon state presentations regular
      | succ index =>
          exact factoryReadback_free _ path (Finset.univ.erase site) free _ d state _ _
            (ih choices.2 orientations (generalCutOutput_free_isFull _ path
              (Finset.univ.erase site) full) witness epsilon
              (freeReader _ path (Finset.univ.erase site) d state)
              (canonicalFamily (generalCutOutputData_wellFormed _ path (Finset.univ.erase site) true))
              (freeReader_regularContact _ path (Finset.univ.erase site) d epsilon state
                presentations _ regular) index)

/-- Every actual selected terminal has the SAME factory F and C normal
as the flattened original-state reader; O retains its complete phase-pair
copying law. These are pointwise conclusions, not source or Y hypotheses. -/
theorem terminal_F_and_collision_of_regular
    (selection : Selection tree) (choices : Choices selection)
    (orientations : Orientations selection)
    (witness : IncomingWitness selection choices orientations) (full : data.IsFull)
    (terminal : ↥(selectedTerminalComponents selection))
    (atom : (terminalData tree terminal.val).incidence.Atom)
    (p : (terminalData tree terminal.val).incidence.Definition73AtomBranchPresentation atom)
    (side : Side)
    (H : Definition73FixedEdge (terminalData tree terminal.val).incidence)
    (F : Definition73StarEdge (terminalData tree terminal.val).incidence)
    (slotH : H.val = if side = .bottom then p.bottomEdgeAtSlot 0 else p.topEdgeAtSlot 0)
    (slotF : F.val = if side = .bottom then p.bottomEdgeAtSlot 1 else p.topEdgeAtSlot 1)
    (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ original, state ∈
      (presentations original).definition73RegularContactStateSet epsilon) :
    let localState := terminalState tree d
      (definition73RestrictFixedPhase d data.incidence state.1)
      (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal.val
    let value := parameterCoordinates selection d
      (parameterReader selection choices orientations full d epsilon state)
      ((selectedAtomTerminalEquiv selection).symm terminal)
    (localState.1 F.val).2 = value.2.1 ∧
      ((terminalData tree terminal.val).incidence.atomKind atom = .C →
        (p.outgoingPhasePair localState.1).1.2 =
          HardSphere.postVelocity (p.incomingPhasePair localState.1).1.2
            (p.incomingPhasePair localState.1).2.2 value.2.2 ∧
        (p.outgoingPhasePair localState.1).2.2 =
          HardSphere.postPartnerVelocity (p.incomingPhasePair localState.1).1.2
            (p.incomingPhasePair localState.1).2.2 value.2.2) ∧
      ((terminalData tree terminal.val).incidence.atomKind atom = .O →
        p.outgoingPhasePair localState.1 = p.incomingPhasePair localState.1) := by
  obtain ⟨index, rfl⟩ := (selectedTerminalEquiv selection).surjective terminal
  have coordinate : (selectedAtomTerminalEquiv selection).symm
      (selectedTerminalEquiv selection index) = selectedAtomEquiv selection index :=
    (selectedAtomTerminalEquiv selection).symm_apply_apply _
  dsimp only
  rw [coordinate]
  have read := selected_readback selection d choices orientations full witness
    epsilon state presentations regular index
  rw [← coordinates_valueAt] at read
  have factory := read atom p side H F slotH slotF
  refine ⟨factory.1, ?_, ?_⟩
  · intro kind
    have kindRead := selectedTerminalAtom_kind selection
      (selectedTerminalEquiv selection index) atom
    rw [coordinate] at kindRead
    exact factory.2 (kindRead.symm.trans kind)
  · intro kind
    have contact := terminal_regularContact_of_allEdge tree d presentations epsilon state regular
      (selectedTerminalEquiv selection index).val atom
    have same : terminalState tree d
        (definition73RestrictFixedPhase d data.incidence state.1)
        (definition73RestrictStarPhase d data.incidence state.1, state.2)
        (selectedTerminalEquiv selection index).val ∈
        p.definition73RegularContactStateSet epsilon := by
      rw [definition73RegularContactStateSet_eq_of_presentation
        (terminalWellFormed tree (selectedTerminalEquiv selection index).val).linePathWellFormed
        p (terminalPresentations tree presentations (selectedTerminalEquiv selection index).val atom)
        epsilon]
      exact contact
    simpa only [kind, definition73SerialOutput] using same.2.2

end

end Boltzmann.Molecule.ActualMixedTerminalReadback

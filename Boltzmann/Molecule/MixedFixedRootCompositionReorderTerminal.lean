module

public import Boltzmann.Molecule.MixedFixedRootCompositionReorderSelected
public import Boltzmann.Molecule.ActualSelectedCTerminalReadback
public import Boltzmann.Molecule.ActualSelectedTerminalPartnerHead
public import Boltzmann.Molecule.ActualRawTerminalFreeDescent
public import Boltzmann.Molecule.Definition73RegularPresentationInvariance

/-!
# The (9.66) reordering, file 6: the selected terminals read back

Locked arXiv:2408.07818v3, the input of Proposition 9.9 after (9.75)
(printed pp. 88–90): at every selected normal-`{3}` terminal, the partner
velocity of its fixed edge is the selected velocity parameter, a selected C
atom scatters its incoming pair with the selected normal, and a selected O
atom copies its incoming pair. The projected normal of a selected O leaf is
zero; no O contact normal is identified with the outer angle.

`terminalReadback` proves the interface's `TerminalReadbackStatement` on
every co-spine, from the readback graph alone (original regular contact of
every atom and the literal parameter readback), for EVERY presentation of the
terminal atom and the genuine slot equations of its fixed edge `H` and the
same-side free edge `F`. The four-case induction follows the head-first
selected order: an inherited terminal reads the complete free reader of its
cut (kept or selected), a selected O head reuses the existing partner-head
theorem (`fixedTerminal_F_velocity_of_regular`), and a selected C head reuses
the existing C readback (`fixedTerminal_F_and_reflection_of_regular`).

`overlapVelocityImage_inputs` restates the conclusion, together with the
original O copies of every original O atom read from the same regular state,
in exactly the premise shape of
`ActualOverlapVelocityImage.exists_overlap_selected_velocity_image` (literal
slot velocities of the terminal states at the restricted original state) for
any geometry `atom, p, side, H, F` with its slot equations, and the selected
velocity at every `F` slot.

Pointwise conclusions on the graph only: no source identity, no angular AE
transfer, no copied-boundary or fixed-angle support claim, no Y construction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.Reorder

open Classical
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalLocalLaws ActualTerminalAtomPartition ActualComponentCarrierPartition
open ActualTerminalCutClass ActualThreeOriginalAtomReadback
open ActualMixedParameterReader
open ActualNativeFreeSpine ActualNativeKeptFreeReadback ActualRawTerminalFreeDescent
open ActualGeneralFreeFullness
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open RawIncidence.Definition73AtomBranchPresentation

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}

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

/-- The selected O head: the existing partner-head theorem on a dummy free
leaf, then the independence of the fixed terminal state from the free tree. -/
private theorem selectedO_head
    {source target : MoleculeData} (deletion : ODeletion source target)
    (shape : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree Finset.univ Finset.univ)
    (free : CutTree (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true)
      (generalCutOutputData_wellFormed source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true))
    (next : CoSpine free)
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

/-- The selected C head: the existing C terminal readback with the chosen
geometry. -/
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

/-- Every head-first selected coordinate reads back at its own terminal. -/
private theorem selected_readback (spine : CoSpine tree) (d : ℕ) :
    ∀ (choices : Choices spine) (orientations : Orientations spine)
      (full : data.IsFull), IncomingWitness spine choices orientations →
      ∀ (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
        (presentations : data.incidence.Definition73AtomBranchPresentationFamily),
        (∀ original, state ∈
          (presentations original).definition73RegularContactStateSet epsilon) →
        ∀ index : Fin (selectedCount spine),
          FactoryReadback tree d state (selectedAtomAt spine index)
            (indexedParameter spine d
              (parameterReader spine choices orientations full d epsilon state) index) := by
  induction spine with
  | leaf _ _ =>
      intro choices orientations full witness epsilon state presentations regular index
      exact Fin.elim0 index
  | @kept data wf selection step free next ih =>
      intro choices orientations full witness epsilon state presentations regular index
      exact factoryReadback_free data wf selection free _ d state _ _
        (ih choices orientations (generalCutOutput_free_isFull data wf selection full) witness
          epsilon (freeReader data wf selection d state)
          (canonicalFamily (generalCutOutputData_wellFormed data wf selection true))
          (freeReader_regularContact data wf selection d epsilon state presentations _ regular)
          index)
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
              (freeReader _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) d
                state)
              (canonicalFamily (generalCutOutputData_wellFormed _ deletion.sourceWellFormed
                (Finset.univ.erase deletion.site.atom) true))
              (freeReader_regularContact _ deletion.sourceWellFormed
                (Finset.univ.erase deletion.site.atom) d epsilon state presentations _ regular)
              index)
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
              (canonicalFamily (generalCutOutputData_wellFormed _ path (Finset.univ.erase site)
                true))
              (freeReader_regularContact _ path (Finset.univ.erase site) d epsilon state
                presentations _ regular) index)

/-- On the graph, the head-first parameter read on the state is the
terminal-named time, partner and (for C) normal of the angle tuple. -/
private theorem indexed_reader_of_graph (spine : CoSpine tree) (choices : Choices spine)
    (orientations : Orientations spine) (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    (omega : ↥(selectedTerminalComponents spine) → HardSphere.CollisionNormal d)
    (time : ↥(selectedTerminalComponents spine) → ℝ)
    (velocity : ↥(selectedTerminalComponents spine) → Velocity d)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (same : parameterProjection spine d ((terminalCoordinates spine d).symm
        (fun terminal => (time terminal, (omega terminal, velocity terminal)))) =
      parameterReader spine choices orientations full d epsilon state)
    (index : Fin (selectedCount spine)) :
    indexedParameter spine d (parameterReader spine choices orientations full d epsilon state)
        index =
      (time (selectedTerminalEquiv spine index), (velocity (selectedTerminalEquiv spine index),
        if data.incidence.atomKind (selectedAtomAt spine index) = .C then
          (omega (selectedTerminalEquiv spine index) : Velocity d) else 0)) := by
  rw [← same, ← parameterCoordinates_selectedAtomEquiv,
    parameterCoordinates_parameterProjection spine d _ (selectedAtomEquiv spine index)]
  simp only [MeasurableEquiv.apply_symm_apply]
  rfl

/-- **Selected terminals read back** (`TerminalReadbackStatement`): on the
readback graph, at every selected terminal, for every presentation of its atom
and the genuine slot equations of its fixed edge and same-side free edge, the
free-edge velocity is the selected velocity, a C atom scatters with the
selected normal, and an O atom copies its incoming pair. -/
theorem terminalReadback : TerminalReadbackStatement := by
  intro data wf tree spine choices orientations witness full d epsilon presentations omega time
    velocity state graph terminal atom p side H F slotH slotF
  obtain ⟨regular, same⟩ := graph
  obtain ⟨index, rfl⟩ := (selectedTerminalEquiv spine).surjective terminal
  have factory := selected_readback spine d choices orientations full witness epsilon state
    presentations regular index atom p side H F slotH slotF
  rw [indexed_reader_of_graph spine choices orientations full d epsilon omega time velocity
    state same index] at factory
  dsimp only at factory ⊢
  have coordinate : (selectedAtomTerminalEquiv spine).symm (selectedTerminalEquiv spine index) =
      selectedAtomEquiv spine index :=
    (selectedAtomTerminalEquiv spine).symm_apply_apply _
  have kindRead := selectedTerminalAtom_kind spine (selectedTerminalEquiv spine index) atom
  rw [coordinate, selectedAtomEquiv_apply] at kindRead
  refine ⟨factory.1, ?_, ?_⟩
  · intro kind
    have originalKind : data.incidence.atomKind (selectedAtomAt spine index) = .C :=
      kindRead.symm.trans kind
    have collision := factory.2 originalKind
    rw [ite_eq_left originalKind] at collision
    exact collision
  · intro kind
    have contact := terminal_regularContact_of_allEdge tree d presentations epsilon state regular
      (selectedTerminalEquiv spine index).val atom
    have sameContact : terminalState tree d
        (definition73RestrictFixedPhase d data.incidence state.1)
        (definition73RestrictStarPhase d data.incidence state.1, state.2)
        (selectedTerminalEquiv spine index).val ∈
        p.definition73RegularContactStateSet epsilon := by
      rw [definition73RegularContactStateSet_eq_of_presentation
        (terminalWellFormed tree (selectedTerminalEquiv spine index).val).linePathWellFormed
        p (terminalPresentations tree presentations (selectedTerminalEquiv spine index).val atom)
        epsilon]
      exact contact
    simpa only [kind, definition73SerialOutput] using sameContact.2.2

private theorem glue_restrict (d : ℕ) (M : RawIncidence)
    (phase : Definition73AllEdgePhaseConfiguration d M) :
    definition73GlueFixedPhase d M (definition73RestrictFixedPhase d M phase)
      (definition73RestrictStarPhase d M phase) = phase := by
  funext edge
  by_cases star : edge ∈ M.starEdges
  · exact definition73GlueFixedPhase_apply_star d M _ _ ⟨edge, star⟩
  · exact definition73GlueFixedPhase_apply_fixed d M _ _
      ⟨edge, (M.not_mem_starEdges_iff_mem_fixedEndEdges edge).mp star⟩

/-- **The C-scattering / O-copy inputs of the actual velocity image**
(`ActualOverlapVelocityImage.exists_overlap_selected_velocity_image`), on the
readback graph, for any slot geometry of the selected terminals: the original
O copies of every original O atom at the glued restricted state, the literal
slot velocities of a selected C terminal scattered by its selected normal, the
copied slot velocities of a selected O terminal, and the selected velocity at
every `F` slot. The restricted state is the consumer's `originalFixed` and
`input`; the normals are the terminal-named outer angles of selected C atoms
only. -/
theorem overlapVelocityImage_inputs (spine : CoSpine tree) (choices : Choices spine)
    (orientations : Orientations spine) (witness : IncomingWitness spine choices orientations)
    (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (omega : ↥(selectedTerminalComponents spine) → HardSphere.CollisionNormal d)
    (time : ↥(selectedTerminalComponents spine) → ℝ)
    (velocity : ↥(selectedTerminalComponents spine) → Velocity d)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (graph : (parameterProjection spine d ((terminalCoordinates spine d).symm
        (fun terminal => (time terminal, (omega terminal, velocity terminal)))), state) ∈
      readbackGraph spine choices orientations full d epsilon presentations)
    (atom : (t : ↥(selectedTerminalComponents spine)) → (terminalData tree t.1).incidence.Atom)
    (p : (t : ↥(selectedTerminalComponents spine)) →
      (terminalData tree t.1).incidence.Definition73AtomBranchPresentation (atom t))
    (side : ↥(selectedTerminalComponents spine) → Side)
    (H : (t : ↥(selectedTerminalComponents spine)) →
      Definition73FixedEdge (terminalData tree t.1).incidence)
    (F : (t : ↥(selectedTerminalComponents spine)) →
      Definition73StarEdge (terminalData tree t.1).incidence)
    (slots : ∀ t : ↥(selectedTerminalComponents spine),
      (H t).1 = (if side t = .bottom then (p t).bottomEdgeAtSlot 0 else (p t).topEdgeAtSlot 0) ∧
      (F t).1 = (if side t = .bottom then (p t).bottomEdgeAtSlot 1 else (p t).topEdgeAtSlot 1)) :
    let originalFixed := definition73RestrictFixedPhase d data.incidence state.1
    let input : Definition73RealAssociatedVariables d data.incidence :=
      (definition73RestrictStarPhase d data.incidence state.1, state.2)
    let read := fun (t : ↥(selectedTerminalComponents spine))
        (edge : (terminalData tree t.val).incidence.Edge) =>
      ((terminalState tree d originalFixed input t.val).1 edge).2
    (∀ original : data.incidence.Atom, data.incidence.atomKind original = .O →
      (presentations original).outgoingPhasePair
          (definition73GlueFixedPhase d data.incidence originalFixed input.1) =
        (presentations original).incomingPhasePair
          (definition73GlueFixedPhase d data.incidence originalFixed input.1)) ∧
    (∀ t : ↥(selectedTerminalComponents spine),
      (terminalData tree t.val).incidence.atomKind (atom t) = .C →
        read t ((p t).topEdgeAtSlot 0) =
          HardSphere.postVelocity (read t ((p t).bottomEdgeAtSlot 0))
            (read t ((p t).bottomEdgeAtSlot 1)) (omega t : Velocity d) ∧
        read t ((p t).topEdgeAtSlot 1) =
          HardSphere.postPartnerVelocity (read t ((p t).bottomEdgeAtSlot 0))
            (read t ((p t).bottomEdgeAtSlot 1)) (omega t : Velocity d)) ∧
    (∀ t : ↥(selectedTerminalComponents spine),
      (terminalData tree t.val).incidence.atomKind (atom t) = .O →
        read t ((p t).topEdgeAtSlot 0) = read t ((p t).bottomEdgeAtSlot 0) ∧
        read t ((p t).topEdgeAtSlot 1) = read t ((p t).bottomEdgeAtSlot 1)) ∧
    (∀ t : ↥(selectedTerminalComponents spine), read t (F t).val = velocity t) := by
  intro originalFixed input read
  have terminal (t : ↥(selectedTerminalComponents spine)) :=
    terminalReadback spine choices orientations witness full d epsilon presentations omega time
      velocity state graph t (atom t) (p t) (side t) (H t) (F t) (slots t).1 (slots t).2
  refine ⟨?_, ?_, ?_, fun t => (terminal t).1⟩
  · intro original kind
    have glued : definition73GlueFixedPhase d data.incidence originalFixed input.1 = state.1 :=
      glue_restrict d data.incidence state.1
    rw [glued]
    simpa only [kind, definition73SerialOutput] using (graph.1 original).2.2
  · intro t kind
    exact (terminal t).2.1 kind
  · intro t kind
    have copied := (terminal t).2.2 kind
    exact ⟨congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1.2) copied,
      congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2) copied⟩

end

end Boltzmann.Molecule.MixedFixedRootComposition.Reorder

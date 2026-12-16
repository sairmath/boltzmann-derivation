module

public import Boltzmann.Molecule.ActualSelectedParameterCoordinates
public import Boltzmann.Molecule.ActualSelectedSpineTerminalMap
public import Boltzmann.Molecule.ActualSelectedTerminalPartnerHead
public import Boltzmann.Molecule.ActualRawTerminalFreeDescent

/-!
# Finite SAME-factory terminal partner readback

The private induction uses the inverse actual-original-atom coordinates.
Its local slot description is discharged in the public theorem by the
SAME genuine factory presentation and H/F equations. Values off selected
atoms are irrelevant zero velocities, not a new enumeration or matching.

Every descent uses the actual freeReader of the arbitrary original state,
pointwise regular-contact covariance and the actual inherited terminal.
The selected head uses C2346 with the SAME IncomingWitness. All original
dimensions, radii, clocks and empty terminal components are retained.
No source-AE, new graph, measure identity or Y support is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSelectedTerminalPartnerReadback

open Classical
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualNativeFreeSpine ActualNativeKeptFreeReadback ActualSelectedFreeSpineAngular
open ActualSelectedSpineOriginalFlux ActualSelectedSpineParameterReader
open ActualSelectedParameterCoordinates ActualSelectedSpineTerminalMap
open ActualTerminalAtomPartition ActualTerminalCutClass ActualComponentCarrierPartition
open ActualSelectedTerminalPartnerHead ActualRawTerminalFreeDescent
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers

noncomputable section

private def SlotDescription {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (values : data.incidence.Atom → ℝ × Velocity d) (original : data.incidence.Atom) : Prop :=
  ∃ (atom : (terminalData tree (terminalOfOriginalAtom tree original)).incidence.Atom)
    (p : (terminalData tree (terminalOfOriginalAtom tree original)).incidence.Definition73AtomBranchPresentation atom)
    (side : Side),
    (terminalData tree (terminalOfOriginalAtom tree original)).incidence.edgeForm
      (if side = .bottom then p.bottomEdgeAtSlot 0 else p.topEdgeAtSlot 0) = .nonemptyEnd .fixed ∧
    values original = (state.2 original,
      ((terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
        (definition73RestrictStarPhase d data.incidence state.1, state.2)
        (terminalOfOriginalAtom tree original)).1
          (if side = .bottom then p.bottomEdgeAtSlot 1 else p.topEdgeAtSlot 1)).2)

private theorem slotDescription_free
    (data : MoleculeData) (wf : data.WellFormed) (selection : Finset data.incidence.Atom)
    (free : CutTree (generalCutOutputData data wf selection true)
      (generalCutOutputData_wellFormed data wf selection true))
    (fixed : CutTree (generalCutOutputData data wf selection false)
      (generalCutOutputData_wellFormed data wf selection false))
    (d : ℕ) (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (values : data.incidence.Atom → ℝ × Velocity d)
    (original : (generalCutOutputData data wf selection true).incidence.Atom)
    (description : SlotDescription (.cut selection free fixed) d state values
      (generalCutOutputAtomEquiv data wf selection true original).val) :
    SlotDescription free d (freeReader data wf selection d state)
      (fun atom => values (generalCutOutputAtomEquiv data wf selection true atom).val)
      original := by
  unfold SlotDescription at description ⊢
  rw [terminalOfOriginalAtom_inl] at description
  obtain ⟨atom, p, side, fixedPort, read⟩ := description
  refine ⟨atom, p, side, fixedPort, ?_⟩
  rw [terminalState_inl_raw] at read
  exact read

private theorem headReader_eq_of_slotDescription
    {source target : MoleculeData} (deletion : ODeletion source target)
    (shape : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree Finset.univ Finset.univ)
    (free : CutTree (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true)
      (generalCutOutputData_wellFormed source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true))
    (rest : FreeSpine free) (next : Mask rest)
    (choices : Choices (.normalSelect deletion shape free rest next))
    (orientations : Orientations (.normalSelect deletion shape free rest next))
    (witness : IncomingWitness (.normalSelect deletion shape free rest next) choices orientations)
    (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ original, state ∈
      (presentations original).definition73RegularContactStateSet epsilon)
    (values : source.incidence.Atom → ℝ × Velocity d)
    (description : SlotDescription
      (CutTree.cut (data := source) (wellFormed := deletion.sourceWellFormed)
        (Finset.univ.erase deletion.site.atom) free
        (.leaf (generalCutOutputData source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) false)
          (generalCutOutputData_wellFormed source deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) false)))
      d state values deletion.site.atom) :
    headParameterReader source deletion.sourceWellFormed deletion.site.atom orientations.1 d state =
      values deletion.site.atom := by
  let S := Finset.univ.erase deletion.site.atom
  let B := generalCutOutputData source deletion.sourceWellFormed S false
  let wfB := generalCutOutputData_wellFormed source deletion.sourceWellFormed S false
  let fixed : CutTree B wfB := .leaf B wfB
  let childAtom := (generalCutOutputAtomEquiv source deletion.sourceWellFormed S false).symm
    ⟨deletion.site.atom, by simp [S]⟩
  let component := ((atomSigmaEquiv B wfB).symm childAtom).1
  have decoded : (generalCutOutputAtomEquiv source deletion.sourceWellFormed S false childAtom).val =
      deletion.site.atom :=
    congrArg Subtype.val ((generalCutOutputAtomEquiv source deletion.sourceWellFormed S false).apply_symm_apply _)
  have owner : terminalOfOriginalAtom (.cut S free fixed) deletion.site.atom =
      fixedTerminal deletion free component := by
    have leafOwner : terminalOfOriginalAtom fixed childAtom = component := rfl
    have original := congrArg (terminalOfOriginalAtom (.cut S free fixed)) decoded.symm
    exact original.trans ((terminalOfOriginalAtom_inr S free fixed childAtom).trans
      (congrArg (fun t : TerminalComponent fixed =>
        (Sum.inr t : TerminalComponent (.cut S free fixed))) leafOwner))
  unfold SlotDescription at description
  rw [owner] at description
  obtain ⟨atom, p, side, fixedPort, read⟩ := description
  have partner := fixedTerminal_partner_velocity_of_regular deletion shape free rest next
    choices orientations witness component atom p side fixedPort epsilon state presentations regular
  exact (read.trans (congrArg (fun v : Velocity d => (state.2 deletion.site.atom, v))
    partner)).symm

private theorem parameterReader_eq_inverse_of_slots
    {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    {spine : FreeSpine tree} (mask : Mask spine) (d : ℕ) :
    ∀ (choices : Choices mask) (orientations : Orientations mask),
      IncomingWitness mask choices orientations → ∀ (epsilon : ℝ)
      (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
      (presentations : data.incidence.Definition73AtomBranchPresentationFamily),
      (∀ original, state ∈ (presentations original).definition73RegularContactStateSet epsilon) →
      ∀ values : data.incidence.Atom → ℝ × Velocity d,
      (∀ original ∈ selectedOriginalAtoms mask, SlotDescription tree d state values original) →
      parameterReader mask orientations d state =
        (parameterCoordinates mask d).symm (fun atom => values atom.val) := by
  induction mask with
  | leaf data wf =>
      intro choices orientations witness epsilon state presentations regular values descriptions
      exact Subsingleton.elim _ _
  | normalKeep deletion shape free rest next ih =>
      intro choices orientations witness epsilon state presentations regular values descriptions
      rw [parameterCoordinates_symm_normalKeep]
      apply ih choices orientations witness epsilon
        (freeReader _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) d state)
        (canonicalFamily (generalCutOutputData_wellFormed _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true))
        (freeReader_regularContact _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom)
          d epsilon state presentations _ regular)
        (fun atom => values (generalCutOutputAtomEquiv _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true atom).val)
      intro original member
      apply slotDescription_free _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) free _ d state values original
      exact descriptions _ (Finset.mem_map.mpr ⟨original, member, rfl⟩)
  | normalSelect deletion shape free rest next ih =>
      intro choices orientations witness epsilon state presentations regular values descriptions
      rw [parameterCoordinates_symm_normalSelect]
      apply Prod.ext
      · exact headReader_eq_of_slotDescription deletion shape free rest next choices orientations
          witness d epsilon state presentations regular values
          (descriptions _ (Finset.mem_insert_self _ _))
      · apply ih choices.2 orientations.2 witness.2 epsilon
          (freeReader _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) d state)
          (canonicalFamily (generalCutOutputData_wellFormed _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) true))
          (freeReader_regularContact _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom)
            d epsilon state presentations _ regular)
          (fun atom => values (generalCutOutputAtomEquiv _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) true atom).val)
        intro original member
        apply slotDescription_free _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) free _ d state values original
        exact descriptions _ (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨original, member, rfl⟩))
  | sameSideTwo deletion shape sameSide free rest next ih =>
      intro choices orientations witness epsilon state presentations regular values descriptions
      rw [parameterCoordinates_symm_sameSideTwo]
      apply ih choices orientations witness epsilon
        (freeReader _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) d state)
        (canonicalFamily (generalCutOutputData_wellFormed _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true))
        (freeReader_regularContact _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom)
          d epsilon state presentations _ regular)
        (fun atom => values (generalCutOutputAtomEquiv _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true atom).val)
      intro original member
      apply slotDescription_free _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) free _ d state values original
      exact descriptions _ (Finset.mem_map.mpr ⟨original, member, rfl⟩)
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed free rest next ih =>
      intro choices orientations witness epsilon state presentations regular values descriptions
      rw [parameterCoordinates_symm_mixedTwo]
      apply ih choices orientations witness epsilon
        (freeReader _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) d state)
        (canonicalFamily (generalCutOutputData_wellFormed _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true))
        (freeReader_regularContact _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom)
          d epsilon state presentations _ regular)
        (fun atom => values (generalCutOutputAtomEquiv _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true atom).val)
      intro original member
      apply slotDescription_free _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) free _ d state values original
      exact descriptions _ (Finset.mem_map.mpr ⟨original, member, rfl⟩)

/-- The SAME actual factory F at EVERY selected terminal is exactly the
corresponding flattened parameter partner reader on arbitrary original regular
states. The only supplied slot equations are the genuine factory H/F outputs;
no partner-coordinate matching, Y membership or source support is assumed. -/
theorem terminal_F_eq_parameterCoordinates_of_regular
    {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    {spine : FreeSpine tree} (mask : Mask spine)
    (choices : Choices mask) (orientations : Orientations mask)
    (witness : IncomingWitness mask choices orientations)
    (atom : (t : ↥(selectedTerminalComponents mask)) → (terminalData tree t.val).incidence.Atom)
    (p : (t : ↥(selectedTerminalComponents mask)) →
      (terminalData tree t.val).incidence.Definition73AtomBranchPresentation (atom t))
    (side : ↥(selectedTerminalComponents mask) → Side)
    (H : (t : ↥(selectedTerminalComponents mask)) → Definition73FixedEdge (terminalData tree t.val).incidence)
    (F : (t : ↥(selectedTerminalComponents mask)) → Definition73StarEdge (terminalData tree t.val).incidence)
    (slots : ∀ t : ↥(selectedTerminalComponents mask),
      (H t).val = (if side t = .bottom then (p t).bottomEdgeAtSlot 0 else (p t).topEdgeAtSlot 0) ∧
      (F t).val = (if side t = .bottom then (p t).bottomEdgeAtSlot 1 else (p t).topEdgeAtSlot 1))
    (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ original, state ∈
      (presentations original).definition73RegularContactStateSet epsilon)
    (terminal : ↥(selectedTerminalComponents mask)) :
    ((terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
      (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal.val).1
        (F terminal).val).2 =
      (parameterCoordinates mask d (parameterReader mask orientations d state)
        ((selectedAtomTerminalEquiv mask).symm terminal)).2 := by
  let values : data.incidence.Atom → ℝ × Velocity d := fun original =>
    if selected : original ∈ selectedOriginalAtoms mask then
      (state.2 original,
        ((terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
          (definition73RestrictStarPhase d data.incidence state.1, state.2)
          (selectedAtomTerminalEquiv mask ⟨original, selected⟩).val).1
            (F (selectedAtomTerminalEquiv mask ⟨original, selected⟩)).val).2)
    else (state.2 original, 0)
  have descriptions : ∀ original ∈ selectedOriginalAtoms mask,
      SlotDescription tree d state values original := by
    intro original selected
    let t := selectedAtomTerminalEquiv mask ⟨original, selected⟩
    change ∃ (a : (terminalData tree t.val).incidence.Atom)
      (q : (terminalData tree t.val).incidence.Definition73AtomBranchPresentation a)
      (s : Side),
      (terminalData tree t.val).incidence.edgeForm
        (if s = .bottom then q.bottomEdgeAtSlot 0 else q.topEdgeAtSlot 0) = .nonemptyEnd .fixed ∧
      values original = (state.2 original,
        ((terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
          (definition73RestrictStarPhase d data.incidence state.1, state.2) t.val).1
          (if s = .bottom then q.bottomEdgeAtSlot 1 else q.topEdgeAtSlot 1)).2)
    refine ⟨atom t, p t, side t, ?_, ?_⟩
    · rw [← (slots t).1]
      exact ((terminalData tree t.val).incidence.mem_fixedEndEdges (H t).val).mp (H t).property
    · simp only [values, dite_eq_left selected]
      exact congrArg (fun edge => (state.2 original,
        ((terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
          (definition73RestrictStarPhase d data.incidence state.1, state.2) t.val).1 edge).2))
        (slots t).2
  have inverse := parameterReader_eq_inverse_of_slots mask d choices orientations witness
    epsilon state presentations regular values descriptions
  have coordinates : parameterCoordinates mask d (parameterReader mask orientations d state) =
      fun original => values original.val := by
    rw [inverse, Equiv.apply_symm_apply]
  have velocity := congrArg Prod.snd
    (congrFun coordinates ((selectedAtomTerminalEquiv mask).symm terminal))
  have readValue : (values ((selectedAtomTerminalEquiv mask).symm terminal).val).2 =
      ((terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
        (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal.val).1
        (F terminal).val).2 := by
    dsimp only [values]
    rw [dite_eq_left ((selectedAtomTerminalEquiv mask).symm terminal).property]
    change ((terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
      (definition73RestrictStarPhase d data.incidence state.1, state.2)
      ((selectedAtomTerminalEquiv mask) ((selectedAtomTerminalEquiv mask).symm terminal)).val).1
        (F ((selectedAtomTerminalEquiv mask) ((selectedAtomTerminalEquiv mask).symm terminal))).val).2 = _
    rw [Equiv.apply_symm_apply]
  exact readValue.symm.trans velocity.symm

end

end Boltzmann.Molecule.ActualSelectedTerminalPartnerReadback

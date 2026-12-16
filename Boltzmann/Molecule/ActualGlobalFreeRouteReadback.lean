module

public import Boltzmann.Molecule.ActualCutFreeRouteReadback
public import Boltzmann.Molecule.ActualCutTreeRegularContact

/-!
# Genuine-source readback for the actual global free-origin decoder


The SAME C1776 decoder and specified creation-event location are used.
Inherited labels read the original star phase unconditionally. At a birth,
original regular contact supplies the actual affected-bond diagonal; the
one-cut route reads its own fixed copy. That copy is retained through the
entire fixed subtree. Deeper events use the actual child input and its
causally reconstructed fixed boundary, not independent terminal values.

The result is full phase equality on genuine original regular-contact
states, hence velocity equality. All original fixed parameters, signed
clocks and empty components remain. No all-node diagonal, readback law,
anchor injection or independent terminal source is assumed. This is not
the arbitrary selected-terminal-only assignment scope of Proposition 9.9.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

namespace Boltzmann.Molecule.ActualGlobalFreeRouteReadback

open Classical
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalCoordinateChart
open ActualTerminalBoundaryCausality ActualTerminalStarOrigin ActualTerminalRetainedFixed
open ActualCreatedFixedOrigin ActualCreatedEventOrigin ActualGlobalFreeFixedRoute
open ActualCutFreeRouteReadback ActualCutTreeRegularContact GeneralCutFreeFixedParameters
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputVolume
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutOrderedCoordinates
open MoleculeData.GeneralCutAnchoredIntegral
open RawIncidence.OvSegment RawIncidence.OvSegment.AffectedSegmentPorts
open RawIncidence.OvSegment.GeneralCutFixedData RawIncidence.OvSegment.GeneralCutStarData
open RawIncidence.OvSegment.GeneralCutPhaseReader RawIncidence.OvSegment.GeneralCutPhaseVolume
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction
open RawIncidence.OvSegment.GeneralCutRegularContactSupport

noncomputable section

private theorem retained_phase {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ)
    (input : Definition73RealAssociatedVariables d data.incidence)
    (edge : TerminalNonemptyFree tree) (original : OriginalNonemptyFree data.incidence)
    (decoded : freeOriginDecode tree edge = Sum.inl original) :
    (terminalMeasurableEquiv tree d input edge.1).1 edge.2.val = input.1 original.val := by
  rw [terminalMeasurableEquiv_phase]
  exact congrArg input.1 (freeOriginDecode_original_readback tree edge original decoded)

section Cut

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

private theorem child_contact (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (input : Definition73RealAssociatedVariables d data.incidence)
    (regular : ∀ atom : data.incidence.Atom,
      (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2) ∈
        (presentations atom).definition73RegularContactStateSet epsilon) (side : Bool) :
    ∀ atom : (generalCutOutputData data wellFormed selection side).incidence.Atom,
      generalCutOutputParameterizedState data wellFormed selection d side
        (generalCutAnchoredParameters data wellFormed selection d originalFixed
          (generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d input).1)
        (generalCutOutputIntegratedInput data wellFormed selection d side
          (generalCutRealAssociatedMeasurableEquiv wellFormed.linePathWellFormed
            wellFormed.parentAcyclic selection d input)) ∈
        (generalCutOutputBranchPresentationFamily data wellFormed selection side
          (generalCutOriginalBranchPresentationFamily wellFormed.linePathWellFormed
            wellFormed.parentAcyclic selection presentations) atom).definition73RegularContactStateSet epsilon := by
  intro atom
  let whole := generalCutOriginalBranchPresentationFamily wellFormed.linePathWellFormed
    wellFormed.parentAcyclic selection presentations
  have contact := generalCutOriginalState_regularContact wellFormed.linePathWellFormed
    wellFormed.parentAcyclic selection d presentations epsilon
      (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2) regular
  have output := ((generalCutOutputRealization data wellFormed selection side).definition73RegularContactStateSet_pullback_iff
      (generalCutOutputBranchPresentationFamily data wellFormed selection side whole atom)
      (whole (generalCutOutputAtomEquiv data wellFormed selection side atom).val)
      (generalCutPhaseReader wellFormed.linePathWellFormed wellFormed.parentAcyclic selection d
        (definition73GlueFixedPhase d data.incidence originalFixed input.1), input.2)
      epsilon).mpr (contact _)
  change generalCutOutputState data wellFormed selection side
    (generalCutPhaseReader wellFormed.linePathWellFormed wellFormed.parentAcyclic selection d
      (definition73GlueFixedPhase d data.incidence originalFixed input.1), input.2) ∈ _ at output
  rw [generalCutAnchoredOutputState_eq_phaseReader] at output
  exact output

private theorem current_birth_phase
    (free : CutTree (generalCutOutputData data wellFormed selection true)
      (generalCutOutputData_wellFormed data wellFormed selection true))
    (fixed : CutTree (generalCutOutputData data wellFormed selection false)
      (generalCutOutputData_wellFormed data wellFormed selection false)) (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (input : Definition73RealAssociatedVariables d data.incidence)
    (diagonal : OriginalAffectedBondDiagonal wellFormed.linePathWellFormed selection d
      (definition73GlueFixedPhase d data.incidence originalFixed input.1))
    (edge : OriginalNonemptyFree (generalCutData data wellFormed selection).incidence)
    (copy : Σ edgeClass : AffectedOriginalClass wellFormed.linePathWellFormed selection,
      AffectedFixedCopy wellFormed.linePathWellFormed wellFormed.parentAcyclic selection edgeClass)
    (routed : cutFreeRoute data wellFormed selection edge = Sum.inr copy) :
    input.1 (generalCutStarEdgeEquiv wellFormed.linePathWellFormed
        wellFormed.parentAcyclic selection edge.val) =
      terminalFixedParameters (.cut selection free fixed) d originalFixed
        (terminalMeasurableEquiv (.cut selection free fixed) d input)
        (createdFixedLocation (.cut selection free fixed) (Sum.inl copy)).1
        (createdFixedLocation (.cut selection free fixed) (Sum.inl copy)).2 := by
  let outer := (generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d input).1
  let boundary := generalCutOutputFixedParameters data wellFormed selection d false
    (generalCutAnchoredParameters data wellFormed selection d originalFixed outer)
  let target := createdFixedOutput data wellFormed selection copy.1 copy.2
  have readback := cutFreeRoute_created_phase data wellFormed selection d
    (definition73GlueFixedPhase d data.incidence originalFixed input.1) diagonal edge copy routed
  rw [generalCutPhaseReader_star, definition73GlueFixedPhase_apply_star] at readback
  have fixedRead := congrArg (fun state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wellFormed selection false).incidence => state.1 target.val)
    (generalCutAnchoredOutputState_eq_phaseReader data wellFormed selection d originalFixed input false)
  change generalCutPhaseReader wellFormed.linePathWellFormed wellFormed.parentAcyclic selection d
      (definition73GlueFixedPhase d data.incidence originalFixed input.1)
      (generalCutOutputFixedEdge data wellFormed selection false
        (createdFixedOutput data wellFormed selection copy.1 copy.2)).val = _ at fixedRead
  rw [createdFixedOutput_whole, generalCutFixedEdgeEquiv_symm_new_val] at fixedRead
  change _ = definition73GlueFixedPhase d
    (generalCutOutputData data wellFormed selection false).incidence boundary _ target.val at fixedRead
  rw [definition73GlueFixedPhase_apply_fixed] at fixedRead
  change _ = terminalFixedParameters fixed d
    (generalCutOutputFixedParameters data wellFormed selection d false
      (generalCutAnchoredParameters data wellFormed selection d originalFixed
        ((terminalMeasurableEquiv free d).symm (terminalMeasurableEquiv free d outer))))
    (terminalMeasurableEquiv fixed d
      (generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d input).2)
    (terminalRetainedFixed fixed target).1 (terminalRetainedFixed fixed target).2
  rw [MeasurableEquiv.symm_apply_apply]
  exact (readback.trans fixedRead).trans
    (terminalFixedParameters_retained fixed target d boundary _).symm

end Cut

private theorem created_phase {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ) :
    ∀ (presentations : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
      (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
      (input : Definition73RealAssociatedVariables d data.incidence),
      (∀ atom : data.incidence.Atom,
        (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2) ∈
          (presentations atom).definition73RegularContactStateSet epsilon) →
      ∀ (edge : TerminalNonemptyFree tree) (event : CreatedEvent tree),
        freeOriginDecode tree edge = Sum.inr event →
        (terminalMeasurableEquiv tree d input edge.1).1 edge.2.val =
          terminalFixedParameters tree d originalFixed (terminalMeasurableEquiv tree d input)
            (createdFixedLocation tree event).1 (createdFixedLocation tree event).2 := by
  induction tree with
  | leaf data wellFormed =>
      intro presentations epsilon originalFixed input regular edge event decoded
      exact Empty.elim event
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      intro presentations epsilon originalFixed input regular edge event decoded
      let split := generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d input
      let whole := generalCutOriginalBranchPresentationFamily wellFormed.linePathWellFormed
        wellFormed.parentAcyclic selection presentations
      have diagonal := originalAffectedBondDiagonal_of_regularContact wellFormed.linePathWellFormed
        selection d presentations epsilon
        (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2) regular
      rcases edge with ⟨terminal, edge⟩
      cases terminal with
      | inl terminal =>
          replace decoded := (freeOriginDecode_inl selection free fixed ⟨terminal, edge⟩).symm.trans decoded
          cases child : freeOriginDecode free ⟨terminal, edge⟩ with
          | inl original =>
              rw [child] at decoded
              cases routed : cutFreeRoute data wellFormed selection
                  (cutOutputFreeStar data wellFormed selection (Sum.inl original)) with
              | inl inherited =>
                  simp only [routed, Sum.map_inl, id_eq, Sum.inl_ne_inr] at decoded
              | inr copy =>
                  have same : (Sum.inl copy : CreatedEvent (.cut selection free fixed)) = event := by
                    simp only [routed, Sum.map_inr] at decoded
                    exact Sum.inr.inj decoded
                  subst event
                  calc
                    _ = split.1.1 original.val := retained_phase free d split.1
                      ⟨terminal, edge⟩ original child
                    _ = input.1 (generalCutOutputOriginalStarSumEquiv data wellFormed selection
                        (Sum.inl original.val)) :=
                      generalCutOutputRealAssociatedMeasurableEquiv_free_phase data wellFormed selection d input _
                    _ = _ := current_birth_phase data wellFormed selection free fixed d originalFixed
                      input diagonal _ copy routed
          | inr childEvent =>
              have same : (Sum.inr (Sum.inl childEvent) : CreatedEvent (.cut selection free fixed)) = event := by
                simp only [child] at decoded
                exact Sum.inr.inj decoded
              subst event
              change (terminalMeasurableEquiv free d split.1 terminal).1 edge.val =
                terminalFixedParameters free d
                  (generalCutFreeFixedParameters data wellFormed selection d originalFixed)
                  (terminalMeasurableEquiv free d split.1)
                  (createdFixedLocation free childEvent).1 (createdFixedLocation free childEvent).2
              apply ihFree (generalCutOutputBranchPresentationFamily data wellFormed selection true whole)
                epsilon (generalCutFreeFixedParameters data wellFormed selection d originalFixed)
                split.1 ?_ ⟨terminal, edge⟩ childEvent child
              intro atom
              simpa only [generalCutOutputParameterizedState, generalCutOutputIntegratedInput,
                generalCutWholeOutputMeasurableEquiv_original,
                generalCutOutputFixedParameters_anchored_free] using
                child_contact data wellFormed selection d presentations epsilon originalFixed input regular true atom
      | inr terminal =>
          replace decoded := (freeOriginDecode_inr selection free fixed ⟨terminal, edge⟩).symm.trans decoded
          cases child : freeOriginDecode fixed ⟨terminal, edge⟩ with
          | inl original =>
              rw [child] at decoded
              cases routed : cutFreeRoute data wellFormed selection
                  (cutOutputFreeStar data wellFormed selection (Sum.inr original)) with
              | inl inherited =>
                  simp only [routed, Sum.map_inl, id_eq, Sum.inl_ne_inr] at decoded
              | inr copy =>
                  have same : (Sum.inl copy : CreatedEvent (.cut selection free fixed)) = event := by
                    simp only [routed, Sum.map_inr] at decoded
                    exact Sum.inr.inj decoded
                  subst event
                  calc
                    _ = split.2.1 original.val := retained_phase fixed d split.2
                      ⟨terminal, edge⟩ original child
                    _ = input.1 (generalCutOutputOriginalStarSumEquiv data wellFormed selection
                        (Sum.inr original.val)) :=
                      generalCutOutputRealAssociatedMeasurableEquiv_fixed_phase data wellFormed selection d input _
                    _ = _ := current_birth_phase data wellFormed selection free fixed d originalFixed
                      input diagonal _ copy routed
          | inr childEvent =>
              have same : (Sum.inr (Sum.inr childEvent) : CreatedEvent (.cut selection free fixed)) = event := by
                simp only [child] at decoded
                exact Sum.inr.inj decoded
              subst event
              change (terminalMeasurableEquiv fixed d split.2 terminal).1 edge.val =
                terminalFixedParameters fixed d
                  (generalCutOutputFixedParameters data wellFormed selection d false
                    (generalCutAnchoredParameters data wellFormed selection d originalFixed
                      ((terminalMeasurableEquiv free d).symm (terminalMeasurableEquiv free d split.1))))
                  (terminalMeasurableEquiv fixed d split.2)
                  (createdFixedLocation fixed childEvent).1 (createdFixedLocation fixed childEvent).2
              rw [MeasurableEquiv.symm_apply_apply]
              apply ihFixed (generalCutOutputBranchPresentationFamily data wellFormed selection false whole)
                epsilon (generalCutOutputFixedParameters data wellFormed selection d false
                  (generalCutAnchoredParameters data wellFormed selection d originalFixed split.1))
                split.2 ?_ ⟨terminal, edge⟩ childEvent child
              intro atom
              simpa only [generalCutOutputParameterizedState, generalCutOutputIntegratedInput,
                generalCutWholeOutputMeasurableEquiv_original] using
                child_contact data wellFormed selection d presentations epsilon originalFixed input regular false atom

/-- Full phase readback for every terminal nonempty free edge, along the
actual decoder, on the SAME genuine original regular-contact input. -/
theorem terminal_phase_eq_decoded_origin_of_regularContact
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (input : Definition73RealAssociatedVariables d data.incidence)
    (regular : ∀ atom : data.incidence.Atom,
      (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2) ∈
        (presentations atom).definition73RegularContactStateSet epsilon)
    (edge : TerminalNonemptyFree tree) :
    (terminalState tree d originalFixed input edge.1).1 edge.2.val.val =
      match freeOriginDecode tree edge with
      | Sum.inl original => definition73GlueFixedPhase d data.incidence originalFixed input.1 original.val.val
      | Sum.inr event => terminalFixedParameters tree d originalFixed
          (terminalMeasurableEquiv tree d input)
          (createdFixedLocation tree event).1 (createdFixedLocation tree event).2 := by
  change definition73GlueFixedPhase d (terminalData tree edge.1).incidence _ _ edge.2.val.val = _
  rw [definition73GlueFixedPhase_apply_star]
  cases decoded : freeOriginDecode tree edge with
  | inl original =>
      change _ = definition73GlueFixedPhase d data.incidence originalFixed input.1 original.val.val
      rw [definition73GlueFixedPhase_apply_star d data.incidence originalFixed input.1 original.val]
      exact retained_phase tree d input edge original decoded
  | inr event =>
      exact created_phase tree d presentations epsilon originalFixed input regular edge event decoded

end

end Boltzmann.Molecule.ActualGlobalFreeRouteReadback

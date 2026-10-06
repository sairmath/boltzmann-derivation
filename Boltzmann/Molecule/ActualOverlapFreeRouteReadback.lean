module

public import Boltzmann.Molecule.ActualCutFreeRouteReadback
public import Boltzmann.Molecule.ActualCutTreeRegularContact
public import Boltzmann.Molecule.GeneralCutOverlapCopyTransport

/-!
# Actual global free-origin readback on the overlap-copy locus


The SAME actual freeOriginDecode, createdFixedLocation and causal fixed
parameters are retained. Original O atoms alone are required to copy their
two ordered phase pairs. The proved one-cut overlap-copy theorem derives
the current affected-bond diagonal and propagates the SAME O-copy equations
to each actual anchored child. Induction therefore supplies every later
created-free readback without radial contact, C equations or any normals.

Inherited original free phases and a fixed copy retained through its own
subtree use the existing unconditional coordinate identities. Signed clocks,
arbitrary original fixed phases, all original labels and empty components
remain. No all-node diagonal, anchor injection, independent child source or
supplied global readback law is assumed. This is the explicit O-copy locus,
not arbitrary associated variables or a complete bare Proposition 9.9 or
physical Q/Delta identification.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

namespace Boltzmann.Molecule.ActualOverlapFreeRouteReadback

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
open GeneralCutOverlapCopyTransport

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
    ∀ (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
      (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
      (input : Definition73RealAssociatedVariables d data.incidence),
      (∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .O →
        (presentations atom).outgoingPhasePair
            (definition73GlueFixedPhase d data.incidence originalFixed input.1) =
          (presentations atom).incomingPhasePair
            (definition73GlueFixedPhase d data.incidence originalFixed input.1)) →
      ∀ (edge : TerminalNonemptyFree tree) (event : CreatedEvent tree),
        freeOriginDecode tree edge = Sum.inr event →
        (terminalMeasurableEquiv tree d input edge.1).1 edge.2.val =
          terminalFixedParameters tree d originalFixed (terminalMeasurableEquiv tree d input)
            (createdFixedLocation tree event).1 (createdFixedLocation tree event).2 := by
  induction tree with
  | leaf data wellFormed =>
      intro presentations originalFixed input copies edge event decoded
      exact Empty.elim event
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      intro presentations originalFixed input copies edge event decoded
      let split := generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d input
      let whole := generalCutOriginalBranchPresentationFamily wellFormed.linePathWellFormed
        wellFormed.parentAcyclic selection presentations
      have diagonal := originalAffectedBondDiagonal_of_overlapCopies
        wellFormed.linePathWellFormed selection presentations
        (definition73GlueFixedPhase d data.incidence originalFixed input.1) copies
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
                (generalCutFreeFixedParameters data wellFormed selection d originalFixed)
                split.1 ?_ ⟨terminal, edge⟩ childEvent child
              intro atom kind
              simpa only [generalCutOutputParameterizedState, generalCutOutputIntegratedInput,
                generalCutWholeOutputMeasurableEquiv_original,
                generalCutOutputFixedParameters_anchored_free] using
                anchored_output_overlapCopies data wellFormed selection d presentations
                  originalFixed input copies true atom kind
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
                (generalCutOutputFixedParameters data wellFormed selection d false
                  (generalCutAnchoredParameters data wellFormed selection d originalFixed split.1))
                split.2 ?_ ⟨terminal, edge⟩ childEvent child
              intro atom kind
              simpa only [generalCutOutputParameterizedState, generalCutOutputIntegratedInput,
                generalCutWholeOutputMeasurableEquiv_original] using
                anchored_output_overlapCopies data wellFormed selection d presentations
                  originalFixed input copies false atom kind

/-- Full phase readback for every terminal nonempty free edge along the
SAME decoder, assuming only the original O atoms' ordered phase copies. -/
theorem terminal_phase_eq_decoded_origin_of_overlapCopies
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (input : Definition73RealAssociatedVariables d data.incidence)
    (copies : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .O →
      (presentations atom).outgoingPhasePair
          (definition73GlueFixedPhase d data.incidence originalFixed input.1) =
        (presentations atom).incomingPhasePair
          (definition73GlueFixedPhase d data.incidence originalFixed input.1))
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
      exact created_phase tree d presentations originalFixed input copies edge event decoded

end

end Boltzmann.Molecule.ActualOverlapFreeRouteReadback

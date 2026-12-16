module

public import Boltzmann.Estimates.Prop97ActualThirtyThreeBProfileTerminalDispatch
public import Boltzmann.Estimates.Prop97ActualFreeOldGoodReflection
public import Boltzmann.Estimates.Prop97ActualFreeGainReflection
public import Boltzmann.Estimates.Prop1218ActualPrefixPhysicalState
public import Boltzmann.Estimates.Prop1217ActualOutputInheritedFactor
public import Boltzmann.Estimates.Prop1217ActualPrimitivePortCellSplitting
public import Boltzmann.Molecule.Cutting.ToyGoodnessSeparation
public import Boltzmann.Molecule.Definition83GeneralCutParent
public import Boltzmann.Molecule.ComponentRestrictionTimeDomain
public import Boltzmann.Estimates.Prop1213InitialGainActualFourBudgetSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainActualSourceSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainOriginalHalfUpperSourceClauses
public import Boltzmann.Estimates.Prop1217ActualCertifiedChargeRefinementSourceClauses
public import Boltzmann.Estimates.Prop1217ActualPrimitivePortCellSplittingSourceClauses
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop1217ActualUniformDenseOwnedPairFamilySourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorNonweakProfileTalliesSourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeNonweakPhysicalSourceSourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeWeakPhysicalSourceSourceClauses
public import Boltzmann.Estimates.Prop97ActualThirtyThreeBLowerNoWeakSourceClauses

/-!
Read corrected native good positions on the same all-code word. The actual
history, source cell and retained refiner are used once; a native 33B that
becomes original 33A retains its uniform clock separation. No tally or
refiner is selected by this consumer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open RawIncidence.OvSegment.GeneralCutParent
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open Proposition97Qualified
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem free_time_domain (N : LabeledMolecule)
    (A : Finset N.data.incidence.Atom) {d : ℕ} (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d N.data.incidence)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain N.data.layers tau) :
    (q1217ActualOutputState N.data N.wellFormed A true d state).2 ∈
      definition73RealAssociatedTimeDomain (q97ActualNonweakProfileNative N A).layers tau := by
  have whole : state.2 ∈ definition73RealAssociatedTimeDomain
      (MoleculeData.GeneralCutData.generalCutData N.data N.wellFormed A).layers tau := by
    refine ⟨domain.1, ?_⟩
    intro parent child relation
    have chain := generalCutRaw_parent_original_transGen N.wellFormed.linePathWellFormed
      N.wellFormed.parentAcyclic A parent child relation
    clear relation
    induction chain with
    | single step => exact domain.2 _ _ step
    | tail _ step ih => exact (domain.2 _ _ step).trans ih
  exact (generalCutOutputRealization N.data N.wellFormed A true).pullbackRealAtomTimes_mem_realAssociatedTimeDomain
    tau state.2 whole

private theorem source_output_contact {M N : LabeledMolecule}
    (gain : InitialGainSet M.data) (trace : ODeletionPrefix M.data N.data)
    {d : ℕ} (D : M.data.incidence.SplittingData d)
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) .error d D.eps)
    (A : Finset N.data.incidence.Atom)
    (point : Definition73RealAssociatedVariables d M.data.incidence) (member : point ∈ input.support) :
    ∀ atom, q1217ActualOutputState N.data N.wellFormed A true d
      (trace.stateTransport
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full point)) ∈
      ((generalCutOutputData_wellFormed N.data N.wellFormed A true).definition73AtomBranchPresentationFamily
        atom).definition73RegularContactStateSet D.eps := by
  let state := trace.stateTransport
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full point)
  let prefixD := q1218_actual_prefix_splittingData trace D
  let physical := q1217PhysicalStateData prefixD state
  let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true physical
  have physicalRead : ((fun edge => (physical.x edge, physical.v edge)), physical.t) = state := by
    apply Prod.ext
    · funext edge
      exact Prod.eta _
    · rfl
  have parentContact := q1218_actual_prefix_regularContact trace input.presentations D.eps
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full point)
    member.2 N.wellFormed.definition73AtomBranchPresentationFamily
  have physicalContact : ∀ atom, ((fun edge => (physical.x edge, physical.v edge)), physical.t) ∈
      (N.wellFormed.definition73AtomBranchPresentationFamily atom).definition73RegularContactStateSet
        physical.eps := by
    intro atom
    exact (congrArg (fun state => state ∈
      (N.wellFormed.definition73AtomBranchPresentationFamily atom).definition73RegularContactStateSet
        D.eps) physicalRead).mpr (parentContact atom)
  have read := q1217_actual_output_regularContact N.data N.wellFormed A true physical
    N.wellFormed.definition73AtomBranchPresentationFamily physicalContact
    (generalCutOutputData_wellFormed N.data N.wellFormed A true).definition73AtomBranchPresentationFamily
  have nativeRead : ((fun edge => (nativeD.x edge, nativeD.v edge)), nativeD.t) =
      q1217ActualOutputState N.data N.wellFormed A true d state :=
    (q1217_actual_output_state_self N.data N.wellFormed A true physical).symm.trans
      (congrArg (q1217ActualOutputState N.data N.wellFormed A true d) physicalRead)
  intro atom
  exact (congrArg (fun state => state ∈
    ((generalCutOutputData_wellFormed N.data N.wellFormed A true).definition73AtomBranchPresentationFamily
      atom).definition73RegularContactStateSet D.eps) nativeRead).mp (read atom)

private theorem source_output_domain {M N : LabeledMolecule}
    (gain : InitialGainSet M.data) (trace : ODeletionPrefix M.data N.data)
    {d : ℕ} (D : M.data.incidence.SplittingData d)
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) .error d D.eps)
    (A : Finset N.data.incidence.Atom)
    (point : Definition73RealAssociatedVariables d M.data.incidence) (member : point ∈ input.support) :
    (q1217ActualOutputState N.data N.wellFormed A true d
      (trace.stateTransport
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full point))).2 ∈
      definition73RealAssociatedTimeDomain (q97ActualNonweakProfileNative N A).layers input.tau := by
  have originalDomain : point.2 ∈ definition73RealAssociatedTimeDomain M.data.layers input.tau := by
    by_contra outside
    have zero : input.originalPlusQ point = 0 := by
      simp only [QualifiedSourceInput.originalPlusQ, ite_eq_right outside, mul_zero]
    exact member.1 zero
  exact free_time_domain N A input.tau _
    (trace.stateTransport_mem_realTimeDomain input.tau
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full point) originalDomain)

private theorem source_output_phase_cell {M N : LabeledMolecule}
    (trace : ODeletionPrefix M.data N.data) (sourceFull : M.data.IsFull)
    {d : ℕ} (A : Finset N.data.incidence.Atom) (full : N.data.IsFull)
    (tree : OperationTree N.data.incidence (Definition73RealAssociatedVariables d N.data.incidence))
    (branch : tree.Branch)
    (nativeTree : OperationTree (q97ActualNonweakProfileNative N A).incidence
      (Definition94Variables d (q97ActualNonweakProfileNative N A).incidence))
    (native : nativeTree.Branch)
    (cells : Branch.cells branch =
      (q1217ActualOutputState N.data N.wellFormed A true d ∘
        definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full) ⁻¹' Branch.cells native)
    (point : Definition73RealAssociatedVariables d M.data.incidence)
    (member : stageMap trace sourceFull point ∈ Branch.cells branch) :
    q1217ActualOutputState N.data N.wellFormed A true d
      (trace.stateTransport
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv sourceFull point)) ∈
      Branch.cells native := by
  have preimageMember : stageMap trace sourceFull point ∈
      (q1217ActualOutputState N.data N.wellFormed A true d ∘
        definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full) ⁻¹'
          Branch.cells native :=
    (congrArg (fun cell : Set (Definition73RealAssociatedVariables d N.data.incidence) =>
      stageMap trace sourceFull point ∈ cell) cells).mp member
  have phaseCell : q1217ActualOutputState N.data N.wellFormed A true d
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full
        (stageMap trace sourceFull point)) ∈ Branch.cells native := preimageMember
  have chartRead : definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full
      (stageMap trace sourceFull point) = trace.stateTransport
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv sourceFull point) :=
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).apply_symm_apply _
  exact (congrArg (fun state =>
    q1217ActualOutputState N.data N.wellFormed A true d state ∈ Branch.cells native) chartRead).mp phaseCell

private theorem source_output_run_cell {M N : LabeledMolecule}
    (gain : InitialGainSet M.data) (trace : ODeletionPrefix M.data N.data)
    {d : ℕ} (D : M.data.incidence.SplittingData d)
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) .error d D.eps)
    (A : Finset N.data.incidence.Atom)
    (code : Fin (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A D).numCases)
    (nativeTree : OperationTree (q97ActualNonweakProfileNative N A).incidence
      (Definition94Variables d (q97ActualNonweakProfileNative N A).incidence))
    (native : nativeTree.Branch)
    (point : Definition73RealAssociatedVariables d M.data.incidence)
    (member : point ∈ input.support)
    (part : (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A D).Part code
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full point))
    (inside : q1217ActualOutputState N.data N.wellFormed A true d
      (trace.stateTransport
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full point)) ∈
          Branch.cells native) :
    q1217ActualOutputState N.data N.wellFormed A true d
        (trace.stateTransport
          (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full point)) ∈
      (native.run
        (⟨CutMolecule.optional (CutComponent.remainderOf
            (q97ActualNonweakProfileNative N A).incidence Finset.univ),
          q97ActualNonweakProfileSupport N A
            (q1218_actual_prefix_splittingData trace D) input.tau code⟩ :
          OperationTree.State (q97ActualNonweakProfileNative N A).incidence
            (Definition94Variables d (q97ActualNonweakProfileNative N A).incidence))).restriction := by
  have contact := source_output_contact gain trace D input A point member
  have domain := source_output_domain gain trace D input A point member
  rw [Branch.run_restriction]
  exact ⟨⟨⟨contact, domain⟩, part⟩, inside⟩

private theorem cell_image_subset {M N : LabeledMolecule}
    (gain : InitialGainSet M.data) (trace : ODeletionPrefix M.data N.data)
    {d : ℕ} (D : M.data.incidence.SplittingData d)
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) .error d D.eps)
    (A : Finset N.data.incidence.Atom)
    (partMeasurable : ∀ code : Fin
      (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A D).numCases,
      MeasurableSet {state | (q1217InitialGainBoundedErrorNonweakProfileSplitting
        M N trace A D).Part code state})
    (phases : Fin (q1217InitialGainBoundedErrorNonweakProfileSplitting
      M N trace A D).numCases → CutStaged d (.leaf N.data N.wellFormed))
    (code : Fin (q1217InitialGainBoundedErrorNonweakProfileSplitting
      M N trace A D).numCases)
    (branch : (CutStaged.normalize (phases code)).Branch)
    (full : N.data.IsFull)
    (nativeTree : OperationTree (q97ActualNonweakProfileNative N A).incidence
      (Definition94Variables d (q97ActualNonweakProfileNative N A).incidence))
    (native : nativeTree.Branch)
    (cells : Branch.cells branch =
      (q1217ActualOutputState N.data N.wellFormed A true d ∘
        definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full) ⁻¹'
          Branch.cells native) :
    let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A D
    let word := actualNonweakProfileAssembledWord gain input.full trace splitting partMeasurable phases
    let leaf := actualNonweakProfileAssembledLeaf gain input.full trace splitting
      partMeasurable phases code branch
    let support := q97ActualNonweakProfileSupport N A
      (q1218_actual_prefix_splittingData trace D) input.tau code
    let initial : OperationTree.State (q97ActualNonweakProfileNative N A).incidence
        (Definition94Variables d (q97ActualNonweakProfileNative N A).incidence) :=
      ⟨CutMolecule.optional (CutComponent.remainderOf
        (q97ActualNonweakProfileNative N A).incidence Finset.univ), support⟩
    q1217ActualOutputState N.data N.wellFormed A true d ''
      (goodnessContext input word leaf).restriction ⊆ (native.run initial).restriction := by
  intro splitting word leaf support initial point member
  obtain ⟨parent, inParent, rfl⟩ := member
  obtain ⟨middle, ⟨sourceState, ⟨inSupport, inCell⟩, middleRead⟩, parentRead⟩ := inParent
  change stageMap trace input.full sourceState = middle at middleRead
  change definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
    (trace.target_isFull input.full) middle = parent at parentRead
  change sourceState ∈ Branch.cells leaf.1 ∩
    stageMap trace input.full ⁻¹' Branch.cells branch at inCell
  have chartRead :
      definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
        (trace.target_isFull input.full) (stageMap trace input.full sourceState) =
      trace.stateTransport
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full sourceState) :=
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      (trace.target_isFull input.full)).apply_symm_apply _
  have parentLiteral : parent = trace.stateTransport
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full sourceState) :=
    parentRead.symm.trans
      ((congrArg (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
        (trace.target_isFull input.full)) middleRead).symm.trans chartRead)
  subst parent
  have part : splitting.Part code
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full sourceState) :=
    inCell.1.1
  have phaseCell := source_output_phase_cell trace input.full A full _ branch nativeTree native cells
    sourceState inCell.2
  have actual := source_output_run_cell gain trace D input A code nativeTree native
    sourceState inSupport part phaseCell
  have middleLiteral : definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      (trace.target_isFull input.full) middle = trace.stateTransport
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full sourceState) :=
    (congrArg (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      (trace.target_isFull input.full)) middleRead).symm.trans chartRead
  exact (congrArg (fun state =>
    q1217ActualOutputState N.data N.wellFormed A true d state ∈
      (native.run initial).restriction) middleLiteral).mpr actual

private def originalPiece (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom)
    (sa : Finset (generalCutOutputData data wf A true).incidence.Atom ×
      Finset (generalCutOutputData data wf A true).incidence.Atom) : data.incidence.CutComponent :=
  let decode := fun a => (generalCutOutputAtomEquiv data wf A true a).val
  (CutComponent.remainderOf data.incidence
    (Finset.univ \ (A \ sa.1.image decode))).piece (sa.2.image decode)

private theorem parent_pair (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (A : Finset data.incidence.Atom)
    (V B : Finset (generalCutOutputData data wf A true).incidence.Atom) (inside : B ⊆ V)
    (pair : ((CutComponent.remainderOf (generalCutOutputData data wf A true).incidence V).piece B).IsThirtyThree) : (originalPiece data wf A (V, B)).IsThirtyThree := by
  let F := generalCutOutputData data wf A true
  let atoms := generalCutOutputAtomEquiv data wf A true
  let decode := fun a : F.incidence.Atom => (atoms a).val
  let D := A \ V.image decode
  have injective : Function.Injective decode := fun _ _ equal => atoms.injective (Subtype.ext equal)
  have state : (Finset.univ.filter fun a : F.incidence.Atom => decode a ∉ D) = V := by
    ext a
    have selected : decode a ∈ A := of_decide_eq_true (atoms a).property
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      selected, true_and, not_not, Finset.mem_image, injective.eq_iff, exists_eq_right]
  have raw := (CutComponent.piece_remainderOf_isThirtyThree_iff F.incidence
    (generalCutOutputData_wellFormed data wf A true).linePathWellFormed
    (generalCutOutputData_wellFormed data wf A true).parentAcyclic
    (generalCutOutputData_isRegular data wf A regular true) V B).mp pair
  have transported := (p1218_lower_actual_free_piece_shapes data wf regular A D
    Finset.sdiff_subset B (by rwa [state])).2 (Or.inr (Or.inr (by rwa [state])))
  have size : (B.image decode).card = 2 := by
    rw [Finset.card_image_of_injective _ injective]
    exact F.incidence.card_eq_two_of_pieceIsThirtyThree raw
  have originalPair : data.incidence.PieceIsThirtyThree (Finset.univ \ D) (B.image decode) := by
    rcases transported with three | four | pair
    · have one := data.incidence.card_eq_one_of_pieceIsThree three
      change (B.image decode).card = 1 at one
      omega
    · have one := data.incidence.card_eq_one_of_pieceIsFour four
      change (B.image decode).card = 1 at one
      omega
    · exact pair
  exact (CutComponent.piece_remainderOf_isThirtyThree_iff data.incidence
    wf.linePathWellFormed wf.parentAcyclic regular _ _).mpr originalPair

private theorem pair_not_singleton {M : RawIncidence} {X : M.CutComponent}
    (pair : X.IsThirtyThree) : ¬ X.IsTwo ∧ ¬ X.IsThree ∧ ¬ X.IsFour := by
  obtain ⟨m, n, different, atoms, _bond, _dm, _dn⟩ := pair
  have two : X.atoms.card = 2 := by rw [atoms, Finset.card_pair different]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, singleton, _⟩
    rw [singleton, Finset.card_singleton] at two
    omega
  · rintro ⟨a, singleton, _⟩
    rw [singleton, Finset.card_singleton] at two
    omega
  · rintro ⟨a, singleton, _⟩
    rw [singleton, Finset.card_singleton] at two
    omega

private theorem native_b_original_good
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d) (leaf : Leaf word)
    (A : Finset (word.target leaf.1).incidence.Atom)
    (V B : Finset (generalCutOutputData (word.target leaf.1)
      (word.trace leaf.1).target_wellFormed A true).incidence.Atom) (inside : B ⊆ V)
    (index : ℕ)
    (atOriginal : (outputMolecule word leaf)[index]? = some
      (originalPiece (word.target leaf.1) (word.trace leaf.1).target_wellFormed A (V, B)))
    (classified : Classified input word leaf) :
    let N := word.target leaf.1
    let wf := (word.trace leaf.1).target_wellFormed
    let F := generalCutOutputData N wf A true
    let _decode := fun a : F.incidence.Atom => (generalCutOutputAtomEquiv N wf A true a).val
    let reader := q1217ActualOutputState N wf A true d
    let nativeCtx : GoodnessContext d F.incidence :=
      ⟨epsilon, reader '' (goodnessContext input word leaf).restriction, F.links, F.layers⟩
    nativeCtx.IsGoodThirtyThreeB ((CutComponent.remainderOf F.incidence V).piece B) →
      InitialGainGoodness.Component.IsGood (inheritedGain word leaf)
        (goodnessContext input word leaf) ((outputMolecule word leaf).take index)
        (originalPiece N wf A (V, B)) := by
  intro N wf F decode reader nativeCtx good
  let X := originalPiece N wf A (V, B)
  have regular := N.incidence.isRegular_of_isFull ((word.trace leaf.1).target_isFull input.full)
  have pair := parent_pair N wf regular A V B inside good.1.1
  by_cases shapeA : X.IsThirtyThreeA
  · have rawA := (CutComponent.piece_remainderOf_isThirtyThreeA_iff N.incidence
      wf.linePathWellFormed wf.parentAcyclic regular _ _).mp shapeA
    obtain ⟨_nativeShape, m, n, different, atoms, _mC, _nC, _ports, separated⟩ := good
    let S := Finset.univ \ (A \ V.image decode)
    let carrier := B.image decode
    have injective : Function.Injective decode := fun _ _ same =>
      (generalCutOutputAtomEquiv N wf A true).injective (Subtype.ext same)
    have carrierPair : carrier = {decode m, decode n} := by
      change B = {m, n} at atoms
      change B.image decode = {decode m, decode n}
      rw [atoms, Finset.image_insert, Finset.image_singleton]
    have hm : decode m ∈ carrier := by rw [carrierPair]; simp
    have hn : decode n ∈ carrier := by rw [carrierPair]; simp
    obtain ⟨p, hp⟩ := N.incidence.toy_fixed_piece_port_of_degree_three
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts
      (N.incidence.pieceDegree_eq_three_of_pieceIsThirtyThree rawA.1 _ hm)
    obtain ⟨q, hq⟩ := N.incidence.toy_fixed_piece_port_of_degree_three
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts
      (N.incidence.pieceDegree_eq_three_of_pieceIsThirtyThree rawA.1 _ hn)
    have times : (goodnessContext input word leaf).TimesFar (decode m) (decode n) := by
      intro point inRestriction
      exact separated (reader point) ⟨point, inRestriction, rfl⟩
    have toy : N.incidence.ToyGoodThirtyThreeA N.layers d epsilon
        (goodnessContext input word leaf).restriction S carrier :=
      ⟨rawA, decode m, decode n, fun same => different (injective same), carrierPair,
        p, q, hp, hq, Or.inr (Or.inr (Or.inl times))⟩
    have old := N.incidence.toyGoodThirtyThreeA_isGoodThirtyThreeA
      wf.linePathWellFormed wf.parentAcyclic regular N.layers d epsilon
      (goodnessContext input word leaf).restriction N.links toy
    exact Or.inl (Or.inr (Or.inl old))
  · rcases classified index X atOriginal with already | normal | bad
    · exact already
    · have excluded := pair_not_singleton pair
      rcases normal with two | ⟨three, _notGood⟩ | ⟨pairA, _notGood⟩
      · exact (excluded.1 two).elim
      · exact (excluded.2.1 three).elim
      · exact (shapeA pairA).elim
    · exact ((pair_not_singleton pair).2.2 bad).elim

private theorem history_positions
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d) (leaf : Leaf word)
    (A : Finset (word.target leaf.1).incidence.Atom)
    (history : List (Finset (generalCutOutputData (word.target leaf.1)
      (word.trace leaf.1).target_wellFormed A true).incidence.Atom ×
      Finset (generalCutOutputData (word.target leaf.1)
        (word.trace leaf.1).target_wellFormed A true).incidence.Atom))
    (valid : ∀ sa ∈ history, sa.2 ⊆ sa.1)
    (suffix : (word.target leaf.1).incidence.CutMolecule)
    (outputSame : outputMolecule word leaf =
      history.map (originalPiece (word.target leaf.1) (word.trace leaf.1).target_wellFormed A) ++ suffix)
    (no44 : ∀ sa ∈ history,
      ¬ ((CutComponent.remainderOf
        (generalCutOutputData (word.target leaf.1) (word.trace leaf.1).target_wellFormed A true).incidence
          sa.1).piece sa.2).IsFortyFour)
    (classified : Classified input word leaf) :
    let N := word.target leaf.1
    let wf := (word.trace leaf.1).target_wellFormed
    let F := generalCutOutputData N wf A true
    let reader := q1217ActualOutputState N wf A true d
    let nativeCtx : GoodnessContext d F.incidence :=
      ⟨epsilon, reader '' (goodnessContext input word leaf).restriction, F.links, F.layers⟩
    let mol := history.map (fun sa => (CutComponent.remainderOf F.incidence sa.1).piece sa.2)
    ∀ i X, mol[i]? = some X →
      InitialGainGoodness.Component.IsGood
        (q1217ActualOutputGain N wf A (inheritedGain word leaf) true) nativeCtx (mol.take i) X →
      ∃ originalX, (outputMolecule word leaf)[i]? = some originalX ∧
        InitialGainGoodness.Component.IsGood (inheritedGain word leaf)
          (goodnessContext input word leaf) ((outputMolecule word leaf).take i) originalX := by
  intro N wf F reader nativeCtx mol i X nativeAt good
  have bound : i < history.length := by
    simpa only [mol, List.length_map] using (List.getElem?_eq_some_iff.mp nativeAt).1
  let sa := history[i]'bound
  have atStep : history[i]? = some sa := List.getElem?_eq_getElem bound
  have nativeSame : X = (CutComponent.remainderOf F.incidence sa.1).piece sa.2 := by
    have mapped : mol[i]? = some ((CutComponent.remainderOf F.incidence sa.1).piece sa.2) := by
      simp only [mol, List.getElem?_map, atStep, Option.map_some]
    exact Option.some.inj (nativeAt.symm.trans mapped)
  subst X
  have inside := valid sa (List.mem_of_getElem? atStep)
  have sourceAt : (outputMolecule word leaf)[i]? = some (originalPiece N wf A sa) := by
    rw [outputSame, List.getElem?_append_left (by simpa only [List.length_map] using bound)]
    simp only [List.getElem?_map, atStep, Option.map_some]
    rfl
  have sourceTake : (outputMolecule word leaf).take i =
      (history.map (originalPiece N wf A)).take i := by
    rw [outputSame, List.take_append_of_le_length (by simpa only [List.length_map] using bound.le)]
  refine ⟨originalPiece N wf A sa, sourceAt, ?_⟩
  rcases good with old | ⟨shape, marked⟩
  · rcases old with three | pairA | pairB | fortyFour | four
    · have reflected := q97_actual_leaf_free_old_good_three input word leaf A
        history i sa.1 sa.2 atStep inside three
      change (goodnessContext input word leaf).IsGoodThree
        ((history.map (originalPiece N wf A)).take i) (originalPiece N wf A sa) at reflected
      exact Or.inl (Or.inl (sourceTake.symm ▸ reflected))
    · exact Or.inl (Or.inr (Or.inl (q97_actual_leaf_free_old_good_thirtyThreeA
        input word leaf A history i sa.1 sa.2 atStep inside pairA)))
    · exact native_b_original_good input word leaf A sa.1 sa.2 inside i sourceAt classified pairB
    · exact (no44 sa (List.mem_of_getElem? atStep) fortyFour.1).elim
    · have reflected := q97_actual_leaf_free_old_good_four input word leaf A
        history i sa.1 sa.2 atStep inside four
      change (goodnessContext input word leaf).IsGoodFour
        ((history.map (originalPiece N wf A)).take i) (originalPiece N wf A sa) at reflected
      exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (sourceTake.symm ▸ reflected)))))
  · exact (q97_actual_leaf_free_marked_component_good input word leaf A
      sa.1 sa.2 shape marked i sourceAt).2.2

/-- Every actual execution packet at this same produced phase reads its
native corrected-good positions at the identical original list indices.
The tally and its source no44 clause remain tied to the retained packet. -/
def q97ActualNonweakProfileGoodLedgerAtPhase (M N : LabeledMolecule)
    (gain : InitialGainSet M.data) (trace : ODeletionPrefix M.data N.data)
    (thinR : N.data.layers.Refinement) (upper : ThinLayer N.data.layers.bounds)
    (A : Finset N.data.incidence.Atom) (full : N.data.IsFull)
    {d : ℕ} (D : M.data.incidence.SplittingData d)
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) .error d D.eps)
    (partMeasurable : ∀ code : Fin
      (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A D).numCases,
      MeasurableSet {state | (q1217InitialGainBoundedErrorNonweakProfileSplitting
        M N trace A D).Part code state})
    (phases : Fin (q1217InitialGainBoundedErrorNonweakProfileSplitting
      M N trace A D).numCases → CutStaged d (.leaf N.data N.wellFormed))
    (code : Fin (q1217InitialGainBoundedErrorNonweakProfileSplitting
      M N trace A D).numCases) (L : ℕ) : Prop :=
  let F := q97ActualNonweakProfileNative N A
  let prefixD := q1218_actual_prefix_splittingData trace D
  let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A D
  let word := actualNonweakProfileAssembledWord gain input.full trace splitting partMeasurable phases
  let nativeGain := q1217ActualOutputGain N.data N.wellFormed A (q1218ActualInitialGain trace gain) true
  let support := q97ActualNonweakProfileSupport N A prefixD input.tau code
  let ctx : GoodnessContext d F.incidence := ⟨D.eps, support, F.links, F.layers⟩
  let initial : OperationTree.State F.incidence (Definition94Variables d F.incidence) :=
    ⟨CutMolecule.optional (CutComponent.remainderOf F.incidence Finset.univ), support⟩
  ∀ T : F.incidence.proposition1217Tally, T.fortyFourCount = 0 →
    ∀ packet : q97ActualNonweakProfileExecutionPacket N full thinR upper A prefixD input.tau
        code nativeGain T (phases code) L,
      ∀ branch : (CutStaged.normalize (phases code)).Branch,
        let leaf := actualNonweakProfileAssembledLeaf gain input.full trace splitting
          partMeasurable phases code branch
        ∃ native : (q97ActualNonweakProfileProgram N A T packet.refiner).Branch,
          let output := native.run initial
          native.Legal initial ∧
          Branch.cells branch =
            (q1217ActualOutputState N.data N.wellFormed A true d ∘
              definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full) ⁻¹'
                Branch.cells native ∧
          (∀ i X, output.molecule[i]? = some X →
            InitialGainGoodness.Component.IsGood nativeGain
              ({ ctx with restriction := output.restriction } : GoodnessContext d F.incidence)
              (output.molecule.take i) X →
            ∃ originalX, (outputMolecule word leaf)[i]? = some originalX ∧
              InitialGainGoodness.Component.IsGood (inheritedGain word leaf)
                (goodnessContext input word leaf) ((outputMolecule word leaf).take i) originalX) ∧
          (q1217ActualRefinementGoodPositions nativeGain ctx output).card ≤
            goodComponentCount input word leaf ∧
          (q1217ActualRefinementChargedPositions nativeGain ctx
            ⟨q1217TallyComponents T, support⟩).card ≤ goodComponentCount input word leaf +
            (q1217FinalBadIndices F nativeGain
              ({ ctx with restriction := output.restriction } : GoodnessContext d F.incidence)
              output.molecule).card

private theorem good_ledger_of_classified (M N : LabeledMolecule)
    (gain : InitialGainSet M.data) (trace : ODeletionPrefix M.data N.data)
    (thinR : N.data.layers.Refinement) (upper : ThinLayer N.data.layers.bounds)
    (A : Finset N.data.incidence.Atom) (full : N.data.IsFull)
    {d : ℕ} (D : M.data.incidence.SplittingData d)
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) .error d D.eps)
    (partMeasurable : ∀ code : Fin
      (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A D).numCases,
      MeasurableSet {state | (q1217InitialGainBoundedErrorNonweakProfileSplitting
        M N trace A D).Part code state})
    (phases : Fin (q1217InitialGainBoundedErrorNonweakProfileSplitting
      M N trace A D).numCases → CutStaged d (.leaf N.data N.wellFormed))
    (code : Fin (q1217InitialGainBoundedErrorNonweakProfileSplitting
      M N trace A D).numCases) (L : ℕ)
    (classified : ∀ branch : (CutStaged.normalize (phases code)).Branch,
      Classified input
        (actualNonweakProfileAssembledWord gain input.full trace
          (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A D) partMeasurable phases)
        (actualNonweakProfileAssembledLeaf gain input.full trace
          (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A D)
          partMeasurable phases code branch)) :
    q97ActualNonweakProfileGoodLedgerAtPhase M N gain trace thinR upper A full D input
      partMeasurable phases code L := by
  let F := q97ActualNonweakProfileNative N A
  let prefixD := q1218_actual_prefix_splittingData trace D
  let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A D
  let word := actualNonweakProfileAssembledWord gain input.full trace splitting partMeasurable phases
  let nativeGain := q1217ActualOutputGain N.data N.wellFormed A (q1218ActualInitialGain trace gain) true
  let support := q97ActualNonweakProfileSupport N A prefixD input.tau code
  let ctx : GoodnessContext d F.incidence := ⟨D.eps, support, F.links, F.layers⟩
  let initial : OperationTree.State F.incidence (Definition94Variables d F.incidence) :=
    ⟨CutMolecule.optional (CutComponent.remainderOf F.incidence Finset.univ), support⟩
  intro T no44 packet branch leaf
  obtain ⟨_originalLegal, native, nativeLegal, cells, history, valid, nativeSame, parentSame⟩ :=
    packet.phaseRead branch
  let output := native.run initial
  let reader := q1217ActualOutputState N.data N.wellFormed A true d
  have imageSubset : reader '' (goodnessContext input word leaf).restriction ⊆ output.restriction :=
    cell_image_subset gain trace D input A partMeasurable phases code branch full _ native cells
  obtain ⟨refined, programSame⟩ := packet.programRead native
  obtain ⟨_legal, _sound, _subset, _measurable, _elementary, _four, charges,
    _owned, origins⟩ := packet.refinerOutputs refined
  rw [← programSame] at charges origins
  let nativePiece := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
    (CutComponent.remainderOf F.incidence sa.1).piece sa.2
  have sourceSame : outputMolecule word leaf =
      history.map (originalPiece N.data N.wellFormed A) ++ q1217TallyComponents packet.fixedT := by
    change (branch.run (initialState (d := d) N.data)).molecule = _
    rw [parentSame]
    congr 1
    apply List.map_congr_left
    intro sa _member
    simp only [originalPiece, Finset.map_eq_image]
    rfl
  have nativeNo44 : ∀ sa ∈ history, ¬ (nativePiece sa).IsFortyFour := by
    intro sa inHistory shape
    have inOutput : nativePiece sa ∈ output.molecule := by
      rw [nativeSame]
      exact List.mem_map.mpr ⟨sa, inHistory, rfl⟩
    obtain ⟨m, n, different, atoms, _bond, _dm, _dn⟩ := shape
    have size : 2 ≤ (nativePiece sa).atoms.card := by rw [atoms, Finset.card_pair different]
    obtain ⟨old, inT, equal⟩ := List.mem_map.mp (origins _ inOutput size)
    have raw : F.incidence.PieceIsFortyFour old.1 old.2 := by
      apply (CutComponent.piece_remainderOf_isFortyFour_iff F.incidence
        (generalCutOutputData_wellFormed N.data N.wellFormed A true).linePathWellFormed
        (generalCutOutputData_wellFormed N.data N.wellFormed A true).parentAcyclic
        (generalCutOutputData_isRegular N.data N.wellFormed A
          (N.data.incidence.isRegular_of_isFull full) true) old.1 old.2).mp
      rw [equal]
      exact ⟨m, n, different, atoms, _bond, _dm, _dn⟩
    exact (List.countP_eq_zero.mp no44 old inT) (decide_eq_true raw)
  have positions : ∀ i X, output.molecule[i]? = some X →
      InitialGainGoodness.Component.IsGood nativeGain
        ({ ctx with restriction := output.restriction } : GoodnessContext d F.incidence)
        (output.molecule.take i) X →
      ∃ originalX, (outputMolecule word leaf)[i]? = some originalX ∧
        InitialGainGoodness.Component.IsGood (inheritedGain word leaf)
          (goodnessContext input word leaf) ((outputMolecule word leaf).take i) originalX := by
    intro i X atNative good
    have restricted := q1217_actual_corrected_good_restrict
      (ctx := { ctx with restriction := output.restriction }) imageSubset nativeGain good
    let outputCtx : GoodnessContext d F.incidence := { ctx with restriction := output.restriction }
    have contextEq :
        ({ outputCtx with restriction := reader '' (goodnessContext input word leaf).restriction } :
          GoodnessContext d F.incidence) =
        (⟨D.eps, reader '' (goodnessContext input word leaf).restriction, F.links, F.layers⟩ :
          GoodnessContext d F.incidence) := rfl
    rw [contextEq, nativeSame] at restricted
    rw [nativeSame] at atNative
    exact history_positions input word leaf A history (fun sa member => (valid sa member).1)
      (q1217TallyComponents packet.fixedT) sourceSame nativeNo44 (classified branch) i X
      atNative restricted
  let indices := (List.range (outputMolecule word leaf).length).filter fun i =>
    decide (∃ X, (outputMolecule word leaf)[i]? = some X ∧
      InitialGainGoodness.Component.IsGood (inheritedGain word leaf)
        (goodnessContext input word leaf) ((outputMolecule word leaf).take i) X)
  have subset : q1217ActualRefinementGoodPositions nativeGain ctx output ⊆ indices.toFinset := by
    intro i member
    obtain ⟨_range, X, atNative, good⟩ := Finset.mem_filter.mp member
    obtain ⟨originalX, sourceAt, sourceGood⟩ := positions i X atNative good
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (List.getElem?_eq_some_iff.mp sourceAt).1, ?_⟩
    simp only [decide_eq_true_eq]
    exact ⟨originalX, sourceAt, sourceGood⟩
  have goodCount : (q1217ActualRefinementGoodPositions nativeGain ctx output).card ≤
      goodComponentCount input word leaf := by
    have bound := Finset.card_le_card subset
    have nodup : indices.Nodup := List.nodup_range.filter _
    rw [List.toFinset_card_of_nodup nodup] at bound
    exact bound
  refine ⟨native, nativeLegal, cells, positions, goodCount, ?_⟩
  exact charges.trans ((q1217_actual_refinement_charge_count_bound nativeGain ctx output).trans
    (Nat.add_le_add_right goodCount _))

/-- One same all-code execution retains actual classification, fallback weak dispatch,
corrected-good indices and its genuine initial-charge/final-bad ledger. -/
theorem q97_actual_thirtyThreeB_profile_good_ledger
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFErrorRepresentativeBounded parameters)
    (one : AtomLayer M.data.layers.bounds) (trace : ODeletionPrefix M.data N.data)
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ (Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)),
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom : N.data.incidence.Atom, R.index atom ≤ parameters.recollisionCap + 1)
    (ordered : ∀ first second : N.data.incidence.Atom, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first))
    (forests : ∀ layer : AtomLayer M.data.layers.bounds, layer ∈ (Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)) → ∀ k : ℕ,
      N.data.incidence.IsForestIn N.wellFormed.bondOrientation
        (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩))
    (zero : ∀ layer : AtomLayer M.data.layers.bounds,
      N.data.incidence.tr129BondClosedIn (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))
          (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ∧
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel)
    (sameCutoff : sel.layerOne = AtomLayer.cast trace.bounds_eq one)
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments)
    (full : N.data.IsFull) (reduction : q1213OriginalReduction M K)
    (seven : 2 ≤ K.cSeven)
    (numericConstants : b1213ConstantRelations K (q1213BoundaryIndex sel.boundary + 1)
      sel.thinIndex lower.exponent parameters.recollisionCap)
    (thinConstants : C1215Constants N.data.layers.bounds parameters.recollisionCap K)
    (lowerLayer : ThinLayer N.data.layers.bounds) (selected : lower.zetaD = some lowerLayer)
    (d : ℕ) (originalD : M.data.incidence.SplittingData d)
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) .error d originalD.eps)
    (cTwo cThree cFour : ℝ)
    (threePower : cThree = cTwo ^ (100 : ℕ))
    (fourPower : cFour = cThree ^ (100 : ℕ))
    (fivePower : K.cFive = cFour ^ (100 : ℕ))
    (large : max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ (3 : ℕ) / 512)))
      (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
        (upsilon d / 2 * (upsilon d ^ (2 : ℕ) / 10000000))))
        (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo) :
    let presentations := input.presentations
    let Y := proposition1213Y R N.wellFormed.bondOrientation (q1213BoundaryLines N sel.boundary)
      sel.lineSet (some lowerLayer) sel.zetaU
    let originalV := N.data.incidence.definition1214LayerV N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let G := N.data.incidence.definition1214LayerG N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let A := R.atomsThinIcc lowerLayer sel.zetaU
    let band := generalCutOutputData N.data N.wellFormed A true
    let bandWf := generalCutOutputData_wellFormed N.data N.wellFormed A true
    let bandReader : Definition73AllEdgeRealAssociatedVariables d M.data.incidence →
        Definition73AllEdgeRealAssociatedVariables d band.incidence :=
      fun state => q1217ActualOutputState N.data N.wellFormed A true d (trace.stateTransport state)
    let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A originalD
    let qualified : Set (Definition73AllEdgeRealAssociatedVariables d M.data.incidence) :=
      {state | (∀ atom : M.data.incidence.Atom,
          state ∈ (presentations atom).definition73RegularContactStateSet originalD.eps) ∧
        ¬ ((G : ℝ) ≤ cThree⁻¹ * (lower.rhoThird : ℝ) ∧
          cTwo⁻¹ * (lower.rhoThird : ℝ) ≤
            (N.data.incidence.definition1216WeakDegeneracyCount
              (q1218_actual_prefix_splittingData trace (q1217PhysicalStateData originalD state))
              originalV : ℝ))}
    Measurable splitting.subCase ∧
      splitting.numCases = (32 : ℕ) ^ band.incidence.atomCount ∧
      splitting.numCases ≤ (32 : ℕ) ^ M.data.incidence.atomCount ∧
      (∀ code : Fin splitting.numCases,
        MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence |
          splitting.Part code state}) ∧
      (∀ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
        state ∈ qualified → ∃! code : Fin splitting.numCases,
          state ∈ qualified ∧ splitting.Part code state) ∧
      (∀ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
        state ∈ qualified → ∀ atom : band.incidence.Atom,
          bandReader state ∈
            (bandWf.definition73AtomBranchPresentationFamily atom).definition73RegularContactStateSet
              originalD.eps) ∧
      ∃ partMeasurable : ∀ code : Fin splitting.numCases,
          MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence |
            splitting.Part code state},
      ∃ phases : Fin splitting.numCases → CutStaged d (.leaf N.data N.wellFormed),
        (∀ code : Fin splitting.numCases,
          (qualified ∩ {state | splitting.Part code state} = ∅ ∧ phases code = .leaf) ∨
          q97ActualNonweakProfileProducedAtPhase M N gain trace R sel lower full lowerLayer
            originalD input cTwo cThree cFour code (phases code)) ∧
        let word := actualNonweakProfileAssembledWord gain input.full trace splitting
          partMeasurable phases
        Fintype.card (Leaf word) ≤ 256 ^ M.data.incidence.atomCount ∧
        (∀ leaf : Leaf word, leaf.2.Legal (initialState (word.target leaf.1))) ∧
        (∀ leaf : Leaf word, GainPaidOnce (epsilon := originalD.eps) word leaf) ∧
        (∀ code : Fin splitting.numCases,
          qualified ∩ {state | splitting.Part code state} = ∅ →
          ∀ branch : (CutStaged.normalize (phases code)).Branch,
            (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full) ⁻¹' qualified ∩
              originalCell input word
                (actualNonweakProfileAssembledLeaf gain input.full trace splitting
                  partMeasurable phases code branch) = ∅) ∧
        ∀ code : Fin splitting.numCases,
          (qualified ∩ {state | splitting.Part code state} = ∅ ∧ phases code = .leaf ∧
            ∀ branch : (CutStaged.normalize (phases code)).Branch,
              outputMolecule word (actualNonweakProfileAssembledLeaf gain input.full trace splitting
                partMeasurable phases code branch) =
                CutMolecule.optional (CutComponent.remainderOf N.data.incidence Finset.univ) ∧
              ∀ state ∈ input.support ∩ originalCell input word
                  (actualNonweakProfileAssembledLeaf gain input.full trace splitting
                    partMeasurable phases code branch),
                q97ActualProfileWeakDominance (parameters := parameters) trace R sel lower lowerLayer
                  originalD cTwo cThree
                  (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full state)) ∨
          (q97ActualNonweakProfileProducedAtPhase M N gain trace R sel lower full lowerLayer
            originalD input cTwo cThree cFour code (phases code) ∧
            (∀ branch : (CutStaged.normalize (phases code)).Branch,
              Classified input word (actualNonweakProfileAssembledLeaf gain input.full trace splitting
                partMeasurable phases code branch)) ∧
            q97ActualNonweakProfileGoodLedgerAtPhase M N gain trace R sel.zetaU A full originalD
              input partMeasurable phases code parameters.L) := by
  intro _presentations _Y _originalV _G A _band _bandWf _bandReader splitting _qualified
  obtain ⟨splittingMeasurable, splittingCost, totalCost, originalParts, coverage, bandContact,
    partMeasurable, phases, chosen, caseBound, legal, paid, emptyRead, dispatch⟩ :=
    q97_actual_thirtyThreeB_profile_terminal_dispatch M N gain member one trace budget R empty cap
      ordered forests zero positive sel lower sameCutoff regular noTwo full reduction seven
      numericConstants thinConstants lowerLayer selected d originalD input cTwo cThree cFour
      threePower fourPower fivePower large
  refine ⟨splittingMeasurable, splittingCost, totalCost, originalParts, coverage, bandContact,
    partMeasurable, phases, chosen, ?_⟩
  intro word
  refine ⟨caseBound, legal, paid, emptyRead, ?_⟩
  intro code
  rcases dispatch code with fallback | ⟨produced, classified⟩
  · exact Or.inl fallback
  · exact Or.inr ⟨produced, classified, good_ledger_of_classified M N gain trace R
      sel.zetaU A full originalD input partMeasurable phases code parameters.L classified⟩

/-- The exact parent piece associated with a retained native history entry.
This reader has no physical state, choice or execution. -/
def q97ActualNativeHistoryParentPiece (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom)
    (sa : Finset (generalCutOutputData data wf A true).incidence.Atom ×
      Finset (generalCutOutputData data wf A true).incidence.Atom) : data.incidence.CutComponent :=
  originalPiece data wf A sa

/-- Corrected native good positions read at the identical index of the supplied
actual original Word. The real history and classifier are supplied by the
same sparse-before-owner packet; this reader selects no tally or refiner. -/
theorem q97_actual_native_history_corrected_good_readback
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d) (leaf : Leaf word)
    (A : Finset (word.target leaf.1).incidence.Atom)
    (history : List (Finset (generalCutOutputData (word.target leaf.1)
      (word.trace leaf.1).target_wellFormed A true).incidence.Atom ×
      Finset (generalCutOutputData (word.target leaf.1)
        (word.trace leaf.1).target_wellFormed A true).incidence.Atom))
    (valid : ∀ sa ∈ history, sa.2 ⊆ sa.1)
    (suffix : (word.target leaf.1).incidence.CutMolecule)
    (outputSame : outputMolecule word leaf =
      history.map (q97ActualNativeHistoryParentPiece (word.target leaf.1)
        (word.trace leaf.1).target_wellFormed A) ++ suffix)
    (no44 : ∀ sa ∈ history,
      ¬ ((CutComponent.remainderOf
        (generalCutOutputData (word.target leaf.1) (word.trace leaf.1).target_wellFormed A true).incidence
          sa.1).piece sa.2).IsFortyFour)
    (classified : Classified input word leaf) :
    let N := word.target leaf.1
    let wf := (word.trace leaf.1).target_wellFormed
    let F := generalCutOutputData N wf A true
    let reader := q1217ActualOutputState N wf A true d
    let nativeCtx : GoodnessContext d F.incidence :=
      ⟨epsilon, reader '' (goodnessContext input word leaf).restriction, F.links, F.layers⟩
    let mol := history.map (fun sa => (CutComponent.remainderOf F.incidence sa.1).piece sa.2)
    ∀ i X, mol[i]? = some X →
      InitialGainGoodness.Component.IsGood
        (q1217ActualOutputGain N wf A (inheritedGain word leaf) true) nativeCtx (mol.take i) X →
      ∃ originalX, (outputMolecule word leaf)[i]? = some originalX ∧
        InitialGainGoodness.Component.IsGood (inheritedGain word leaf)
          (goodnessContext input word leaf) ((outputMolecule word leaf).take i) originalX := by
  exact history_positions input word leaf A history valid suffix outputSame no44 classified


end
end Boltzmann.HardSphere

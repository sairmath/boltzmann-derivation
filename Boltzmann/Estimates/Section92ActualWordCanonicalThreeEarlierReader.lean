module

public import Boltzmann.Estimates.Section92ActualWordCanonicalThreeFrameReadback

/-!
# Original earlier witnesses at the same actual C-three free child

Definition 9.4's external clock and position witnesses belong to original
components preceding this Three. They survive the computed frame and its
same erase-site free output. Their literal atom/port lifts and pointwise
phase/clock readers supply the fixed external parameters of THIS canonical
kept C integral, without replacing its original correlated copied tuple.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualWordCanonicalThreeEarlierReader

open Classical Boltzmann.Molecule
open HardSphere.Proposition97Qualified
open RawIncidence RawIncidence.CutComponent RawIncidence.OperationTree
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder.Word
open Section92ActualWordCanonicalThreeFrameReadback
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open ActualProfileCutTree.P818
open RawIncidence.OvSegment.GeneralCutPhaseReader
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularContactSupport

noncomputable section

private theorem member_atoms_union {M : RawIncidence} {mol : M.CutMolecule}
    {Y : M.CutComponent} (member : Y ∈ mol) : Y.atoms ⊆ CutMolecule.atomsUnion mol := by
  induction mol with
  | nil => simp only [List.not_mem_nil] at member
  | cons X rest ih =>
      rw [atomsUnion_cons]
      rcases List.mem_cons.mp member with same | member
      · subst Y
        exact Finset.subset_union_left
      · exact Finset.Subset.trans (ih member) Finset.subset_union_right

private theorem free_port_phase (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (dimension : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables dimension data.incidence)
    (epsilon : ℝ)
    (regular : ∀ atom, state ∈
      (ActualNativeFreeSpine.canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (p : (generalCutOutputData data wf selection true).incidence.Port) :
    (ActualNativeKeptFreeReadback.freeReader data wf selection dimension state).1
        ((generalCutOutputData data wf selection true).incidence.portEdge p) =
      state.1 (data.incidence.portEdge
        (generalCutOutputPortEquiv data wf selection true p).val) := by
  let restriction := generalCutOutputRealization data wf selection true
  have mapped := restriction.portEdge_map (restriction.portEquiv.symm p)
  have edgeRead := congrArg (fun edge => (restriction.edgeEquiv.symm edge).val) mapped
  simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] at edgeRead
  change (generalCutOutputEdgeEquiv data wf selection true
    ((generalCutOutputData data wf selection true).incidence.portEdge p)).val =
      (generalCutData data wf selection).incidence.portEdge
        (generalCutOutputPortEquiv data wf selection true p).val at edgeRead
  unfold ActualNativeKeptFreeReadback.freeReader
  rw [generalCutOutputState_phase, edgeRead]
  exact generalCutPhaseReader_port wf.linePathWellFormed wf.parentAcyclic selection dimension
    state.1 (originalAffectedBondDiagonal_of_regularContact wf.linePathWellFormed selection dimension
      (ActualNativeFreeSpine.canonicalFamily wf) epsilon state regular) _

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- Every original earlier live witness has a literal atom and port in
THIS actual C-three head's free child. Its phase and signed clock are the
same original coordinates, read from one complete source state throughout. -/
theorem actual_c_three_earlier_live_reader (output : Output constants input)
    (leaf : Leaf output.word) (no33B : NoThirtyThreeB output) (i : ℕ)
    (X : (output.word.target leaf.1).incidence.CutComponent)
    (site : (output.word.target leaf.1).incidence.Atom)
    (lookup : (outputMolecule output.word leaf)[i]? = some X)
    (atoms : X.atoms = {site}) (three : X.IsThree)
    (kind : (output.word.target leaf.1).incidence.atomKind site = .C)
    (unselected : normalThreeSelect output leaf i = false) :
    let R := actualComponentFreeRemainder output leaf no33B i
    ∃ s : R.data.incidence.Atom, R.atom s = site ∧
      ∃ kindR : R.data.incidence.atomKind s = .C,
        ∃ (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase s) false).incidence.PieceIsThree
            Finset.univ Finset.univ)
          (free : ActualProfileCutTree.CutTree
            (generalCutOutputData R.data R.wf (Finset.univ.erase s) true)
            (generalCutOutputData_wellFormed R.data R.wf (Finset.univ.erase s) true))
          (next : CoSpine free),
          actualComponentSpine output leaf no33B i =
            ⟨ActualProfileCutTree.CutTree.cut (Finset.univ.erase s) free (.leaf _ _),
              CoSpine.kept (Finset.univ.erase s)
                (.normalC s kindR shape
                  (Classical.choice (exists_collisionGeometry R.data R.wf s R.full kindR shape)))
                free next⟩ ∧
          ∀ (old : (output.word.target leaf.1).incidence.Atom)
            (q : (output.word.target leaf.1).incidence.Port),
            GoodnessContext.EarlierLivePort ((outputMolecule output.word leaf).take i) old q →
            let F := R.peel (Finset.univ.erase s)
            ∃ a : F.data.incidence.Atom, F.atom a = old ∧
              ∃ p : F.data.incidence.Port, F.port p = q ∧ F.data.incidence.portAtom p = a ∧
                ∀ (dimension : ℕ)
                  (state : Definition73AllEdgeRealAssociatedVariables dimension
                    (output.word.target leaf.1).incidence),
                  (∀ atom, state ∈
                    (ActualNativeFreeSpine.canonicalFamily
                      (output.word.trace leaf.1).target_wellFormed atom).definition73RegularContactStateSet epsilon) →
                  let value := ActualNativeKeptFreeReadback.freeReader R.data R.wf
                    (Finset.univ.erase s) dimension
                    (actualComponentState output leaf no33B i dimension state)
                  value.1 (F.data.incidence.portEdge p) =
                    state.1 ((output.word.target leaf.1).incidence.portEdge q) ∧
                    value.2 a = state.2 old := by
  let R := actualComponentFreeRemainder output leaf no33B i
  obtain ⟨s, read, kindR, shape, free, next, head⟩ :=
    actual_unselected_c_three_frame_head output leaf no33B i X site lookup atoms three kind unselected
  refine ⟨s, read, kindR, shape, free, next, head, ?_⟩
  intro old q live
  obtain ⟨Y, member, oldMember, owner, _isLive⟩ := live
  have inBefore := member_atoms_union member oldMember
  have different : old ≠ site := by
    intro same
    have cross := (List.pairwise_append.mp
      (split_at lookup ▸ (output.paidOnce leaf).1)).2.2
    have disjoint := cross Y member X List.mem_cons_self
    exact Finset.disjoint_left.mp disjoint oldMember (by rw [atoms, ← same]; simp)
  obtain ⟨r, decodedAtom⟩ := (actual_component_three_frame_atom_range
    output leaf no33B i X site lookup atoms three old).mpr (Finset.mem_union_right _ inBefore)
  have distinctR : r ≠ s := by
    intro same
    exact different (decodedAtom.symm.trans ((congrArg R.atom same).trans read))
  let F := R.peel (Finset.univ.erase s)
  obtain ⟨a, readOld⟩ := (R.mem_range_peel_atom (Finset.univ.erase s) old).mpr
    ⟨r, Finset.mem_erase.mpr ⟨distinctR, Finset.mem_univ _⟩, decodedAtom⟩
  have complete : PortsComplete F :=
    (actual_component_frame_ports_complete output leaf no33B i).peel (Finset.univ.erase s)
  obtain ⟨p, readPort⟩ := complete q a (owner.trans readOld.symm)
  have owned : F.data.incidence.portAtom p = a := by
    apply F.atom.injective
    rw [F.portAtom, readPort]
    exact owner.trans readOld.symm
  refine ⟨a, readOld, p, readPort, owned, ?_⟩
  intro dimension state regular
  obtain ⟨frameRegular, framePorts, frameTimes⟩ :=
    actual_component_frame_source_readback output leaf no33B i dimension state regular
  refine ⟨?_, ?_⟩
  · exact (free_port_phase R.data R.wf (Finset.univ.erase s) dimension
      (actualComponentState output leaf no33B i dimension state) epsilon frameRegular p).trans
        ((framePorts _).trans
          (congrArg (fun port => state.1 ((output.word.target leaf.1).incidence.portEdge port)) readPort))
  · exact (frameTimes (outputAtomEmbedding R.data R.wf (Finset.univ.erase s) true a)).trans
      (congrArg state.2 readOld)

end

end Boltzmann.Estimates.Section92ActualWordCanonicalThreeEarlierReader

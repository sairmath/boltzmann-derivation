module

public import Boltzmann.Estimates.Prop1217ActualChoiceOnePairFrontier
public import Boltzmann.Estimates.Prop1217ActualChoiceOneLineEmbedding
public import Boltzmann.Estimates.Prop1217ExactForestChoiceOne
public import Boltzmann.Molecule.Definition73WeakChronologicalLinearization
public import Boltzmann.Molecule.Definition73ScheduledFrontierInput
public import Boltzmann.Molecule.Definition73RegularOvSegmentPhases
public import Boltzmann.Molecule.Definition814TerminalFixedLine
public import Boltzmann.Molecule.Definition812GeneralCutStarEmptyPreservation
public import Boltzmann.Molecule.Cutting.Remark105

/-!
# A genuine original prefix for the literal Choice1 head top

The original descendants of the parent are scheduled first. The original
exact layer forests, transported through the actual O-deletion prefix,
exclude another C ov-parent of the child in this prefix. Actual line
traversals turn any later C on a head-top line into precisely that excluded
ov-parent. The remaining scheduled changes on this line are O-serial and
preserve the true regular phase.

Consequently every actual native top reads the original frontier at its
literal old-line projection. Empty output lines retain their original empty
edge and are covered by the same equality. This is a pointwise source-chart
producer. Neither line injectivity, an independent native marginal nor a
source-kernel identity is supplied as a premise or claimed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputFactors
open RawIncidence.OvSegment GeneralCutRaw GeneralCutLinePath GeneralCutPhaseReader
open GeneralCutOriginalFactors GeneralCutRegularContactSupport GeneralCutArity
open TerminalFixedLine

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem prefix_forests {source target : MoleculeData}
    (trace : ODeletionPrefix source target)
    (forest : ∀ layer, source.ExactLayerClusterGraphIsForest trace.source_wellFormed layer) :
    ∀ layer, target.ExactLayerClusterGraphIsForest trace.target_wellFormed layer := by
  revert forest
  induction trace with
  | done data wf => intro forest; exact forest
  | @step source middle target first rest ih =>
    intro forest
    apply ih
    intro layer
    let original := AtomLayer.cast first.bounds_eq.symm layer
    have castBack : AtomLayer.cast first.bounds_eq original = layer := by
      apply Subtype.ext
      simp only [original, AtomLayer.val_cast]
    by_cases same : source.layers.atomLayer first.site.atom = original
    · simpa only [castBack] using
        first.exactLayerClusterGraphIsForest_target original same (forest original)
    · simpa only [castBack] using
        (first.exactLayerClusterGraphIsForest_iff_of_site_ne original same).mp (forest original)

private theorem descendant_prefix_schedule
    {M : RawIncidence} (acyclic : M.ParentAcyclic) (parent : M.Atom) :
    ∃ schedule : M.Definition73AtomLinearization, ∀ atom : M.Atom,
      schedule.indexOf atom ≤ schedule.indexOf parent ↔
        atom ∈ M.descendantsIn Finset.univ parent := by
  let base := acyclic.definition73AtomLinearization
  let S := M.descendantsIn Finset.univ parent
  have parentIn : parent ∈ S := M.mem_descendantsIn_self (Finset.mem_univ _)
  have closed {a b : M.Atom} (edge : M.Parent a b) (inside : a ∈ S) : b ∈ S := by
    rcases (M.mem_descendantsIn Finset.univ parent a).mp inside with ⟨_, same | before⟩
    · rw [same] at edge
      exact (M.mem_descendantsIn Finset.univ parent b).mpr
        ⟨Finset.mem_univ _, Or.inr (M.precedes_of_parent edge)⟩
    · exact (M.mem_descendantsIn Finset.univ parent b).mpr
        ⟨Finset.mem_univ _, Or.inr (before.tail edge)⟩
  let rank : Definition73RealAtomTimes M := fun atom =>
    if atom ∈ S then ((base.indexOf atom).val : ℝ)
    else ((base.indexOf atom).val : ℝ) + M.atomCount
  have order (a b : M.Atom) (edge : M.Parent a b) : rank b < rank a := by
    have ordered : ((base.indexOf b).val : ℝ) < ((base.indexOf a).val : ℝ) := by
      have indexed : (base.indexOf b).val < (base.indexOf a).val :=
        base.indexOf_lt_of_parent edge
      exact_mod_cast indexed
    by_cases aIn : a ∈ S
    · simp only [rank, ite_eq_left aIn, ite_eq_left (closed edge aIn)]
      exact ordered
    · by_cases bIn : b ∈ S
      · simp only [rank, ite_eq_left bIn, ite_eq_right aIn]
        have below : ((base.indexOf b).val : ℝ) < (M.atomCount : ℝ) := by
          exact_mod_cast (base.indexOf b).isLt
        have nonnegative : 0 ≤ ((base.indexOf a).val : ℝ) := by positivity
        linarith
      · simp only [rank, ite_eq_right aIn, ite_eq_right bIn]
        linarith
  obtain ⟨schedule, ordered⟩ :=
    RawIncidence.exists_definition73WeakChronologicalLinearization rank order
  refine ⟨schedule, fun atom => ⟨?_, ?_⟩⟩
  · intro before
    by_contra outside
    have outsideS : atom ∉ S := outside
    have comparison := ordered before
    dsimp only at comparison
    rw [schedule.atomAt_indexOf, schedule.atomAt_indexOf] at comparison
    simp only [rank, ite_eq_right outsideS, ite_eq_left parentIn] at comparison
    have below : ((base.indexOf parent).val : ℝ) < (M.atomCount : ℝ) := by
      exact_mod_cast (base.indexOf parent).isLt
    have nonnegative : 0 ≤ ((base.indexOf atom).val : ℝ) := by positivity
    linarith
  · intro inside
    rcases (M.mem_descendantsIn Finset.univ parent atom).mp inside with ⟨_, rfl | before⟩
    · exact le_rfl
    · exact (schedule.indexOf_lt_of_precedes before).le

private theorem ov_c_chain_precedes
    {M : RawIncidence} (path : M.LinePathWellFormed) {a b : M.Atom}
    (chain : Relation.TransGen M.OvCStep a b) : M.Precedes b a ∧ M.atomKind b = .C := by
  induction chain with
  | single step => exact ⟨M.precedes_of_ovParent path step.1, step.2⟩
  | tail _ step ih =>
      exact ⟨RawIncidence.Precedes.trans M (M.precedes_of_ovParent path step.1) ih.1, step.2⟩

private theorem serial_at_port_pair
    {M : RawIncidence} {atom : M.Atom} {bottom top : M.Port}
    (serial : M.Definition73SerialPairAt atom bottom top) :
    M.SerialAt atom (M.portEdge bottom) (M.portEdge top) := by
  refine ⟨M.edgeAtAtomOnBottom_portEdge serial.1, ?_, serial.2.2⟩
  exact (M.edgeAtAtomOnSide_iff _ _ _).mpr
    ⟨top, ((M.mem_topPortsAt atom top).mp serial.2.1).1,
      ((M.mem_topPortsAt atom top).mp serial.2.1).2, rfl⟩

private theorem frontier_after_top_port
    {M : RawIncidence} (schedule : M.Definition73AtomLinearization)
    (path : M.LinePathWellFormed) (p : M.Definition73AtomBranchPresentationFamily)
    (port : M.Port) (top : M.portSide port = .top) :
    schedule.definition73ScheduledFrontierEdges path p
        ((schedule.indexOf (M.portAtom port)).val + 1)
        (Nat.succ_le_of_lt (schedule.indexOf (M.portAtom port)).isLt)
        (M.lineOfEdge (M.portEdge port)) = M.portEdge port := by
  let index := schedule.indexOf (M.portAtom port)
  let presentation := p (M.portAtom port)
  have member : port ∈ M.topPortsAt (M.portAtom port) :=
    (M.mem_topPortsAt _ _).mpr ⟨rfl, top⟩
  let pair : M.BottomPortPair (M.portAtom port) :=
    ⟨presentation.bottomFirst, presentation.bottomSecond,
      presentation.bottomFirst_ne_second, presentation.bottomPortsAt_eq_pair⟩
  have different := pair.lineOfPortEdge_ne path
  rw [Definition73AtomLinearization.definition73ScheduledFrontierEdges_succ]
  simp only [Fin.eta]
  rw [schedule.atomAt_indexOf]
  change Function.update
    (Function.update (schedule.definition73ScheduledFrontierEdges path p index.val
      (Nat.le_of_lt index.isLt))
      (M.lineOfEdge (M.portEdge presentation.bottomFirst)) (M.portEdge presentation.topFirst))
    (M.lineOfEdge (M.portEdge presentation.bottomSecond)) (M.portEdge presentation.topSecond)
    (M.lineOfEdge (M.portEdge port)) = M.portEdge port
  rcases presentation.top_exhaustive port member with first | second
  · rw [congrArg M.portEdge first, ← presentation.first_serial.2.2,
      Function.update_of_ne different, Function.update_self]
  · rw [congrArg M.portEdge second, ← presentation.second_serial.2.2, Function.update_self]

private theorem frontier_phase_after_top_port
    {M : RawIncidence} (schedule : M.Definition73AtomLinearization)
    (path : M.LinePathWellFormed) (p : M.Definition73AtomBranchPresentationFamily)
    {d : ℕ} (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (contact : ∀ atom, state ∈ (p atom).definition73RegularContactStateSet epsilon)
    (port : M.Port) (top : M.portSide port = .top)
    (count : ℕ) (bounded : count ≤ M.atomCount)
    (passed : (schedule.indexOf (M.portAtom port)).val + 1 ≤ count)
    (noLater : ∀ atom : M.Atom, M.atomKind atom = .C →
      (schedule.indexOf (M.portAtom port)).val < (schedule.indexOf atom).val →
      (schedule.indexOf atom).val < count →
      ¬ M.AtomOnLine atom (M.lineOfEdge (M.portEdge port))) :
    state.1 (schedule.definition73ScheduledFrontierEdges path p count bounded
      (M.lineOfEdge (M.portEdge port))) = state.1 (M.portEdge port) := by
  revert bounded passed noLater
  induction count with
  | zero => intro bounded passed noLater; omega
  | succ count ih =>
      intro bounded passed noLater
      by_cases boundary : count + 1 = (schedule.indexOf (M.portAtom port)).val + 1
      · have countRead : count = (schedule.indexOf (M.portAtom port)).val := by omega
        subst count
        rw [frontier_after_top_port schedule path p port top]
      · have passedBefore : (schedule.indexOf (M.portAtom port)).val + 1 ≤ count := by omega
        have boundedBefore : count ≤ M.atomCount := (Nat.le_succ _).trans bounded
        have previous := ih boundedBefore passedBefore
          (fun atom kind lower upper => noLater atom kind lower (upper.trans (Nat.lt_succ_self _)))
        let index : Fin M.atomCount := ⟨count, Nat.lt_of_succ_le bounded⟩
        let atom := schedule.atomAt index
        let presentation := p atom
        let line := M.lineOfEdge (M.portEdge port)
        have indexRead : (schedule.indexOf atom).val = count :=
          congrArg Fin.val (schedule.indexOf_atomAt index)
        have regularO (q : M.Port) (member : q ∈ M.bottomPortsAt atom)
            (same : M.lineOfEdge (M.portEdge q) = line) : M.atomKind atom = .O := by
          cases kind : M.atomKind atom with
          | O => rfl
          | C =>
              exact (noLater atom kind (by rw [indexRead]; omega)
                (by rw [indexRead]; exact Nat.lt_succ_self _)
                ⟨q, ((M.mem_bottomPortsAt _ _).mp member).1, same⟩).elim
        rw [Definition73AtomLinearization.definition73ScheduledFrontierEdges_succ]
        change state.1 (Function.update
          (Function.update (schedule.definition73ScheduledFrontierEdges path p count boundedBefore)
            (M.lineOfEdge (M.portEdge presentation.bottomFirst)) (M.portEdge presentation.topFirst))
          (M.lineOfEdge (M.portEdge presentation.bottomSecond)) (M.portEdge presentation.topSecond) line) =
            state.1 (M.portEdge port)
        by_cases second : line = M.lineOfEdge (M.portEdge presentation.bottomSecond)
        · rw [second, Function.update_self]
          have o := regularO presentation.bottomSecond presentation.bottomSecond_mem second.symm
          have phase := path.definition73EdgePhase_eq_of_regular_oSerialNext p epsilon state contact
            ⟨atom, o, serial_at_port_pair presentation.second_serial⟩
          have incoming : schedule.definition73ScheduledFrontierEdges path p count boundedBefore line =
              M.portEdge presentation.bottomSecond := by
            simpa only [second] using schedule.definition73ScheduledFrontierEdges_bottomPort path p
              index presentation.bottomSecond presentation.bottomSecond_mem
          have old : state.1 (M.portEdge presentation.bottomSecond) = state.1 (M.portEdge port) := by
            exact (congrArg state.1 incoming).symm.trans previous
          exact phase.symm.trans old
        · rw [Function.update_of_ne second]
          by_cases first : line = M.lineOfEdge (M.portEdge presentation.bottomFirst)
          · rw [first, Function.update_self]
            have o := regularO presentation.bottomFirst presentation.bottomFirst_mem first.symm
            have phase := path.definition73EdgePhase_eq_of_regular_oSerialNext p epsilon state contact
              ⟨atom, o, serial_at_port_pair presentation.first_serial⟩
            have incoming : schedule.definition73ScheduledFrontierEdges path p count boundedBefore line =
                M.portEdge presentation.bottomFirst := by
              simpa only [first] using schedule.definition73ScheduledFrontierEdges_bottomPort path p
                index presentation.bottomFirst presentation.bottomFirst_mem
            have old : state.1 (M.portEdge presentation.bottomFirst) = state.1 (M.portEdge port) := by
              exact (congrArg state.1 incoming).symm.trans previous
            exact phase.symm.trans old
          · rw [Function.update_of_ne first]
            exact previous

private theorem no_later_c_on_head_top
    (data : MoleculeData) (wf : data.WellFormed)
    (descent : data.incidence.DescendantOvParentChain data.layers)
    (n n' : data.incidence.Atom) (primitive : data.incidence.PrimitivePair data.layers n n')
    (schedule : data.incidence.Definition73AtomLinearization)
    (prefixOrder : ∀ atom, schedule.indexOf atom ≤ schedule.indexOf n ↔
      atom ∈ data.incidence.descendantsIn Finset.univ n)
    (port : (generalCutOutputData data wf {n, n'} true).incidence.Port)
    (top : (generalCutOutputData data wf {n, n'} true).incidence.portSide port = .top)
    (nonbond : (generalCutOutputData data wf {n, n'} true).incidence.edgeForm
      ((generalCutOutputData data wf {n, n'} true).incidence.portEdge port) ≠ .bond) :
    let old := (generalCutOutputPortEquiv data wf {n, n'} true port).val
    ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C →
      schedule.indexOf (data.incidence.portAtom old) < schedule.indexOf atom →
      schedule.indexOf atom ≤ schedule.indexOf n →
      ¬ data.incidence.AtomOnLine atom (data.incidence.lineOfEdge (data.incidence.portEdge old)) := by
  intro old atom kind before bounded onLine
  let M := data.incidence
  let F := generalCutOutputData data wf {n, n'} true
  let ports := generalCutOutputPortEquiv data wf {n, n'} true
  let atoms := generalCutOutputAtomEquiv data wf {n, n'} true
  obtain ⟨_kinds, _owners, _forms, sides, _serial⟩ :=
    p1218_actual_output_literal_decoders data wf {n, n'} true
  have oldTop : M.portSide old = .top := (sides port).symm.trans top
  have selected : M.portAtom old ∈ ({n, n'} : Finset M.Atom) :=
    of_decide_eq_true (ports port).property
  rcases Finset.mem_insert.mp selected with first | last
  · rw [first] at before
    exact (not_lt_of_ge bounded before).elim
  · have owner : M.portAtom old = n' := Finset.mem_singleton.mp last
    have lowOn : M.AtomOnLine n' (M.lineOfEdge (M.portEdge old)) := ⟨old, owner, rfl⟩
    obtain ⟨edge, walk, line⟩ := q1217_serial_path_of_atoms_on_line
      wf.linePathWellFormed schedule lowOn onLine (by
        change schedule.indexOf (M.portAtom old) < schedule.indexOf atom at before
        rwa [owner] at before)
    obtain ⟨above, via, _abovePath⟩ := M.p125_serialPath_last walk
    obtain ⟨incoming, passage⟩ := wf.linePathWellFormed.exists_serialAt_of_top_incidence via.2.2
    have incomingLine : M.lineOfEdge incoming = M.lineOfEdge (M.portEdge old) :=
      passage.2.2.trans line
    have oldAt : M.EdgeAtAtomOnSide n' .top (M.portEdge old) :=
      (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨old, owner, oldTop, rfl⟩
    obtain ⟨lower, oldSerial⟩ := wf.linePathWellFormed.exists_serialAt_of_top_incidence oldAt
    have lowerLine : M.lineOfEdge lower = M.lineOfEdge (M.portEdge old) := oldSerial.2.2
    have edgeRead : edge = M.portEdge old :=
      (M.serialAt_edges_eq_of_same_atom_line wf.linePathWellFormed incomingLine lowerLine
        passage oldSerial).2
    obtain ⟨c, reach, upper, upperAt, serialChain⟩ := M.p125_serialPath_collapse walk
    have seen : M.SeesAtom old c := Or.inr ⟨oldTop, upper, upperAt, edgeRead ▸ serialChain⟩
    have cKind : M.atomKind c = .C := by
      rcases reach with rfl | reach
      · exact kind
      · exact (ov_c_chain_precedes wf.linePathWellFormed reach).2
    have cInside : c ∈ M.descendantsIn Finset.univ n := by
      have atomInside := (prefixOrder atom).mp bounded
      rcases (M.mem_descendantsIn Finset.univ n atom).mp atomInside with ⟨_, atHead | below⟩
      · rcases reach with rfl | reach
        · exact (M.mem_descendantsIn Finset.univ n _).mpr
            ⟨Finset.mem_univ _, Or.inl atHead⟩
        · have cBefore := (ov_c_chain_precedes wf.linePathWellFormed reach).1
          rw [atHead] at cBefore
          exact (M.mem_descendantsIn Finset.univ n c).mpr
            ⟨Finset.mem_univ _, Or.inr cBefore⟩
      · rcases reach with rfl | reach
        · exact (M.mem_descendantsIn Finset.univ n c).mpr ⟨Finset.mem_univ _, Or.inr below⟩
        · exact (M.mem_descendantsIn Finset.univ n c).mpr
            ⟨Finset.mem_univ _, Or.inr
              (RawIncidence.Precedes.trans M (ov_c_chain_precedes wf.linePathWellFormed reach).1 below)⟩
    by_cases equal : c = n
    · let nativeN : F.incidence.Atom := atoms.symm ⟨n, by simp⟩
      have nativeRead : (generalCutOutputAtomEquiv data wf {n, n'} true nativeN).val = n :=
        congrArg Subtype.val (atoms.apply_symm_apply _)
      have nativeSeen : F.incidence.SeesAtom port nativeN :=
        (p1218_actual_free_output_seesAtom_iff data wf {n, n'} port nativeN).mpr
          (by
            change M.SeesAtom old (generalCutOutputAtomEquiv data wf {n, n'} true nativeN).val
            rw [nativeRead]
            simpa only [equal] using seen)
      exact nonbond (F.incidence.edgeForm_eq_bond_of_seesAtom
        (generalCutOutputData_wellFormed data wf {n, n'} true).linePathWellFormed nativeSeen)
    · have below : M.Precedes c n :=
        ((M.mem_descendantsIn Finset.univ n c).mp cInside).2.resolve_left equal
      have parent : M.OvParent c n' := by
        simpa only [owner] using M.ovParent_of_seesAtom_top oldTop seen
      exact primitive.2.2 (descent n n' c primitive.1 primitive.2.1 below parent cKind)

private theorem original_port_phase
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    (p : data.incidence.Definition73AtomBranchPresentationFamily) {d : ℕ}
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (contact : ∀ atom, state ∈ (p atom).definition73RegularContactStateSet epsilon)
    (port : (generalCutOutputData data wf A true).incidence.Port) :
    (generalCutOutputState data wf A true
      (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic A state)).1
        ((generalCutOutputData data wf A true).incidence.portEdge port) =
      state.1 (data.incidence.portEdge (generalCutOutputPortEquiv data wf A true port).val) := by
  let restriction := generalCutOutputRealization data wf A true
  have incident : (generalCutOutputData data wf A true).incidence.portEdge port =
      restriction.edgeEquiv (restriction.portEquiv.symm port).edge := by
    simpa only [Equiv.apply_symm_apply] using restriction.portEdge_map (restriction.portEquiv.symm port)
  change generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic A d state.1
    (restriction.edgeEquiv.symm
      ((generalCutOutputData data wf A true).incidence.portEdge port)).val = _
  rw [incident, Equiv.symm_apply_apply]
  exact generalCutPhaseReader_port wf.linePathWellFormed wf.parentAcyclic A d state.1
    (originalAffectedBondDiagonal_of_regularContact wf.linePathWellFormed A d p epsilon state contact)
    (generalCutOutputPortEquiv data wf A true port).val

/-- The original layer forests and their actual O-deletion prefix
produce a legal original descendant prefixOrder. On every true original regular
state, the SAME actual free Choice1 head top is its literal line restriction.
The complete old-line projection includes the head's original empty lines. -/
theorem q1217_actual_choice_one_top_frontier
    (M N : LabeledMolecule)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (trace : ODeletionPrefix M.data N.data)
    (n n' : N.data.incidence.Atom)
    (primitive : N.data.incidence.PrimitivePair N.data.layers n n')
    (R : N.data.incidence.proposition1217Run)
    (head : R.steps.head? = some (Finset.univ, {n, n'}))
    (p : N.data.incidence.Definition73AtomBranchPresentationFamily) :
    let A : Finset N.data.incidence.Atom := {n, n'}
    let F := generalCutOutputData N.data N.wellFormed A true
    let wfF := generalCutOutputData_wellFormed N.data N.wellFormed A true
    let oldLine := outputOldLine N.data N.wellFormed A true
    ∃ schedule : N.data.incidence.Definition73AtomLinearization,
      R.steps.head? = some (Finset.univ, A) ∧
      (∀ atom, schedule.indexOf atom ≤ schedule.indexOf n ↔
        atom ∈ N.data.incidence.descendantsIn Finset.univ n) ∧
      ∀ (d : ℕ) (epsilon : ℝ)
        (state : Definition73AllEdgeRealAssociatedVariables d N.data.incidence),
        (∀ atom, state ∈ (p atom).definition73RegularContactStateSet epsilon) →
        (fun line : F.incidence.Line =>
          (generalCutOutputState N.data N.wellFormed A true
            (generalCutOriginalState N.wellFormed.linePathWellFormed
              N.wellFormed.parentAcyclic A state)).1
                (wfF.linePathWellFormed.lineEnds.topEndOf line).val) =
          fun line : F.incidence.Line => state.1
            (schedule.definition73ScheduledFrontierEdges N.wellFormed.linePathWellFormed p
              ((schedule.indexOf n).val + 1) (Nat.succ_le_of_lt (schedule.indexOf n).isLt)
              (oldLine line)) := by
  intro A F wfF oldLine
  have forest := prefix_forests trace sourceForests
  have descent := q1217_exact_forest_descendant_ov_parent_chain N.data N.wellFormed forest
  obtain ⟨schedule, prefixOrder⟩ := descendant_prefix_schedule N.wellFormed.parentAcyclic n
  refine ⟨schedule, head, prefixOrder, ?_⟩
  intro d epsilon state contact
  funext line
  let edge := (wfF.linePathWellFormed.lineEnds.topEndOf line).val
  have top := (wfF.linePathWellFormed.lineEnds.topEndOf line).property
  have lineRead : F.incidence.lineOfEdge edge = line := wfF.linePathWellFormed.lineEnds.lineOfEdge_topEndOf line
  change (generalCutOutputState N.data N.wellFormed A true
    (generalCutOriginalState N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic A state)).1 edge = _
  rcases ((F.incidence.isTopEnd_iff edge).mp top).2 with empty | ⟨port, incident, side⟩
  · let restriction := generalCutOutputRealization N.data N.wellFormed A true
    let wholeEdge := restriction.edgeEquiv.symm edge
    have wholeEmpty : (MoleculeData.GeneralCutData.generalCutData N.data N.wellFormed A).incidence.edgeForm
        wholeEdge.val = .emptyEnd := by
      rw [← restriction.edgeForm_map wholeEdge, Equiv.apply_symm_apply]
      exact empty
    change (generalCutRaw N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic A).edgeForm
      wholeEdge.val = .emptyEnd at wholeEmpty
    obtain ⟨untouched | ⟨edgeClass, localEdge⟩, named⟩ :=
      (generalCutEdgeNaming N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic A).surjective wholeEdge.val
    · have originalEmpty : N.data.incidence.edgeForm untouched.val = .emptyEnd := by
        rw [← named, generalCutRaw_untouched_edgeForm] at wholeEmpty
        exact wholeEmpty
      have oldOwner : oldLine line = N.data.incidence.lineOfEdge untouched.val := by
        change outputOldLine N.data N.wellFormed A true line = _
        rw [← lineRead, outputOldLine_lineOfEdge]
        change (generalCutRaw N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic A).lineOfEdge
          wholeEdge.val = _
        rw [← named]
        exact generalCutRaw_untouched_lineOfEdge N.wellFormed.linePathWellFormed
          N.wellFormed.parentAcyclic A untouched
      have originalBottom : (N.wellFormed.linePathWellFormed.lineEnds.bottomEndOf
          (N.data.incidence.lineOfEdge untouched.val)).val = untouched.val := by
        have bottom : N.data.incidence.IsBottomEnd untouched.val :=
          (N.data.incidence.isBottomEnd_iff _).mpr
            ⟨(N.data.incidence.mem_endEdges _).mpr (Or.inr (Or.inr originalEmpty)), Or.inl originalEmpty⟩
        exact congrArg Subtype.val
          (N.wellFormed.linePathWellFormed.lineEnds.bottomEndOf_lineOfEdge ⟨untouched.val, bottom⟩)
      have readPhase : (generalCutOutputState N.data N.wellFormed A true
          (generalCutOriginalState N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic A state)).1 edge =
            state.1 untouched.val := by
        change generalCutPhaseReader N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic A d
          state.1 wholeEdge.val = _
        rw [← named]
        exact generalCutPhaseReader_named_untouched N.wellFormed.linePathWellFormed
          N.wellFormed.parentAcyclic A d state.1 untouched
      rw [readPhase, oldOwner,
        schedule.definition73ScheduledFrontierEdges_of_emptyLine N.wellFormed.linePathWellFormed p
          (N.data.incidence.lineOfEdge untouched.val)
          (by rw [originalBottom]; exact originalEmpty), originalBottom]
    · rw [← named] at wholeEmpty
      exact (generalCutRaw_affected_not_empty N.wellFormed.linePathWellFormed
        N.wellFormed.parentAcyclic A edgeClass localEdge wholeEmpty).elim
  · have portEdge : F.incidence.portEdge port = edge := (F.incidence.mem_portsOfEdge _ _).mp incident
    let old := (generalCutOutputPortEquiv N.data N.wellFormed A true port).val
    obtain ⟨_kinds, _owners, _forms, sides, _serial⟩ :=
      p1218_actual_output_literal_decoders N.data N.wellFormed A true
    have oldTop : N.data.incidence.portSide old = .top := (sides port).symm.trans side
    have selected : N.data.incidence.portAtom old ∈ A :=
      of_decide_eq_true (generalCutOutputPortEquiv N.data N.wellFormed A true port).property
    have oldBefore : schedule.indexOf (N.data.incidence.portAtom old) ≤ schedule.indexOf n := by
      rcases Finset.mem_insert.mp selected with first | last
      · rw [first]
      · rw [Finset.mem_singleton.mp last]
        exact (schedule.indexOf_lt_of_precedes
          (N.data.incidence.precedes_of_ovParent N.wellFormed.linePathWellFormed primitive.2.1)).le
    have nonbond : F.incidence.edgeForm (F.incidence.portEdge port) ≠ .bond := by
      rw [portEdge]
      intro bond
      have endForm := (F.incidence.mem_endEdges edge).mp ((F.incidence.isTopEnd_iff edge).mp top).1
      rw [bond] at endForm
      rcases endForm with endForm | endForm | endForm <;> cases endForm
    have phase := frontier_phase_after_top_port schedule N.wellFormed.linePathWellFormed p
      epsilon state contact old oldTop ((schedule.indexOf n).val + 1)
      (Nat.succ_le_of_lt (schedule.indexOf n).isLt) (Nat.succ_le_succ oldBefore)
      (fun atom kind lower upper => no_later_c_on_head_top N.data N.wellFormed descent n n'
        primitive schedule prefixOrder port side nonbond atom kind lower (by omega))
    have owner : oldLine line = N.data.incidence.lineOfEdge (N.data.incidence.portEdge old) := by
      rw [← lineRead, ← portEdge]
      exact outputOldLine_port N.data N.wellFormed A true port
    calc
      _ = state.1 (N.data.incidence.portEdge old) := by
        have read := original_port_phase N.data N.wellFormed A p epsilon state contact port
        change (generalCutOutputState N.data N.wellFormed A true
          (generalCutOriginalState N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic A state)).1
            (F.incidence.portEdge port) = state.1 (N.data.incidence.portEdge old) at read
        rwa [portEdge] at read
      _ = _ := by
        rw [owner]
        exact phase.symm

end

end Boltzmann.HardSphere

module

public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateFarPair
public import Boltzmann.Estimates.Section14SingleAtomLeafFactoryFarTree
public import Boltzmann.Molecule.Section14SingleAtomLeafFactoryFarPorts

/-!
# The far pair step of the tally sided spine: proof (node B5r, H1)

Locked arXiv:2408.07818v3, Definition 8.2 (printed p. 68), Definition 8.3(2) (printed
pp. 68--70), Definition 8.12 and Remark 8.17 (printed pp. 71--74), Definition 9.4(3b)
((9.47)), Proposition 9.3(1) ((9.22), (9.25)--(9.29), printed pp. 78--79), Section 14.3 Point 5
and (14.30) (printed pp. 176--177).

`tallyFarPair_of_fixedPorts` proves node B5's `TallyFarPairStatement` from F3
(`SidedSpineFixedPortsStatement`, a named hypothesis), and `tallyFarPair` closes it with
`sidedSpineFixedPorts`. For a `{33A}` step `[first, second]` of the tally (state `S`), with fixed
ports `firstFixed`, `secondFixed` (fixed in `S`):

* the leaf `t₁` of `first` has a fixed end in the class of `firstFixed`, the leaf `t₂` of
  `second` has a fixed end in the class of `secondFixed` (`ownEdge`) and one in the class `σ` of
  the piece's bond (`copyEdge`) — the fixed ends of a state are seen by the leaves
  (`exists_fixedPortRHS_of_portForm_fixed` and F3);
* `copyEdge` reads a free end of `t₁` (`bondEdge`): every terminal fixed coordinate reads an
  original fixed edge or a free coordinate of an earlier terminal (Remark 8.17,
  `terminalFixedParameters_original_or_earlier`), the coordinate it reads stays in its original
  class (`sourceEdge_portEdge_sameClass`), and the only atom of `σ` before `second` is `first`
  (`σ` is intact in `S`);
* `ownEdge` does not read `t₁` unless `firstFixed` and `secondFixed` share their class;
* at an O-atom the bond is not on the line of the fixed end (`σ` is not the class of
  `firstFixed`).

The far condition is: `firstFixed` and `secondFixed` lie in different maximal ov-segments, and the
boundary values of the fixed end of `t₁` and of `ownEdge` are farther apart than
`nearThreshold d ε`. It reads only the terminals before `t₁` (and `t₂` follows `t₁`); on the
regular-contact support the boundary values are the original port values
(`terminal_port_phase`, Definition 3.1(4)), and ports of one class carry one phase; the bound is
`section14_far_pair_tree_bound`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalBoundaryCausality
open ActualTerminalAtomPartition ActualTerminalCoordinateChart
open Section14SelectedNativeIntegration Section14FixedTopCutStepLaw MixedFixedRootComposition
open ActualNativeFreeSpine Section14SingleAtomLeafFactory
open Section14FixedTopSpineFixedPortsProof
open Boltzmann.Estimates.Section14ChoiceTwoClassBolRate
open Boltzmann.Estimates.Section92ActualThirtyThreeATubeVolume
open scoped ENNReal

noncomputable section

/-! ## Reading original coordinates -/

/-- Two original edges read equally by every reassembled original state are equal. -/
theorem edge_eq_of_originalState_eq {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) {first second : data.incidence.Edge}
    (same : ∀ (fixed : Definition73FixedPhaseConfiguration 1 data.incidence) (inputs : Inputs tree 1),
      (originalState tree 1 fixed inputs).1 first = (originalState tree 1 fixed inputs).1 second) :
    first = second := by
  classical
  by_contra different
  obtain ⟨p, q, distinct⟩ := exists_pair_ne (PhasePoint 1)
  let phases : data.incidence.Edge → PhasePoint 1 := fun edge => if edge = first then p else q
  obtain ⟨⟨star, fixed⟩, readback⟩ :=
    (definition73StarFixedPhaseMeasurableEquiv 1 data.incidence).surjective phases
  have read := same fixed (terminalMeasurableEquiv tree 1 (star, fun _ => 0))
  unfold originalState at read
  simp only [MeasurableEquiv.symm_apply_apply] at read
  change (definition73StarFixedPhaseMeasurableEquiv 1 data.incidence (star, fixed)) first =
    (definition73StarFixedPhaseMeasurableEquiv 1 data.incidence (star, fixed)) second at read
  rw [readback] at read
  simp only [phases, ite_eq_left rfl, ite_eq_right (Ne.symm different)] at read
  exact distinct read

/-- A terminal fixed coordinate that reads a free coordinate of a terminal reads the same
original edge. -/
theorem sourceEdge_eq_of_reads_star {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) {t t' : TerminalComponent tree}
    (edge : Definition73FixedEdge (terminalData tree t).incidence)
    (star : Definition73StarEdge (terminalData tree t').incidence)
    (reads : ∀ (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
      (inputs : Inputs tree d), terminalFixedParameters tree d fixed inputs t edge = (inputs t').1 star) :
    ActualTerminalClassReflection.sourceEdge tree t edge.1 =
      ActualTerminalClassReflection.sourceEdge tree t' star.1 := by
  apply edge_eq_of_originalState_eq tree
  intro fixed inputs
  rw [← terminalFixedParameters_eq_sourceEdge, reads, ← currentState_phase_eq_sourceEdge]
  unfold currentState
  exact (definition73GlueFixedPhase_apply_star 1 _ _ _ star).symm

/-- A terminal fixed coordinate that reads an original fixed coordinate reads that original
edge. -/
theorem sourceEdge_eq_of_reads_fixed {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) {t : TerminalComponent tree}
    (edge : Definition73FixedEdge (terminalData tree t).incidence)
    (original : Definition73FixedEdge data.incidence)
    (reads : ∀ (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
      (inputs : Inputs tree d), terminalFixedParameters tree d fixed inputs t edge = fixed original) :
    ActualTerminalClassReflection.sourceEdge tree t edge.1 = original.1 := by
  apply edge_eq_of_originalState_eq tree
  intro fixed inputs
  rw [← terminalFixedParameters_eq_sourceEdge, reads]
  unfold originalState
  exact (definition73GlueFixedPhase_apply_fixed 1 _ _ _ original).symm

private theorem glue_restrict_pair (d : ℕ) (M : RawIncidence)
    (phase : Definition73AllEdgePhaseConfiguration d M) :
    definition73GlueFixedPhase d M (definition73RestrictFixedPhase d M phase)
      (definition73RestrictStarPhase d M phase) = phase := by
  funext edge
  by_cases star : edge ∈ M.starEdges
  · exact definition73GlueFixedPhase_apply_star d M _ _ ⟨edge, star⟩
  · exact definition73GlueFixedPhase_apply_fixed d M _ _
      ⟨edge, (M.not_mem_starEdges_iff_mem_fixedEndEdges edge).mp star⟩

/-- **On the regular-contact support a terminal boundary value is the original port value.** -/
theorem terminalFixedParameters_eq_port_of_regular {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (inputs : Inputs tree d) (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (regular : ∀ atom, originalState tree d fixed inputs ∈
      (presentations atom).definition73RegularContactStateSet epsilon)
    (t : TerminalComponent tree) (port : (terminalData tree t).incidence.Port)
    (mem : (terminalData tree t).incidence.portEdge port ∈ (terminalData tree t).incidence.fixedEndEdges) :
    terminalFixedParameters tree d fixed inputs t ⟨_, mem⟩ =
      (originalState tree d fixed inputs).1
        (data.incidence.portEdge (Section14TerminalWitnessReadback.originalPort tree t port)) := by
  have glue : (currentState tree d fixed inputs t).1 ((terminalData tree t).incidence.portEdge port) =
      terminalFixedParameters tree d fixed inputs t ⟨_, mem⟩ :=
    definition73GlueFixedPhase_apply_fixed d _ _ _ ⟨_, mem⟩
  rw [← glue, ← originalRead_originalState tree d fixed inputs t]
  unfold Section14CausalNearEnvelope.originalRead
  have regular' : ∀ atom, (definition73GlueFixedPhase d data.incidence
      (definition73RestrictFixedPhase d data.incidence (originalState tree d fixed inputs).1)
      (definition73RestrictStarPhase d data.incidence (originalState tree d fixed inputs).1),
      (originalState tree d fixed inputs).2) ∈
        (presentations atom).definition73RegularContactStateSet epsilon := by
    rw [glue_restrict_pair]
    exact regular
  have phase := Section14TerminalWitnessReadback.terminal_port_phase tree d presentations epsilon
    (definition73RestrictFixedPhase d data.incidence (originalState tree d fixed inputs).1)
    (definition73RestrictStarPhase d data.incidence (originalState tree d fixed inputs).1,
      (originalState tree d fixed inputs).2) regular' t port
  rw [phase, glue_restrict_pair]

/-! ## Bookkeeping on lists -/

theorem mem_takeWhile_ne_of_idxOf_lt {α : Type*} [DecidableEq α] {l : List α} {a b : α}
    (member : a ∈ l) (lt : l.idxOf a < l.idxOf b) :
    a ∈ l.takeWhile (fun x => decide (x ≠ b)) := by
  rw [takeWhile_ne_eq_take_idxOf]
  exact (List.mem_take_iff_idxOf_lt member).mpr lt

theorem idxOf_second_of_split {α : Type*} [DecidableEq α] {l L₁ L₂ : List α} {a b : α}
    (nodup : l.Nodup) (split : l = L₁ ++ a :: b :: L₂) : l.idxOf b = l.idxOf a + 1 := by
  subst split
  have parts := List.nodup_append.mp nodup
  have aNot : a ∉ L₁ := fun inside => parts.2.2 a inside a List.mem_cons_self rfl
  have bNot : b ∉ L₁ := fun inside =>
    parts.2.2 b inside b (List.mem_cons_of_mem _ List.mem_cons_self) rfl
  have ab : a ≠ b := by
    have tail := parts.2.1
    rw [List.nodup_cons] at tail
    exact fun same => tail.1 (same ▸ List.mem_cons_self)
  rw [List.idxOf_append_of_notMem aNot, List.idxOf_append_of_notMem bNot, List.idxOf_cons_self,
    List.idxOf_cons_ne _ ab, List.idxOf_cons_self]

/-! ## The `{33A}` pair of a tally spine -/

/-- The bond of a `{33A}` piece: a port of `second` whose maximal ov-segment is intact in the
state and contains `first`. -/
theorem exists_sigma_port {M : RawIncidence} {S A : Finset M.Atom}
    (shape : M.PieceIsThirtyThreeA S A) {first second : M.Atom} (pair : A = {first, second})
    (different : first ≠ second) :
    ∃ q : M.Port, M.portAtom q = second ∧ M.SegmentIntact S (M.portEdge q) ∧
      first ∈ M.segmentAtoms (M.portEdge q) := by
  obtain ⟨⟨m, n, _, pairW, ⟨p, q, patom, qatom, pbond, qbond, psees, qsees⟩, _, _⟩, _⟩ := shape
  have firstMem : first ∈ ({m, n} : Finset M.Atom) := by
    rw [← pairW, pair]
    exact Finset.mem_insert_self _ _
  have secondMem : second ∈ ({m, n} : Finset M.Atom) := by
    rw [← pairW, pair]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rcases Finset.mem_insert.mp firstMem with hf | hf <;>
    rcases Finset.mem_insert.mp secondMem with hs | hs
  · exact absurd (hf.trans hs.symm) different
  · rw [Finset.mem_singleton] at hs
    obtain ⟨intact, member⟩ := Section14FixedTopSpineLeafKinds.facing_of_pieceBond qbond qsees
    exact ⟨q, qatom.trans hs.symm, intact, hf ▸ member⟩
  · rw [Finset.mem_singleton] at hf
    obtain ⟨intact, member⟩ := Section14FixedTopSpineLeafKinds.facing_of_pieceBond pbond psees
    exact ⟨p, patom.trans hs.symm, intact, hf ▸ member⟩
  · rw [Finset.mem_singleton] at hf hs
    exact absurd (hf.trans hs.symm) different

/-- A port satisfying F3's fixed-port condition for the atoms before its atom `a` lifts to a
fixed end of the terminal of `a`. -/
theorem exists_leaf_fixed_port (F3 : SidedSpineFixedPortsStatement)
    {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf} (spine : SidedSpine tree)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (small : spine.BaseSmall) {a : data.incidence.Atom} {q : data.incidence.Port}
    (atA : data.incidence.portAtom q = a) {E : Finset data.incidence.Atom}
    (earlier : ((sidedSpineAtoms spine).takeWhile (· ≠ a)).toFinset = E)
    (rhs : FixedPortRHS data.incidence E q) :
    ∃ p : (terminalData tree (terminalOfOriginalAtom tree a)).incidence.Port,
      Section14TerminalWitnessReadback.originalPort tree (terminalOfOriginalAtom tree a) p = q ∧
        (terminalData tree (terminalOfOriginalAtom tree a)).incidence.edgeForm
          ((terminalData tree (terminalOfOriginalAtom tree a)).incidence.portEdge p) =
            .nonemptyEnd .fixed := by
  subst atA
  have owner : data.incidence.portAtom q = terminalAtomSigmaEquiv tree
      ⟨terminalOfOriginalAtom tree (data.incidence.portAtom q),
        ((terminalAtomSigmaEquiv tree).symm (data.incidence.portAtom q)).2⟩ :=
    ((terminalAtomSigmaEquiv tree).apply_symm_apply _).symm
  obtain ⟨p, _, original⟩ := Section14TerminalWitnessReadback.exists_terminal_port tree
    (terminalOfOriginalAtom tree (data.incidence.portAtom q)) _ q owner
  refine ⟨p, original, ?_⟩
  have fixedIff := F3 spine noEmpty small (terminalOfOriginalAtom tree (data.incidence.portAtom q)) p
  dsimp only at fixedIff
  rw [original, earlier] at fixedIff
  exact fixedIff.mpr rhs

/-- In a sided spine, the terminal of an atom determines the atom. -/
theorem atom_eq_of_terminalOfOriginalAtom_eq {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : SidedSpine tree)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (small : spine.BaseSmall) {a b : data.incidence.Atom}
    (same : terminalOfOriginalAtom tree a = terminalOfOriginalAtom tree b) : a = b := by
  obtain ⟨_, _, complete, index⟩ :=
    Section14FixedTopSpineOrderProof.sidedSpineOrder spine noEmpty small
  have indices := (index a).symm.trans
    ((congrArg (fun t => (terminalEquivFin tree t).val) same).trans (index b))
  exact (List.idxOf_inj (complete a)).mp indices

/-- **The far pair step of a sided spine whose peel order is a `{33A}` step of a tally.**
The state before the step is `S`; the step peels `first` then `second`, consecutive in the peel
order, with the atoms cut before them `univ \ S`; `firstFixed` and `secondFixed` carry fixed
ends of the state. -/
theorem far_pair_core (F3 : SidedSpineFixedPortsStatement)
    {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf} (spine : SidedSpine tree)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (regular : data.incidence.IsRegular) (small : spine.BaseSmall)
    {S : Finset data.incidence.Atom} {first second : data.incidence.Atom}
    (different : first ≠ second) (firstIn : first ∈ S) (secondIn : second ∈ S)
    (earlierFirst : ((sidedSpineAtoms spine).takeWhile (· ≠ first)).toFinset = Finset.univ \ S)
    (earlierSecond : ((sidedSpineAtoms spine).takeWhile (· ≠ second)).toFinset =
      Finset.univ \ S.erase first)
    (consecutive : (sidedSpineAtoms spine).idxOf second = (sidedSpineAtoms spine).idxOf first + 1)
    (sigma : ∃ q : data.incidence.Port, data.incidence.portAtom q = second ∧
      data.incidence.SegmentIntact S (data.incidence.portEdge q) ∧
      first ∈ data.incidence.segmentAtoms (data.incidence.portEdge q))
    (degreeFirst : data.incidence.degreeIn S first = 3)
    {firstFixed secondFixed : data.incidence.Port}
    (firstAt : data.incidence.portAtom firstFixed = first)
    (firstForm : data.incidence.portForm S firstFixed = .nonemptyEnd .fixed)
    (secondAt : data.incidence.portAtom secondFixed = second)
    (secondForm : data.incidence.portForm S secondFixed = .nonemptyEnd .fixed)
    (three : ThreeLeaf spine (terminalOfOriginalAtom tree first))
    (two : TwoLeaf spine (terminalOfOriginalAtom tree second))
    {d : ℕ} (hd : 2 ≤ d) (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ far : Definition73FixedPhaseConfiguration d data.incidence → Inputs tree d → Prop,
      (∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence) (x : Inputs tree d)
          (t : TerminalComponent tree)
          (y : Definition73AllEdgeRealAssociatedVariables d (terminalData tree t).incidence),
        terminalEquivFin tree (terminalOfOriginalAtom tree first) ≤ terminalEquivFin tree t →
        (far fixed (update tree d x t y) ↔ far fixed x)) ∧
      (∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence) (x : Inputs tree d)
          (family : data.incidence.Definition73AtomBranchPresentationFamily),
        (∀ atom, originalState tree d fixed x ∈
          (family atom).definition73RegularContactStateSet epsilon) →
        RawIncidence.nearThreshold d epsilon <
          dist ((originalState tree d fixed x).1 (data.incidence.portEdge firstFixed)).1
            ((originalState tree d fixed x).1 (data.incidence.portEdge secondFixed)).1 →
        far fixed x) ∧
      ∀ (tau : PositiveLayerWidth) {T : ℝ},
        epsilon ≤ tubeThreshold d T →
        max 1 (data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ) ≤ T →
      ∀ {beta : ℝ}, 0 ≤ beta → ∀ (Cv speed : ℝ), speed ≤ |Real.log epsilon| ^ Cv →
      ∀ (firstFamily : (terminalData tree (terminalOfOriginalAtom tree first)).incidence.Definition73AtomBranchPresentationFamily)
        (firstCenters : (terminalData tree (terminalOfOriginalAtom tree first)).incidence.Edge → Position d)
        (secondFamily : (terminalData tree (terminalOfOriginalAtom tree second)).incidence.Definition73AtomBranchPresentationFamily)
        (secondCenters : (terminalData tree (terminalOfOriginalAtom tree second)).incidence.Edge → Position d)
        (radius : ℝ) (fixed : Definition73FixedPhaseConfiguration d data.incidence) (x : Inputs tree d),
        far fixed x →
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d
            (terminalData tree (terminalOfOriginalAtom tree first)).incidence epsilon) *
          (∫⁻ y, localFactor tree d fixed (terminalOfOriginalAtom tree first)
              (section14LeafFactor _ firstFamily tau epsilon beta firstCenters radius speed)
              (update tree d x (terminalOfOriginalAtom tree first) y) *
            (ENNReal.ofReal (definition73AssociatedEpsilonFactor d
                (terminalData tree (terminalOfOriginalAtom tree second)).incidence epsilon) *
              ∫⁻ y', localFactor tree d fixed (terminalOfOriginalAtom tree second)
                  (section14LeafFactor _ secondFamily tau epsilon beta secondCenters radius speed)
                  (update tree d (update tree d x (terminalOfOriginalAtom tree first) y)
                    (terminalOfOriginalAtom tree second) y')
                ∂sidedSpineTerminalKernel spine d epsilon (terminalOfOriginalAtom tree second)
                  (terminalFixedParameters tree d fixed
                    (update tree d x (terminalOfOriginalAtom tree first) y)
                    (terminalOfOriginalAtom tree second)))
            ∂sidedSpineTerminalKernel spine d epsilon (terminalOfOriginalAtom tree first)
              (terminalFixedParameters tree d fixed x (terminalOfOriginalAtom tree first))) ≤
          ENNReal.ofReal (epsilon ^ initialLinkUpsilon d *
            |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 4)) := by
  classical
  have hpath := wf.linePathWellFormed
  have hacyclic := wf.parentAcyclic
  obtain ⟨_, _, complete, index⟩ :=
    Section14FixedTopSpineOrderProof.sidedSpineOrder spine noEmpty small
  -- the leaf of `first`: a fixed end in the class of `firstFixed`
  obtain ⟨qf, qfAt, qfSame, qfRHS⟩ := exists_fixedPortRHS_of_portForm_fixed hpath hacyclic
    (by rw [firstAt]; exact firstIn) firstForm
  obtain ⟨pf, pfOrig, pfFixed⟩ := exists_leaf_fixed_port F3 spine noEmpty small
    (qfAt.trans firstAt) earlierFirst qfRHS
  -- the bond class `σ` of the piece
  obtain ⟨qσ, qσAt, σIntact, firstInσ⟩ := sigma
  have secondInσ : second ∈ data.incidence.segmentAtoms (data.incidence.portEdge qσ) := by
    rw [← qσAt]
    exact data.incidence.portAtom_mem_segmentAtoms qσ
  have notσFirst : ¬ data.incidence.SameMaximalOvSegment (data.incidence.portEdge qσ)
      (data.incidence.portEdge firstFixed) :=
    not_sameClass_of_intact hpath hacyclic regular σIntact firstInσ secondInσ different firstForm
  have notσSecond : ¬ data.incidence.SameMaximalOvSegment (data.incidence.portEdge qσ)
      (data.incidence.portEdge secondFixed) :=
    not_sameClass_of_intact hpath hacyclic regular σIntact firstInσ secondInσ different secondForm
  -- the leaf of `second`: a fixed end in `σ` and one in the class of `secondFixed`
  have secondInErase : second ∈ S.erase first := Finset.mem_erase.mpr ⟨Ne.symm different, secondIn⟩
  have secondFixedErase : data.incidence.portForm (S.erase first) secondFixed = .nonemptyEnd .fixed :=
    portForm_fixed_of_subset hpath hacyclic regular (Finset.erase_subset first S)
      (by rw [secondAt]; exact secondInErase) secondForm
  have σBroken : ¬ data.incidence.SegmentIntact (S.erase first) (data.incidence.portEdge qσ) :=
    fun intact => Finset.notMem_erase first S (intact firstInσ)
  obtain ⟨q₁, q₁At, q₁Same, q₁Fixed⟩ := exists_portForm_fixed_of_broken hpath σBroken
  obtain ⟨qc, qcAt, qcSame, qcRHS⟩ := exists_fixedPortRHS_of_portForm_fixed hpath hacyclic
    (by rw [q₁At, qσAt]; exact secondInErase) q₁Fixed
  obtain ⟨qo, qoAt, qoSame, qoRHS⟩ := exists_fixedPortRHS_of_portForm_fixed hpath hacyclic
    (by rw [secondAt]; exact secondInErase) secondFixedErase
  obtain ⟨pc, pcOrig, pcFixed⟩ := exists_leaf_fixed_port F3 spine noEmpty small
    (qcAt.trans (q₁At.trans qσAt)) earlierSecond qcRHS
  obtain ⟨po, poOrig, poFixed⟩ := exists_leaf_fixed_port F3 spine noEmpty small
    (qoAt.trans secondAt) earlierSecond qoRHS
  have σc : data.incidence.SameMaximalOvSegment (data.incidence.portEdge qσ)
      (data.incidence.portEdge qc) := q₁Same.trans qcSame
  have fixedEndMem := ((terminalData tree (terminalOfOriginalAtom tree first)).incidence.mem_fixedEndEdges
    _).mpr pfFixed
  have copyMem := ((terminalData tree (terminalOfOriginalAtom tree second)).incidence.mem_fixedEndEdges
    _).mpr pcFixed
  have ownMem := ((terminalData tree (terminalOfOriginalAtom tree second)).incidence.mem_fixedEndEdges
    _).mpr poFixed
  have distinct : (terminalData tree (terminalOfOriginalAtom tree second)).incidence.portEdge pc ≠
      (terminalData tree (terminalOfOriginalAtom tree second)).incidence.portEdge po := by
    intro same
    have ports : pc = po := (terminalData tree (terminalOfOriginalAtom tree second)).incidence.fixedEnd_unique_port
      (terminalWellFormed tree _).linePathWellFormed pcFixed rfl same.symm
    have equal : qc = qo := by rw [← pcOrig, ← poOrig, ports]
    rw [equal] at σc
    exact notσSecond (σc.trans (data.incidence.sameMaximalOvSegment_symm qoSame))
  -- the copied end reads a free end of the leaf of `first`
  obtain ⟨star, starSource, ps, psEdge, psClass⟩ :
      ∃ star : Definition73StarEdge (terminalData tree (terminalOfOriginalAtom tree first)).incidence,
        ActualTerminalClassReflection.sourceEdge tree (terminalOfOriginalAtom tree second)
            ((terminalData tree (terminalOfOriginalAtom tree second)).incidence.portEdge pc) =
          ActualTerminalClassReflection.sourceEdge tree (terminalOfOriginalAtom tree first) star.1 ∧
        ∃ ps : (terminalData tree (terminalOfOriginalAtom tree first)).incidence.Port,
          (terminalData tree (terminalOfOriginalAtom tree first)).incidence.portEdge ps = star.1 ∧
          data.incidence.SameMaximalOvSegment (data.incidence.portEdge qσ)
            (data.incidence.portEdge (Section14TerminalWitnessReadback.originalPort tree
              (terminalOfOriginalAtom tree first) ps)) := by
    have cls := sourceEdge_portEdge_sameClass tree (terminalOfOriginalAtom tree second) pc
    rw [pcOrig] at cls
    rcases ActualTerminalFixedOrigin.terminalFixedParameters_original_or_earlier tree
        (terminalOfOriginalAtom tree second) ⟨_, copyMem⟩ with
      ⟨original, reads⟩ | ⟨earlier, before, star, nonempty, reads⟩
    · exfalso
      have source := sourceEdge_eq_of_reads_fixed tree ⟨_, copyMem⟩ original reads
      rw [source] at cls
      obtain ⟨r, rEdge⟩ := Section14FixedTopSpineLeafKinds.exists_port_of_fixedEnd hpath original.2
      have rForm : data.incidence.edgeForm (data.incidence.portEdge r) = .nonemptyEnd .fixed := by
        rw [rEdge]
        exact (data.incidence.mem_fixedEndEdges _).mp original.2
      have rσ : data.incidence.SameMaximalOvSegment (data.incidence.portEdge r)
          (data.incidence.portEdge qσ) := by
        rw [rEdge]
        exact cls.trans (data.incidence.sameMaximalOvSegment_symm σc)
      have atoms := data.incidence.segmentAtoms_congr rσ
      rw [← atoms] at firstInσ secondInσ
      exact different ((eq_portAtom_of_mem_segmentAtoms_fixedEnd hpath hacyclic regular rForm
        firstInσ).trans (eq_portAtom_of_mem_segmentAtoms_fixedEnd hpath hacyclic regular rForm
          secondInσ).symm)
    · have source := sourceEdge_eq_of_reads_star tree ⟨_, copyMem⟩ star reads
      obtain ⟨ps, psEdge⟩ := exists_port_of_ne_emptyEnd (terminalWellFormed tree earlier).linePathWellFormed
        nonempty
      have clsS := sourceEdge_portEdge_sameClass tree earlier ps
      rw [psEdge, ← source] at clsS
      have link : data.incidence.SameMaximalOvSegment (data.incidence.portEdge qσ)
          (data.incidence.portEdge (Section14TerminalWitnessReadback.originalPort tree earlier ps)) :=
        σc.trans ((data.incidence.sameMaximalOvSegment_symm cls).trans clsS)
      -- the reader's atom lies in `σ`, hence in `S`
      have atomIn := data.incidence.portAtom_mem_segmentAtoms_of_sameMaximalOvSegment link
      have atomS := σIntact atomIn
      have owner : terminalOfOriginalAtom tree (data.incidence.portAtom
          (Section14TerminalWitnessReadback.originalPort tree earlier ps)) = earlier := by
        rw [Section14TerminalWitnessReadback.originalPort_atom]
        exact terminalOfOriginalAtom_sigma tree earlier _
      -- it is not before `first`, and it is before `second`
      have indexEarlier := index (data.incidence.portAtom
        (Section14TerminalWitnessReadback.originalPort tree earlier ps))
      rw [owner] at indexEarlier
      have beforeSecond : (terminalEquivFin tree earlier).val <
          (terminalEquivFin tree (terminalOfOriginalAtom tree second)).val := before
      rw [index second, consecutive, indexEarlier] at beforeSecond
      have notBefore : ¬ (sidedSpineAtoms spine).idxOf (data.incidence.portAtom
          (Section14TerminalWitnessReadback.originalPort tree earlier ps)) <
            (sidedSpineAtoms spine).idxOf first := by
        intro lt
        have inside := mem_takeWhile_ne_of_idxOf_lt (complete _) lt
        rw [← List.mem_toFinset, earlierFirst] at inside
        exact (Finset.mem_sdiff.mp inside).2 atomS
      have sameIndex : (sidedSpineAtoms spine).idxOf (data.incidence.portAtom
          (Section14TerminalWitnessReadback.originalPort tree earlier ps)) =
            (sidedSpineAtoms spine).idxOf first := by omega
      have isFirst := (List.idxOf_inj (complete _)).mp sameIndex
      rw [isFirst] at owner
      subst owner
      exact ⟨star, source, ps, psEdge, link⟩
  -- the bond is not the fixed end, and not on its line at an O-atom
  have bondNotFixed : star.1 ≠
      (terminalData tree (terminalOfOriginalAtom tree first)).incidence.portEdge pf := by
    intro same
    have starForm := star.2
    rw [RawIncidence.mem_starEdges, same, pfFixed] at starForm
    rcases starForm with h | h | h <;> cases h
  obtain ⟨_, allAtoms, _⟩ := three.1
  have single := onlyAtom_of_univ_eq_singleton allAtoms
  have legal : ∀ atom : (terminalData tree (terminalOfOriginalAtom tree first)).incidence.Atom,
      (terminalData tree (terminalOfOriginalAtom tree first)).incidence.atomKind atom = .O →
        (terminalData tree (terminalOfOriginalAtom tree first)).incidence.lineOfEdge star.1 ≠
          (terminalData tree (terminalOfOriginalAtom tree first)).incidence.lineOfEdge
            ((terminalData tree (terminalOfOriginalAtom tree first)).incidence.portEdge pf) := by
    intro atom kindO sameLine
    have leafWf := terminalWellFormed tree (terminalOfOriginalAtom tree first)
    have atoms : (terminalData tree (terminalOfOriginalAtom tree first)).incidence.portAtom ps =
        (terminalData tree (terminalOfOriginalAtom tree first)).incidence.portAtom pf :=
      (single atom _).trans (single atom _).symm
    have lines : (terminalData tree (terminalOfOriginalAtom tree first)).incidence.lineOfEdge
        ((terminalData tree (terminalOfOriginalAtom tree first)).incidence.portEdge ps) =
        (terminalData tree (terminalOfOriginalAtom tree first)).incidence.lineOfEdge
          ((terminalData tree (terminalOfOriginalAtom tree first)).incidence.portEdge pf) := by
      rw [psEdge]
      exact sameLine
    by_cases sides : (terminalData tree (terminalOfOriginalAtom tree first)).incidence.portSide ps =
        (terminalData tree (terminalOfOriginalAtom tree first)).incidence.portSide pf
    · have equal : ps = pf := (terminalData tree (terminalOfOriginalAtom tree first)).incidence.port_eq_of_same_atom_side_line
        leafWf.linePathWellFormed leafWf.parentAcyclic atoms sides lines
      apply bondNotFixed
      rw [← psEdge, equal]
    · have serial : (terminalData tree (terminalOfOriginalAtom tree first)).incidence.SerialPortsAt ps pf :=
        ⟨atoms, sides, lines⟩
      have original := Section14TerminalWitnessReadback.terminal_serial_reflect tree _ ps pf serial
      rw [pfOrig] at original
      have kind : data.incidence.atomKind (data.incidence.portAtom
          (Section14TerminalWitnessReadback.originalPort tree (terminalOfOriginalAtom tree first) ps)) =
            .O := by
        rw [Section14TerminalWitnessReadback.originalPort_atom,
          ActualThreeOriginalAtomReadback.terminalAtomSigmaEquiv_kind, single atom
            ((terminalData tree (terminalOfOriginalAtom tree first)).incidence.portAtom ps)]
        exact kindO
      have same := data.incidence.sameMaximalOvSegment_of_serialPortsAt kind original
      exact notσFirst ((psClass.trans same).trans (data.incidence.sameMaximalOvSegment_symm qfSame))
  -- unless `firstFixed` and `secondFixed` share their class, the own end does not read `first`
  have ownStable : ¬ data.incidence.SameMaximalOvSegment (data.incidence.portEdge firstFixed)
        (data.incidence.portEdge secondFixed) →
      ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence) (x : Inputs tree d)
        (y : Definition73AllEdgeRealAssociatedVariables d
          (terminalData tree (terminalOfOriginalAtom tree first)).incidence),
        terminalFixedParameters tree d fixed (update tree d x (terminalOfOriginalAtom tree first) y)
            (terminalOfOriginalAtom tree second) ⟨_, ownMem⟩ =
          terminalFixedParameters tree d fixed x (terminalOfOriginalAtom tree second) ⟨_, ownMem⟩ := by
    intro struct fixed x y
    rcases ActualTerminalFixedOrigin.terminalFixedParameters_original_or_earlier tree
        (terminalOfOriginalAtom tree second) ⟨_, ownMem⟩ with
      ⟨original, reads⟩ | ⟨earlier, _, star', nonempty', reads⟩
    · rw [reads, reads]
    · by_cases same : earlier = terminalOfOriginalAtom tree first
      · exfalso
        subst same
        have source := sourceEdge_eq_of_reads_star tree ⟨_, ownMem⟩ star' reads
        obtain ⟨p', p'Edge⟩ := exists_port_of_ne_emptyEnd
          (terminalWellFormed tree (terminalOfOriginalAtom tree first)).linePathWellFormed nonempty'
        have cls := sourceEdge_portEdge_sameClass tree (terminalOfOriginalAtom tree first) p'
        have clsOwn := sourceEdge_portEdge_sameClass tree (terminalOfOriginalAtom tree second) po
        rw [p'Edge, ← source] at cls
        rw [poOrig] at clsOwn
        have link : data.incidence.SameMaximalOvSegment (data.incidence.portEdge secondFixed)
            (data.incidence.portEdge (Section14TerminalWitnessReadback.originalPort tree
              (terminalOfOriginalAtom tree first) p')) :=
          qoSame.trans ((data.incidence.sameMaximalOvSegment_symm clsOwn).trans cls)
        have atFirst : data.incidence.portAtom (Section14TerminalWitnessReadback.originalPort tree
            (terminalOfOriginalAtom tree first) p') = first := by
          rw [Section14TerminalWitnessReadback.originalPort_atom,
            single ((terminalAtomSigmaEquiv tree).symm first).2
              ((terminalData tree (terminalOfOriginalAtom tree first)).incidence.portAtom p')]
          exact (terminalAtomSigmaEquiv tree).apply_symm_apply first
        have firstInτ : first ∈ data.incidence.segmentAtoms (data.incidence.portEdge secondFixed) := by
          rw [← atFirst]
          exact data.incidence.portAtom_mem_segmentAtoms_of_sameMaximalOvSegment link
        have τBroken : ¬ data.incidence.SegmentIntact S (data.incidence.portEdge secondFixed) := by
          intro intact
          have endForm := secondForm
          rw [data.incidence.portForm_of_intact intact] at endForm
          exact different ((eq_portAtom_of_mem_segmentAtoms_fixedEnd hpath hacyclic regular endForm
            firstInτ).trans secondAt)
        have brokenAtFirst : ¬ data.incidence.SegmentIntact S (data.incidence.portEdge
            (Section14TerminalWitnessReadback.originalPort tree (terminalOfOriginalAtom tree first) p')) :=
          fun intact => τBroken ((data.incidence.segmentIntact_congr S link).mpr intact)
        obtain ⟨r, rAt, rSame, rFixed⟩ := exists_portForm_fixed_of_broken hpath brokenAtFirst
        have card : (data.incidence.fixedPortsIn S first).card = 1 := by
          have sum := data.incidence.degreeIn_add_card_fixedPortsIn wf.atomsHaveTwoTopPorts
            wf.atomsHaveTwoBottomPorts S first
          omega
        have rMem : r ∈ data.incidence.fixedPortsIn S first :=
          (data.incidence.mem_fixedPortsIn _ _ _).mpr ⟨rAt.trans atFirst, rFixed⟩
        have fMem : firstFixed ∈ data.incidence.fixedPortsIn S first :=
          (data.incidence.mem_fixedPortsIn _ _ _).mpr ⟨firstAt, firstForm⟩
        have equal : r = firstFixed := Finset.card_le_one.mp card.le r rMem firstFixed fMem
        apply struct
        rw [← equal]
        exact (data.incidence.sameMaximalOvSegment_symm rSame).trans
          (data.incidence.sameMaximalOvSegment_symm link)
      · have unchanged : update tree d x (terminalOfOriginalAtom tree first) y earlier = x earlier :=
          Function.update_of_ne same _ _
        rw [reads, reads, unchanged]
  have thresholdNonneg : 0 ≤ RawIncidence.nearThreshold d epsilon := Real.rpow_nonneg he.le _
  have nextIndex : (terminalEquivFin tree (terminalOfOriginalAtom tree second)).val =
      (terminalEquivFin tree (terminalOfOriginalAtom tree first)).val + 1 := by
    rw [index, index, consecutive]
  refine ⟨fun fixed x => ¬ data.incidence.SameMaximalOvSegment (data.incidence.portEdge firstFixed)
      (data.incidence.portEdge secondFixed) ∧
      RawIncidence.nearThreshold d epsilon <
        dist (terminalFixedParameters tree d fixed x (terminalOfOriginalAtom tree first)
            ⟨_, fixedEndMem⟩).1
          (terminalFixedParameters tree d fixed x (terminalOfOriginalAtom tree second) ⟨_, ownMem⟩).1,
    ?_, ?_, ?_⟩
  · -- causality: only the terminals before `first` are read
    intro fixed x t y order
    have firstSame : terminalFixedParameters tree d fixed (update tree d x t y)
        (terminalOfOriginalAtom tree first) =
        terminalFixedParameters tree d fixed x (terminalOfOriginalAtom tree first) :=
      terminalFixedParameters_eq_of_prefix tree d fixed _ _ _ (fun earlier before =>
        Function.update_of_ne (fun same => by
          rw [same] at before
          exact absurd order (not_le.mpr before)) _ _)
    have ownSame : ¬ data.incidence.SameMaximalOvSegment (data.incidence.portEdge firstFixed)
          (data.incidence.portEdge secondFixed) →
        terminalFixedParameters tree d fixed (update tree d x t y) (terminalOfOriginalAtom tree second)
            ⟨_, ownMem⟩ =
          terminalFixedParameters tree d fixed x (terminalOfOriginalAtom tree second) ⟨_, ownMem⟩ := by
      intro struct
      by_cases same : t = terminalOfOriginalAtom tree first
      · subst same
        exact ownStable struct fixed x y
      · have orderVal : (terminalEquivFin tree (terminalOfOriginalAtom tree first)).val ≤
            (terminalEquivFin tree t).val := order
        have after : (terminalEquivFin tree (terminalOfOriginalAtom tree first)).val <
            (terminalEquivFin tree t).val :=
          lt_of_le_of_ne orderVal (fun h => same ((terminalEquivFin tree).injective (Fin.ext h)).symm)
        rw [terminalFixedParameters_eq_of_prefix tree d fixed (update tree d x t y) x
          (terminalOfOriginalAtom tree second) (fun earlier before => Function.update_of_ne
            (fun h => by
              rw [h] at before
              have beforeVal : (terminalEquivFin tree t).val <
                  (terminalEquivFin tree (terminalOfOriginalAtom tree second)).val := before
              omega) _ _)]
    constructor
    · rintro ⟨struct, value⟩
      refine ⟨struct, ?_⟩
      rwa [firstSame, ownSame struct] at value
    · rintro ⟨struct, value⟩
      refine ⟨struct, ?_⟩
      rwa [firstSame, ownSame struct]
  · -- support: on regular contact the boundary values are the port values
    intro fixed x family regularContact farPorts
    have valueFirst : terminalFixedParameters tree d fixed x (terminalOfOriginalAtom tree first)
        ⟨_, fixedEndMem⟩ = (originalState tree d fixed x).1 (data.incidence.portEdge firstFixed) := by
      rw [terminalFixedParameters_eq_port_of_regular tree d fixed x family epsilon regularContact _ pf
        fixedEndMem, pfOrig]
      exact (hpath.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment family epsilon _
        regularContact qfSame).symm
    have valueOwn : terminalFixedParameters tree d fixed x (terminalOfOriginalAtom tree second)
        ⟨_, ownMem⟩ = (originalState tree d fixed x).1 (data.incidence.portEdge secondFixed) := by
      rw [terminalFixedParameters_eq_port_of_regular tree d fixed x family epsilon regularContact _ po
        ownMem, poOrig]
      exact (hpath.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment family epsilon _
        regularContact qoSame).symm
    refine ⟨fun same => ?_, ?_⟩
    · have equal := hpath.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment family epsilon _
        regularContact same
      rw [equal, dist_self] at farPorts
      exact absurd farPorts (not_lt.mpr thresholdNonneg)
    · rw [valueFirst, valueOwn]
      exact farPorts
  · -- the bound
    intro tau T hsmall window beta hbeta Cv speed speedCap firstFamily firstCenters secondFamily
      secondCenters radius fixed x farX
    obtain ⟨struct, farValue⟩ := farX
    exact section14_far_pair_tree_bound spine (terminalOfOriginalAtom tree first)
      (terminalOfOriginalAtom tree second) three two hd tau he hsmall window hbeta Cv speed speedCap
      _ star.1 fixedEndMem bondNotFixed legal _ _ copyMem ownMem distinct starSource firstFamily
      firstCenters secondFamily secondCenters radius fixed x _ (ownStable struct fixed x) farValue

/-! ## Node B5's statement -/

/-- **The far pair step of a tally spine, from F3** (`SidedSpineFixedPortsStatement`). -/
theorem tallyFarPair_of_fixedPorts (F3 : SidedSpineFixedPortsStatement) : TallyFarPairStatement := by
  intro data wf tally start peel noEmpty _ regular entry member shape first second firstFixed
    secondFixed atoms firstAt firstForm secondAt secondForm three two d hd epsilon he
  obtain ⟨nodupStep, finsetStep, _⟩ := stepAtoms_spec data.incidence (peel entry member)
  rw [atoms] at nodupStep finsetStep
  have different : first ≠ second := by
    have split := List.nodup_cons.mp nodupStep
    exact fun same => split.1 (by rw [same]; exact List.mem_singleton_self _)
  have pair : entry.2 = {first, second} := by
    rw [← finsetStep]
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
  have subset := tally.piece_subset entry member
  have firstIn : first ∈ entry.1 := subset (by rw [pair]; exact Finset.mem_insert_self _ _)
  have secondIn : second ∈ entry.1 :=
    subset (by rw [pair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have order := sidedSpineAtoms_sidedSpine_of_tally tally start peel wf
  have earlierOf : ∀ a ∈ entry.2,
      ((sidedSpineAtoms (sidedSpine_of_tally tally start peel wf).2).takeWhile (· ≠ a)).toFinset =
        (Finset.univ \ entry.1) ∪
          Section14FixedTopSpineLeafKinds.earlierAtoms (stepAtoms data.incidence entry.1 entry.2) a := by
    intro a inEntry
    rw [order, takeWhile_ne_eq_take_idxOf]
    exact Section14FixedTopSpineLeafKinds.tally_earlierAtoms_univ tally start peel member inEntry
  have earlierFirst : ((sidedSpineAtoms (sidedSpine_of_tally tally start peel wf).2).takeWhile
      (· ≠ first)).toFinset = Finset.univ \ entry.1 := by
    rw [earlierOf first (by rw [pair]; exact Finset.mem_insert_self _ _), atoms,
      Section14FixedTopSpineLeafKinds.earlierAtoms_cons_self, Finset.union_empty]
  have earlierSecond : ((sidedSpineAtoms (sidedSpine_of_tally tally start peel wf).2).takeWhile
      (· ≠ second)).toFinset = Finset.univ \ entry.1.erase first := by
    rw [earlierOf second
        (by rw [pair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
      atoms, Section14FixedTopSpineLeafKinds.earlierAtoms_pair_second different]
    ext b
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton,
      Finset.mem_erase, not_and]
    constructor
    · rintro (outside | same)
      · exact fun _ => outside
      · exact fun notFirst => absurd same notFirst
    · intro notIn
      by_cases same : b = first
      · exact Or.inr same
      · exact Or.inl (notIn same)
  have consecutive : (sidedSpineAtoms (sidedSpine_of_tally tally start peel wf).2).idxOf second =
      (sidedSpineAtoms (sidedSpine_of_tally tally start peel wf).2).idxOf first + 1 := by
    have nodup := (Section14FixedTopSpineOrderProof.sidedSpineOrder
      (sidedSpine_of_tally tally start peel wf).2 noEmpty
      (baseSmall_sidedSpine_of_tally tally start peel wf)).2.1
    obtain ⟨before, after, split⟩ := List.append_of_mem member
    apply idxOf_second_of_split (L₁ := tallyAtoms data.incidence before)
      (L₂ := tallyAtoms data.incidence after) nodup
    rw [order]
    unfold tallyAtoms
    simp only [split, List.flatMap_append, List.flatMap_cons, atoms, List.cons_append,
      List.nil_append]
  exact far_pair_core F3 (sidedSpine_of_tally tally start peel wf).2 noEmpty regular
    (baseSmall_sidedSpine_of_tally tally start peel wf) different firstIn secondIn earlierFirst
    earlierSecond consecutive (exists_sigma_port shape pair different)
    (Section14FixedTopSpineLeafKinds.thirtyThreeA_second_degreeIn wf.linePathWellFormed
      wf.parentAcyclic regular shape subset different pair).1
    firstAt firstForm secondAt secondForm three two hd epsilon he

/-- **The far pair step of a tally spine** (node B5's `TallyFarPairStatement`). -/
theorem tallyFarPair : TallyFarPairStatement :=
  tallyFarPair_of_fixedPorts sidedSpineFixedPorts

end

end Boltzmann.HardSphere

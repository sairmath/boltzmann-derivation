module

public import Boltzmann.Estimates.Prop1217ActualChoiceOneNormalPairShortening
public import Boltzmann.Estimates.Prop1217ActualChoiceOneNestedHeadReaders
public import Boltzmann.Estimates.Prop1217ActualChoiceOneWholeCutSourceIso
public import Boltzmann.Estimates.Prop1217ActualChoiceOneNestedHeadIsoReaders
public import Boltzmann.Estimates.Prop1217ActualChoiceOneNormalOTwoCurrentBudget
public import Boltzmann.Estimates.Prop1217ActualChoiceOneNormalCTwoTopCurrentSource

/-!
# Normal Choice1 tails on their genuine CURRENT sources

Remove the last real cut of the complete tally. A Two costs one; a Three
costs the displayed normal Three coefficient. A final 33A is expanded by
its actual defining orientation into Three then Two, and is eliminated
backwards as Two then Three. The induction decreases the CURRENT atom
count, including after that expansion.

The arbitrary retained head test is transported through the AE squares
of the two actual head readers. Every source and every clock-cap test is
the genuine current one, with all empty edges and signed clocks present.
The ancestry list records actual co-singleton free outputs, rather than
an atomic schedule or a static fixed cut spine.

The terminal source is the SAME final CURRENT two-atom molecule. Its
actual data/source isomorphism to the initial once-cut native head is
composed along the actual co-singleton ancestry, with the entire retained
reader identified pointwise with that isomorphism. Physical gain and
whole-Q loss absorption remain separate consumers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open ActualGeneralFreeFullness ActualNativeFreeSpine ActualNativeKeptFreeReadback
open ActualDeletedFreeCutEdges
open RawIncidence.OvSegment.GeneralCutPhaseReader
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputVolume
open scoped ENNReal

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- A produced normal-tail budget, ending on its actual CURRENT head.
The reader takes the complete all-edge real state, including empties and
signed clocks. The genuine ancestry and the numerical budget are outputs. -/
structure q1217ActualChoiceOneNormalTailResult
    (source : MoleculeData) (wf : source.WellFormed) (n n' : source.incidence.Atom)
    (d : ℕ) (epsilon : ℝ) (tau : PositiveLayerWidth) (L : ℝ) where
  terminal : MoleculeData
  terminalWF : terminal.WellFormed
  terminalRegular : terminal.incidence.IsRegular
  terminalFull : terminal.IsFull
  terminalNoTwo : terminal.incidence.NoTwoOvSegments
  terminalFirst : terminal.incidence.Atom
  terminalSecond : terminal.incidence.Atom
  terminalWhole : (Finset.univ : Finset terminal.incidence.Atom) = {terminalFirst, terminalSecond}
  terminalFortyFour : terminal.incidence.PieceIsFortyFour Finset.univ Finset.univ
  terminalCard : terminal.incidence.atomCount = 2
  terminalAtom : terminal.incidence.Atom ↪ source.incidence.Atom
  terminalFirstDecode : terminalAtom terminalFirst = n
  terminalSecondDecode : terminalAtom terminalSecond = n'
  ancestry : List {data : MoleculeData // data.WellFormed}
  ancestryHead : ancestry.head? = some ⟨source, wf⟩
  ancestryLast : ancestry.getLast? = some ⟨terminal, terminalWF⟩
  ancestryActual : ancestry.IsChain (fun before after =>
    ∃ site : before.val.incidence.Atom,
      after.val = generalCutOutputData before.val before.property (Finset.univ.erase site) true)
  paid : ℕ
  paidLe : paid ≤ source.incidence.atomCount
  terminalHeadIso : MoleculeDataIso terminal (generalCutOutputData source wf {n, n'} true)
  read : Definition73AllEdgeRealAssociatedVariables d terminal.incidence →
    Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData source wf {n, n'} true).incidence
  measurableRead : Measurable read
  readIsIso : read = terminalHeadIso.incidenceIso.definition73RealStateMeasurableEquiv d
  headAtomMap : (generalCutOutputData source wf {n, n'} true).incidence.Atom → terminal.incidence.Atom
  headAtomDecode : ∀ atom : (generalCutOutputData source wf {n, n'} true).incidence.Atom,
    terminalAtom (headAtomMap atom) = (generalCutOutputAtomEquiv source wf {n, n'} true atom).val
  readClock : ∀ (state : Definition73AllEdgeRealAssociatedVariables d terminal.incidence)
      (atom : (generalCutOutputData source wf {n, n'} true).incidence.Atom),
    (read state).2 atom = state.2 (headAtomMap atom)
  emptyMap : {edge : (generalCutOutputData source wf {n, n'} true).incidence.Edge //
      (generalCutOutputData source wf {n, n'} true).incidence.edgeForm edge = .emptyEnd} ≃
    {edge : terminal.incidence.Edge // terminal.incidence.edgeForm edge = .emptyEnd}
  terminalEmpty : {edge : terminal.incidence.Edge // terminal.incidence.edgeForm edge = .emptyEnd} ≃
    {edge : source.incidence.Edge // source.incidence.edgeForm edge = .emptyEnd}
  emptyDecode : ∀ edge : {edge : (generalCutOutputData source wf {n, n'} true).incidence.Edge //
      (generalCutOutputData source wf {n, n'} true).incidence.edgeForm edge = .emptyEnd},
    terminalEmpty (emptyMap edge) = freeCutEmptyOriginalEquiv source wf {n, n'} edge
  readEmpty : ∀ (state : Definition73AllEdgeRealAssociatedVariables d terminal.incidence)
      (edge : {edge : (generalCutOutputData source wf {n, n'} true).incidence.Edge //
        (generalCutOutputData source wf {n, n'} true).incidence.edgeForm edge = .emptyEnd}),
    (read state).1 edge.val = state.1 (emptyMap edge).val
  budget : ∀ W : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source wf {n, n'} true).incidence → ℝ≥0∞,
    Measurable W →
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.incidence epsilon) *
      (∫⁻ original, W (freeReader source wf {n, n'} d original) *
        q1217ActualClockCapUnit source d tau L original ∂actualSource source wf d epsilon) ≤
      (ENNReal.ofReal (2 * L) * ENNReal.ofReal (tau.1 : ℝ) *
        collisionSphereMeasure d Set.univ * volume (Metric.closedBall (0 : Velocity d) L)) ^ paid *
      (ENNReal.ofReal (definition73AssociatedEpsilonFactor d terminal.incidence epsilon) *
        (∫⁻ state, W (read state) * q1217ActualClockCapUnit terminal d tau L state
          ∂actualSource terminal terminalWF d epsilon))

private def normal_three_coefficient (d : ℕ) (tau : PositiveLayerWidth) (L : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * L) * ENNReal.ofReal (tau.1 : ℝ) *
    collisionSphereMeasure d Set.univ * volume (Metric.closedBall (0 : Velocity d) L)

private def normalized_current_integral
    (data : MoleculeData) (wf : data.WellFormed) (d : ℕ) (epsilon : ℝ)
    (tau : PositiveLayerWidth) (L : ℝ)
    (W : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
    (∫⁻ state, W state * q1217ActualClockCapUnit data d tau L state
      ∂actualSource data wf d epsilon)

private theorem current_singleton_atom_count
    (data : MoleculeData) (wf : data.WellFormed) (site : data.incidence.Atom) :
    (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.atomCount + 1 =
      data.incidence.atomCount := by
  let S : Finset data.incidence.Atom := Finset.univ.erase site
  let selected : {atom : data.incidence.Atom // decide (atom ∈ S) = true} ≃
      {atom : data.incidence.Atom // atom ∈ S} :=
    Equiv.subtypeEquivRight fun atom => decide_eq_true_iff
  have count := Fintype.card_congr
    ((generalCutOutputAtomEquiv data wf S true).trans selected)
  rw [Fintype.card_coe] at count
  have erased := Finset.card_erase_add_one (Finset.mem_univ site)
  rw [Finset.card_univ, ← count] at erased
  simpa only [Identity.card, S] using erased

private theorem head_record
    (data : MoleculeData) (T : data.incidence.proposition1217Tally)
    (n n' : data.incidence.Atom)
    (head : T.steps.head? = some (Finset.univ, {n, n'})) :
    T.steps = (Finset.univ, {n, n'}) :: T.steps.tail := by
  cases recorded : T.steps with
  | nil => simp only [recorded, List.head?_nil, reduceCtorEq] at head
  | cons first rest =>
      have equal : first = (Finset.univ, {n, n'}) := by
        simpa only [recorded, List.head?_cons, Option.some.injEq] using head
      simp only [List.tail_cons, equal]

private theorem head_inside_after_tail_singleton
    (data : MoleculeData) (T : data.incidence.proposition1217Tally)
    (n n' : data.incidence.Atom) (head : T.steps.head? = some (Finset.univ, {n, n'}))
    (S : Finset data.incidence.Atom) (site : data.incidence.Atom)
    (member : (S, {site}) ∈ T.steps.tail) :
    ({n, n'} : Finset data.incidence.Atom) ⊆ Finset.univ.erase site := by
  have apart := q1217_run_pairwise_disjoint T.toproposition1217Run
  rw [head_record data T n n' head] at apart
  have disjoint : Disjoint ({n, n'} : Finset data.incidence.Atom) {site} :=
    (List.pairwise_cons.mp apart).1 _ member
  intro atom belongs
  apply Finset.mem_erase.mpr
  refine ⟨?_, Finset.mem_univ _⟩
  intro equal
  exact (Finset.disjoint_left.mp disjoint belongs) (by rw [equal]; simp)

private theorem real_state_iso_trans {M N K : RawIncidence}
    (first : RawIncidenceIso M N) (second : RawIncidenceIso N K) (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    (first.trans second).definition73RealStateMeasurableEquiv d state =
      second.definition73RealStateMeasurableEquiv d (first.definition73RealStateMeasurableEquiv d state) := by
  apply Prod.ext
  · funext edge
    obtain ⟨original, rfl⟩ := (first.edgeEquiv.trans second.edgeEquiv).surjective edge
    exact ((first.trans second).definition73RealStateMeasurableEquiv_phase state original).trans
      ((second.definition73RealStateMeasurableEquiv_phase
        (first.definition73RealStateMeasurableEquiv d state) (first.edgeEquiv original)).trans
          (first.definition73RealStateMeasurableEquiv_phase state original)).symm
  · funext atom
    obtain ⟨original, rfl⟩ := (first.atomEquiv.trans second.atomEquiv).surjective atom
    exact ((first.trans second).definition73RealStateMeasurableEquiv_time state original).trans
      ((second.definition73RealStateMeasurableEquiv_time
        (first.definition73RealStateMeasurableEquiv d state) (first.atomEquiv original)).trans
          (first.definition73RealStateMeasurableEquiv_time state original)).symm

private theorem real_state_iso_symm {M N : RawIncidence}
    (iso : RawIncidenceIso M N) (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d N) :
    iso.symm.definition73RealStateMeasurableEquiv d state =
      (iso.definition73RealStateMeasurableEquiv d).symm state := by
  apply (iso.definition73RealStateMeasurableEquiv d).injective
  rw [MeasurableEquiv.apply_symm_apply]
  have same := real_state_iso_trans iso.symm iso d state
  rw [RawIncidenceIso.symm_trans] at same
  have identity : (RawIncidenceIso.refl N).definition73RealStateMeasurableEquiv d state = state := by
    apply Prod.ext
    · funext edge
      exact (RawIncidenceIso.refl N).definition73RealStateMeasurableEquiv_phase state edge
    · funext atom
      exact (RawIncidenceIso.refl N).definition73RealStateMeasurableEquiv_time state atom
  exact same.symm.trans identity

private theorem head_pair_different (M : RawIncidence) (n n' : M.Atom)
    (shape : M.PieceIsFortyFour Finset.univ {n, n'}) : n ≠ n' := by
  obtain ⟨x, y, different, carrier, _bond, _dx, _dy⟩ := shape
  have cardinal : ({n, n'} : Finset M.Atom).card = 2 := by
    rw [carrier]
    exact Finset.card_pair different
  intro same
  simp only [same, Finset.insert_eq_of_mem (Finset.mem_singleton_self _),
    Finset.card_singleton] at cardinal
  omega

private theorem nested_head_square
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (site n n' : data.incidence.Atom) (different : n ≠ n')
    (inside : ({n, n'} : Finset data.incidence.Atom) ⊆ Finset.univ.erase site) (d : ℕ) :
    let current := generalCutOutputData data wf (Finset.univ.erase site) true
    let currentWF := generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true
    let H := q1217ActualChoiceOneShortenedAtoms data wf site {n, n'}
    let oldHead := generalCutOutputData data wf {n, n'} true
    let nextHead := generalCutOutputData current currentWF H true
    ∃ atomMap : oldHead.incidence.Atom → nextHead.incidence.Atom,
      ∃ emptyMap : {edge : oldHead.incidence.Edge // oldHead.incidence.edgeForm edge = .emptyEnd} ≃
          {edge : nextHead.incidence.Edge // nextHead.incidence.edgeForm edge = .emptyEnd},
      ∃ currentRead : Definition73AllEdgeRealAssociatedVariables d current.incidence →
        Definition73AllEdgeRealAssociatedVariables d oldHead.incidence,
      ∃ nextRead : Definition73AllEdgeRealAssociatedVariables d nextHead.incidence →
          Definition73AllEdgeRealAssociatedVariables d oldHead.incidence,
        Measurable currentRead ∧ Measurable nextRead ∧
        (∀ atom : oldHead.incidence.Atom,
          (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true
            (generalCutOutputAtomEquiv current currentWF H true (atomMap atom)).val).val =
            (generalCutOutputAtomEquiv data wf {n, n'} true atom).val) ∧
        (∀ (state : Definition73AllEdgeRealAssociatedVariables d nextHead.incidence)
          (atom : oldHead.incidence.Atom), (nextRead state).2 atom = state.2 (atomMap atom)) ∧
        (∀ (state : Definition73AllEdgeRealAssociatedVariables d nextHead.incidence)
          (edge : {edge : oldHead.incidence.Edge // oldHead.incidence.edgeForm edge = .emptyEnd}),
          (nextRead state).1 edge.val = state.1 (emptyMap edge).val) ∧
        (∀ edge : {edge : oldHead.incidence.Edge // oldHead.incidence.edgeForm edge = .emptyEnd},
          freeCutEmptyOriginalEquiv data wf (Finset.univ.erase site)
            (freeCutEmptyOriginalEquiv current currentWF H (emptyMap edge)) =
              freeCutEmptyOriginalEquiv data wf {n, n'} edge) ∧
        (∀ epsilon : ℝ, ∀ᵐ original ∂actualSource data wf d epsilon,
          currentRead (freeReader data wf (Finset.univ.erase site) d original) =
            freeReader data wf {n, n'} d original) ∧
        (∀ epsilon : ℝ, ∀ᵐ state ∂actualSource current currentWF d epsilon,
          nextRead (freeReader current currentWF H d state) = currentRead state) ∧
        nextRead = ((q1217ActualChoiceOneNestedHeadDataIso data wf regular site n n'
          different inside).incidenceIso.definition73RealStateMeasurableEquiv d).symm := by
  exact q1217_actual_choice_one_nested_head_iso_readers data wf regular site n n' different inside d

private theorem normal_two_budget
    (data : MoleculeData) (wf : data.WellFormed) (site : data.incidence.Atom)
    (full : data.IsFull)
    (shape : (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.PieceIsTwo
      Finset.univ Finset.univ)
    {d : ℕ} (dimension : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (L : ℝ)
    (W : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf (Finset.univ.erase site) true).incidence → ℝ≥0∞)
    (measurableW : Measurable W) :
    normalized_current_integral data wf d epsilon tau L
      (W ∘ freeReader data wf (Finset.univ.erase site) d) ≤
      normalized_current_integral
        (generalCutOutputData data wf (Finset.univ.erase site) true)
        (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true)
        d epsilon tau L W := by
  cases kind : data.incidence.atomKind site with
  | O =>
      exact q1217_actual_normal_o_two_current_retained_head_budget
        data wf site full kind shape positive tau L W measurableW
  | C =>
      obtain ⟨_lineEquiv, _lines, side, _schedule, bonds, _last, _first⟩ :=
        q1217_actual_normal_c_two_current_line_geometry data wf site full kind shape
      cases side with
      | bottom =>
          exact q1217_actual_normal_c_two_bottom_current_retained_head_budget
            data wf site full kind shape (fun port owner bond => (bonds port owner).mp bond)
            dimension positive tau L W measurableW
      | top =>
          exact q1217_actual_normal_c_two_top_current_retained_head_budget
            data wf site full kind shape (fun port owner bond => (bonds port owner).mp bond)
            dimension positive tau L W measurableW

private theorem shortened_head_and_normal
    (data : MoleculeData) (wf : data.WellFormed) (site n n' : data.incidence.Atom)
    (T : data.incidence.proposition1217Tally)
    (head : T.steps.head? = some (Finset.univ, {n, n'}))
    (headShape : data.incidence.PieceIsFortyFour Finset.univ {n, n'})
    (normal : ∀ sa ∈ T.steps.tail, data.incidence.PieceIsTwo sa.1 sa.2 ∨
      data.incidence.PieceIsThree sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2)
    (S : Finset data.incidence.Atom) (member : (S, {site}) ∈ T.steps.tail)
    (short : (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.proposition1217Tally)
    (steps : short.steps = T.steps.dropLast.map (fun sa =>
      (q1217ActualChoiceOneShortenedAtoms data wf site sa.1,
        q1217ActualChoiceOneShortenedAtoms data wf site sa.2)))
    (four : short.fourCount = 0)
    (shapes : ∀ sa ∈ T.steps.dropLast,
      ((data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
          data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2) →
        (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.PieceIsTwo
            (q1217ActualChoiceOneShortenedAtoms data wf site sa.1)
            (q1217ActualChoiceOneShortenedAtoms data wf site sa.2) ∨
          (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.PieceIsThree
            (q1217ActualChoiceOneShortenedAtoms data wf site sa.1)
            (q1217ActualChoiceOneShortenedAtoms data wf site sa.2) ∨
          (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.PieceIsFour
            (q1217ActualChoiceOneShortenedAtoms data wf site sa.1)
            (q1217ActualChoiceOneShortenedAtoms data wf site sa.2) ∨
          (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.PieceIsThirtyThreeA
            (q1217ActualChoiceOneShortenedAtoms data wf site sa.1)
            (q1217ActualChoiceOneShortenedAtoms data wf site sa.2)) ∧
        (data.incidence.PieceIsFortyFour sa.1 sa.2 →
          (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.PieceIsFortyFour
            (q1217ActualChoiceOneShortenedAtoms data wf site sa.1)
            (q1217ActualChoiceOneShortenedAtoms data wf site sa.2))) :
    let F := generalCutOutputData data wf (Finset.univ.erase site) true
    let lift := q1217ActualChoiceOneShortenedAtoms data wf site
    ∃ m m' : F.incidence.Atom,
      (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true m).val = n ∧
      (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true m').val = n' ∧
      lift {n, n'} = {m, m'} ∧ short.steps.head? = some (Finset.univ, {m, m'}) ∧
      F.incidence.PieceIsFortyFour Finset.univ {m, m'} ∧
      ∀ sa ∈ short.steps.tail, F.incidence.PieceIsTwo sa.1 sa.2 ∨
        F.incidence.PieceIsThree sa.1 sa.2 ∨ F.incidence.PieceIsThirtyThreeA sa.1 sa.2 := by
  intro F lift
  have inside := head_inside_after_tail_singleton data T n n' head S site member
  let atoms := generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true
  let m := atoms.symm ⟨n, decide_eq_true (inside (by simp))⟩
  let m' := atoms.symm ⟨n', decide_eq_true (inside (by simp))⟩
  have first : (atoms m).val = n := congrArg Subtype.val (atoms.apply_symm_apply _)
  have second : (atoms m').val = n' := congrArg Subtype.val (atoms.apply_symm_apply _)
  have headPair : lift {n, n'} = {m, m'} := by
    ext atom
    have decoded (other : F.incidence.Atom) : (atoms atom).val = (atoms other).val ↔ atom = other :=
      ⟨fun equal => atoms.injective (Subtype.ext equal), fun equal => congrArg (fun a => (atoms a).val) equal⟩
    simp only [lift, q1217ActualChoiceOneShortenedAtoms, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    rw [← first, ← second, decoded m, decoded m']
  have whole : lift Finset.univ = Finset.univ := by
    ext atom
    simp [lift, q1217ActualChoiceOneShortenedAtoms]
  have nonempty : T.steps.tail ≠ [] := by
    intro empty
    rw [empty] at member
    exact List.not_mem_nil member
  have prefixSteps : T.steps.dropLast = (Finset.univ, {n, n'}) :: T.steps.tail.dropLast := by
    rw [head_record data T n n' head, List.dropLast_cons_of_ne_nil nonempty, List.tail_cons]
  have prefixHead : (Finset.univ, {n, n'}) ∈ T.steps.dropLast := by rw [prefixSteps]; simp
  have nativeHead := (shapes _ prefixHead).2 headShape
  change F.incidence.PieceIsFortyFour (lift Finset.univ) (lift {n, n'}) at nativeHead
  rw [whole, headPair] at nativeHead
  refine ⟨m, m', first, second, headPair, ?_, nativeHead, ?_⟩
  · rw [steps, prefixSteps, List.map_cons, List.head?_cons]
    change some (lift Finset.univ, lift {n, n'}) = some (Finset.univ, {m, m'})
    rw [whole, headPair]
  · intro sa belongs
    rw [steps, prefixSteps, List.map_cons, List.tail_cons] at belongs
    obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp belongs
    have prefixMember : old ∈ T.steps.dropLast := by rw [prefixSteps]; exact List.mem_cons_of_mem _ oldMember
    have oldNormal := normal old (List.mem_of_mem_dropLast oldMember)
    have input : data.incidence.PieceIsTwo old.1 old.2 ∨ data.incidence.PieceIsThree old.1 old.2 ∨
        data.incidence.PieceIsFour old.1 old.2 ∨ data.incidence.PieceIsThirtyThreeA old.1 old.2 := by
      rcases oldNormal with two | three | pair
      · exact Or.inl two
      · exact Or.inr (Or.inl three)
      · exact Or.inr (Or.inr (Or.inr pair))
    rcases (shapes old prefixMember).1 input with two | three | bad | pair
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · have inAll : (lift old.1, lift old.2) ∈ short.steps := by
        rw [steps]; exact List.mem_map.mpr ⟨old, prefixMember, rfl⟩
      exact ((List.countP_eq_zero.mp four _ inAll) (decide_eq_true bad)).elim
    · exact Or.inr (Or.inr pair)

private theorem prepend_current_result
    (data : MoleculeData) (wf : data.WellFormed) (site n n' : data.incidence.Atom)
    {d : ℕ} {epsilon : ℝ} (tau : PositiveLayerWidth) (L : ℝ)
    (m m' : (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.Atom)
    (mDecode : (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true m).val = n)
    (m'Decode : (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true m').val = n')
    (atomMap : (generalCutOutputData data wf {n, n'} true).incidence.Atom →
      (generalCutOutputData (generalCutOutputData data wf (Finset.univ.erase site) true)
        (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true) {m, m'} true).incidence.Atom)
    (emptyMap : {edge : (generalCutOutputData data wf {n, n'} true).incidence.Edge //
        (generalCutOutputData data wf {n, n'} true).incidence.edgeForm edge = .emptyEnd} ≃
      {edge : (generalCutOutputData (generalCutOutputData data wf (Finset.univ.erase site) true)
          (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true) {m, m'} true).incidence.Edge //
        (generalCutOutputData (generalCutOutputData data wf (Finset.univ.erase site) true)
          (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true) {m, m'} true).incidence.edgeForm
          edge = .emptyEnd})
    (currentRead : Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wf (Finset.univ.erase site) true).incidence →
      Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf {n, n'} true).incidence)
    (nextRead : Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData (generalCutOutputData data wf (Finset.univ.erase site) true)
          (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true) {m, m'} true).incidence →
      Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf {n, n'} true).incidence)
    (measurableNext : Measurable nextRead)
    (nextAtomDecode : ∀ atom : (generalCutOutputData data wf {n, n'} true).incidence.Atom,
      (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true
        (generalCutOutputAtomEquiv (generalCutOutputData data wf (Finset.univ.erase site) true)
          (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true) {m, m'} true
          (atomMap atom)).val).val = (generalCutOutputAtomEquiv data wf {n, n'} true atom).val)
    (nextClock : ∀ (state : Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData (generalCutOutputData data wf (Finset.univ.erase site) true)
          (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true) {m, m'} true).incidence)
      (atom : (generalCutOutputData data wf {n, n'} true).incidence.Atom),
      (nextRead state).2 atom = state.2 (atomMap atom))
    (nextEmpty : ∀ (state : Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData (generalCutOutputData data wf (Finset.univ.erase site) true)
          (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true) {m, m'} true).incidence)
      (edge : {edge : (generalCutOutputData data wf {n, n'} true).incidence.Edge //
        (generalCutOutputData data wf {n, n'} true).incidence.edgeForm edge = .emptyEnd}),
      (nextRead state).1 edge.val = state.1 (emptyMap edge).val)
    (nextEmptyDecode : ∀ edge : {edge : (generalCutOutputData data wf {n, n'} true).incidence.Edge //
        (generalCutOutputData data wf {n, n'} true).incidence.edgeForm edge = .emptyEnd},
      freeCutEmptyOriginalEquiv data wf (Finset.univ.erase site)
        (freeCutEmptyOriginalEquiv (generalCutOutputData data wf (Finset.univ.erase site) true)
          (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true) {m, m'}
          (emptyMap edge)) = freeCutEmptyOriginalEquiv data wf {n, n'} edge)
    (square : ∀ᵐ state ∂actualSource
        (generalCutOutputData data wf (Finset.univ.erase site) true)
        (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true) d epsilon,
      nextRead (freeReader (generalCutOutputData data wf (Finset.univ.erase site) true)
        (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true) {m, m'} d state) =
        currentRead state)
    (stepIso : MoleculeDataIso (generalCutOutputData data wf {n, n'} true)
      (generalCutOutputData (generalCutOutputData data wf (Finset.univ.erase site) true)
        (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true) {m, m'} true))
    (readIso : nextRead = (stepIso.incidenceIso.definition73RealStateMeasurableEquiv d).symm)
    (charge : ℕ) (chargeLe : charge ≤ 1)
    (step : ∀ W : Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wf {n, n'} true).incidence → ℝ≥0∞,
      Measurable W →
      normalized_current_integral data wf d epsilon tau L (W ∘ freeReader data wf {n, n'} d) ≤
        normal_three_coefficient d tau L ^ charge *
          normalized_current_integral
            (generalCutOutputData data wf (Finset.univ.erase site) true)
            (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true)
            d epsilon tau L (W ∘ currentRead))
    (next : q1217ActualChoiceOneNormalTailResult
      (generalCutOutputData data wf (Finset.univ.erase site) true)
      (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true)
      m m' d epsilon tau L) :
    Nonempty (q1217ActualChoiceOneNormalTailResult data wf n n' d epsilon tau L) := by
  have nextNonempty : next.ancestry ≠ [] := by
    intro empty
    have present := next.ancestryHead
    rw [empty] at present
    simp only [List.head?_nil, reduceCtorEq] at present
  let atoms := generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true
  let decoded : (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.Atom ↪
      data.incidence.Atom := ⟨fun atom => (atoms atom).val,
        fun _ _ equal => atoms.injective (Subtype.ext equal)⟩
  refine ⟨{
    terminal := next.terminal
    terminalWF := next.terminalWF
    terminalRegular := next.terminalRegular
    terminalFull := next.terminalFull
    terminalNoTwo := next.terminalNoTwo
    terminalFirst := next.terminalFirst
    terminalSecond := next.terminalSecond
    terminalWhole := next.terminalWhole
    terminalFortyFour := next.terminalFortyFour
    terminalCard := next.terminalCard
    terminalAtom := next.terminalAtom.trans decoded
    terminalFirstDecode := by change (atoms (next.terminalAtom next.terminalFirst)).val = n; rw [next.terminalFirstDecode]; exact mDecode
    terminalSecondDecode := by change (atoms (next.terminalAtom next.terminalSecond)).val = n'; rw [next.terminalSecondDecode]; exact m'Decode
    ancestry := ⟨data, wf⟩ :: next.ancestry
    ancestryHead := rfl
    ancestryLast := by rw [List.getLast?_cons_of_ne_nil nextNonempty]; exact next.ancestryLast
    ancestryActual := List.isChain_cons.mpr ⟨?_, next.ancestryActual⟩
    paid := charge + next.paid
    paidLe := by have count := current_singleton_atom_count data wf site; have bound := next.paidLe; omega
    terminalHeadIso := next.terminalHeadIso.trans stepIso.symm
    read := nextRead ∘ next.read
    measurableRead := measurableNext.comp next.measurableRead
    readIsIso := by
      funext state
      change nextRead (next.read state) =
        (next.terminalHeadIso.incidenceIso.trans stepIso.incidenceIso.symm).definition73RealStateMeasurableEquiv d state
      rw [readIso, next.readIsIso]
      exact (real_state_iso_symm stepIso.incidenceIso d _).symm.trans
        (real_state_iso_trans next.terminalHeadIso.incidenceIso stepIso.incidenceIso.symm d state).symm
    headAtomMap := next.headAtomMap ∘ atomMap
    headAtomDecode := by
      intro atom
      change (atoms (next.terminalAtom (next.headAtomMap (atomMap atom)))).val = _
      rw [next.headAtomDecode]
      exact nextAtomDecode atom
    readClock := by intro state atom; change (nextRead (next.read state)).2 atom = _; rw [nextClock, next.readClock]; rfl
    emptyMap := emptyMap.trans next.emptyMap
    terminalEmpty := next.terminalEmpty.trans (freeCutEmptyOriginalEquiv data wf (Finset.univ.erase site))
    emptyDecode := by
      intro edge
      change freeCutEmptyOriginalEquiv data wf (Finset.univ.erase site)
        (next.terminalEmpty (next.emptyMap (emptyMap edge))) = _
      rw [next.emptyDecode]
      exact nextEmptyDecode edge
    readEmpty := by intro state edge; change (nextRead (next.read state)).1 edge.val = _; rw [nextEmpty, next.readEmpty]; rfl
    budget := ?_ }⟩
  · intro first belongs
    have equal : first =
        ⟨generalCutOutputData data wf (Finset.univ.erase site) true,
          generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true⟩ := by
      rw [next.ancestryHead] at belongs
      exact (Option.mem_some_iff.mp belongs).symm
    subst first
    exact ⟨site, rfl⟩
  · intro W measurableW
    have same : normalized_current_integral
        (generalCutOutputData data wf (Finset.univ.erase site) true)
        (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true)
        d epsilon tau L (W ∘ currentRead) =
      normalized_current_integral
        (generalCutOutputData data wf (Finset.univ.erase site) true)
        (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true)
        d epsilon tau L
        ((W ∘ nextRead) ∘ freeReader
          (generalCutOutputData data wf (Finset.univ.erase site) true)
          (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true) {m, m'} d) := by
      unfold normalized_current_integral
      congr 1
      apply lintegral_congr_ae
      filter_upwards [square] with state read
      simp only [Function.comp_apply, read]
    have later := next.budget (W ∘ nextRead) (measurableW.comp measurableNext)
    change normalized_current_integral
        (generalCutOutputData data wf (Finset.univ.erase site) true)
        (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true) d epsilon tau L
        ((W ∘ nextRead) ∘ freeReader
          (generalCutOutputData data wf (Finset.univ.erase site) true)
          (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true) {m, m'} d) ≤
      normal_three_coefficient d tau L ^ next.paid *
        normalized_current_integral next.terminal next.terminalWF d epsilon tau L
          ((W ∘ nextRead) ∘ next.read) at later
    change normalized_current_integral data wf d epsilon tau L
        (W ∘ freeReader data wf {n, n'} d) ≤
      normal_three_coefficient d tau L ^ (charge + next.paid) *
        normalized_current_integral next.terminal next.terminalWF d epsilon tau L
          (W ∘ (nextRead ∘ next.read))
    calc
      _ ≤ normal_three_coefficient d tau L ^ charge *
          normalized_current_integral
            (generalCutOutputData data wf (Finset.univ.erase site) true)
            (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true)
            d epsilon tau L (W ∘ currentRead) := step W measurableW
      _ = normal_three_coefficient d tau L ^ charge *
          normalized_current_integral
            (generalCutOutputData data wf (Finset.univ.erase site) true)
            (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true) d epsilon tau L
            ((W ∘ nextRead) ∘ freeReader
              (generalCutOutputData data wf (Finset.univ.erase site) true)
              (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true) {m, m'} d) :=
        congrArg (fun value => normal_three_coefficient d tau L ^ charge * value) same
      _ ≤ normal_three_coefficient d tau L ^ charge *
          (normal_three_coefficient d tau L ^ next.paid *
            normalized_current_integral next.terminal next.terminalWF d epsilon tau L
              ((W ∘ nextRead) ∘ next.read)) := mul_le_mul_right later _
      _ = _ := by rw [pow_add, mul_assoc]; rfl

private theorem whole_head_result
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (full : data.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
    (T : data.incidence.proposition1217Tally) (n n' : data.incidence.Atom)
    (head : T.steps.head? = some (Finset.univ, {n, n'}))
    (headShape : data.incidence.PieceIsFortyFour Finset.univ {n, n'})
    (tailEmpty : T.steps.tail = []) (d : ℕ) (epsilon : ℝ) (tau : PositiveLayerWidth) (L : ℝ) :
    Nonempty (q1217ActualChoiceOneNormalTailResult data wf n n' d epsilon tau L) := by
  have start : T.start = Finset.univ := (T.head _ head).symm
  have recorded : T.steps = [(Finset.univ, {n, n'})] := by
    rw [head_record data T n n' head, tailEmpty]
  have whole : (Finset.univ : Finset data.incidence.Atom) = {n, n'} := by
    have empty := T.complete
    rw [start, recorded] at empty
    change (Finset.univ : Finset data.incidence.Atom) \ {n, n'} = ∅ at empty
    exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp empty) (Finset.subset_univ _)
  have terminalShape : data.incidence.PieceIsFortyFour Finset.univ Finset.univ := by
    rwa [← whole] at headShape
  have cardinal : data.incidence.atomCount = 2 := by
    obtain ⟨x, y, different, carrier, _bond, _dx, _dy⟩ := terminalShape
    have count := congrArg Finset.card carrier
    simpa only [Finset.card_univ, Finset.card_pair different, Identity.card] using count
  have wholeChart (A : Finset data.incidence.Atom)
      (equal : (Finset.univ : Finset data.incidence.Atom) = A) :
      ∃ iso : MoleculeDataIso data (generalCutOutputData data wf A true),
        freeReader data wf A d = iso.incidenceIso.definition73RealStateMeasurableEquiv d := by
    subst A
    refine ⟨(q1217ActualWholeSelectionOriginalIso data wf).symm, ?_⟩
    funext state
    exact (q1217_actual_whole_selection_original_iso_free_reader data wf d state).trans
      (real_state_iso_symm (q1217ActualWholeSelectionOriginalIso data wf).incidenceIso d state).symm
  obtain ⟨terminalHeadIso, terminalRead⟩ := wholeChart {n, n'} whole
  refine ⟨{
    terminal := data
    terminalWF := wf
    terminalRegular := regular
    terminalFull := full
    terminalNoTwo := noTwo
    terminalFirst := n
    terminalSecond := n'
    terminalWhole := whole
    terminalFortyFour := terminalShape
    terminalCard := cardinal
    terminalAtom := Function.Embedding.refl _
    terminalFirstDecode := rfl
    terminalSecondDecode := rfl
    ancestry := [⟨data, wf⟩]
    ancestryHead := rfl
    ancestryLast := rfl
    ancestryActual := by simp
    paid := 0
    paidLe := Nat.zero_le _
    terminalHeadIso := terminalHeadIso
    read := freeReader data wf {n, n'} d
    measurableRead := measurable_freeReader data wf {n, n'} d
    readIsIso := terminalRead
    headAtomMap := fun atom => (generalCutOutputAtomEquiv data wf {n, n'} true atom).val
    headAtomDecode := by intro atom; rfl
    readClock := by intro state atom; rfl
    emptyMap := freeCutEmptyOriginalEquiv data wf {n, n'}
    terminalEmpty := Equiv.refl _
    emptyDecode := by intro edge; rfl
    readEmpty := ?_
    budget := by intro W _measurableW; simp only [pow_zero, one_mul]; exact le_refl _ }⟩
  intro state edge
  let star : Definition73StarEdge (generalCutOutputData data wf {n, n'} true).incidence :=
    ⟨edge.val, (RawIncidence.mem_starEdges _ _).mpr (Or.inr (Or.inr edge.property))⟩
  change generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic {n, n'} d state.1
      (generalCutOutputStarSumEquiv data wf {n, n'} (Sum.inl star)).val =
    state.1 (generalCutOutputOriginalStarSumEquiv data wf {n, n'} (Sum.inl star)).val
  exact generalCutPhaseReader_star wf.linePathWellFormed wf.parentAcyclic {n, n'} d state.1 _

private theorem finish_shortened_tally
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (T : data.incidence.proposition1217Tally) (n n' : data.incidence.Atom)
    (head : T.steps.head? = some (Finset.univ, {n, n'}))
    (headShape : data.incidence.PieceIsFortyFour Finset.univ {n, n'})
    (normal : ∀ sa ∈ T.steps.tail, data.incidence.PieceIsTwo sa.1 sa.2 ∨
      data.incidence.PieceIsThree sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2)
    (S : Finset data.incidence.Atom) (site : data.incidence.Atom)
    (member : (S, {site}) ∈ T.steps.tail)
    (short : (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.proposition1217Tally)
    (steps : short.steps = T.steps.dropLast.map (fun sa =>
      (q1217ActualChoiceOneShortenedAtoms data wf site sa.1,
        q1217ActualChoiceOneShortenedAtoms data wf site sa.2)))
    (four : short.fourCount = 0)
    (shapes : ∀ sa ∈ T.steps.dropLast,
      ((data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
          data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2) →
        (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.PieceIsTwo
            (q1217ActualChoiceOneShortenedAtoms data wf site sa.1)
            (q1217ActualChoiceOneShortenedAtoms data wf site sa.2) ∨
          (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.PieceIsThree
            (q1217ActualChoiceOneShortenedAtoms data wf site sa.1)
            (q1217ActualChoiceOneShortenedAtoms data wf site sa.2) ∨
          (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.PieceIsFour
            (q1217ActualChoiceOneShortenedAtoms data wf site sa.1)
            (q1217ActualChoiceOneShortenedAtoms data wf site sa.2) ∨
          (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.PieceIsThirtyThreeA
            (q1217ActualChoiceOneShortenedAtoms data wf site sa.1)
            (q1217ActualChoiceOneShortenedAtoms data wf site sa.2)) ∧
        (data.incidence.PieceIsFortyFour sa.1 sa.2 →
          (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.PieceIsFortyFour
            (q1217ActualChoiceOneShortenedAtoms data wf site sa.1)
            (q1217ActualChoiceOneShortenedAtoms data wf site sa.2)))
    {d : ℕ} {epsilon : ℝ} (tau : PositiveLayerWidth) (L : ℝ)
    (charge : ℕ) (chargeLe : charge ≤ 1)
    (oneStep : ∀ W : Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wf (Finset.univ.erase site) true).incidence → ℝ≥0∞,
      Measurable W →
      normalized_current_integral data wf d epsilon tau L
        (W ∘ freeReader data wf (Finset.univ.erase site) d) ≤
        normal_three_coefficient d tau L ^ charge *
          normalized_current_integral
            (generalCutOutputData data wf (Finset.univ.erase site) true)
            (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true)
            d epsilon tau L W)
    (recursive : ∀ m m' : (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.Atom,
      short.steps.head? = some (Finset.univ, {m, m'}) →
      (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.PieceIsFortyFour
        Finset.univ {m, m'} →
      (∀ sa ∈ short.steps.tail,
        (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.PieceIsTwo sa.1 sa.2 ∨
          (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.PieceIsThree sa.1 sa.2 ∨
          (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.PieceIsThirtyThreeA sa.1 sa.2) →
      Nonempty (q1217ActualChoiceOneNormalTailResult
        (generalCutOutputData data wf (Finset.univ.erase site) true)
        (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true)
        m m' d epsilon tau L)) :
    Nonempty (q1217ActualChoiceOneNormalTailResult data wf n n' d epsilon tau L) := by
  obtain ⟨m, m', mDecode, m'Decode, headPair, nextHead, nextShape, nextNormal⟩ :=
    shortened_head_and_normal data wf site n n' T head headShape normal S member short steps four shapes
  obtain ⟨next⟩ := recursive m m' nextHead nextShape nextNormal
  have inside := head_inside_after_tail_singleton data T n n' head S site member
  have different := head_pair_different data.incidence n n' headShape
  let current := generalCutOutputData data wf (Finset.univ.erase site) true
  let currentWF := generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true
  let oldHead := generalCutOutputData data wf {n, n'} true
  have charts (H : Finset current.incidence.Atom)
      (equal : q1217ActualChoiceOneShortenedAtoms data wf site {n, n'} = H) :
      let nextHead := generalCutOutputData current currentWF H true
      ∃ pairIso : MoleculeDataIso oldHead nextHead,
        ∃ atomMap : oldHead.incidence.Atom → nextHead.incidence.Atom,
        ∃ emptyMap : {edge : oldHead.incidence.Edge // oldHead.incidence.edgeForm edge = .emptyEnd} ≃
            {edge : nextHead.incidence.Edge // nextHead.incidence.edgeForm edge = .emptyEnd},
        ∃ currentRead : Definition73AllEdgeRealAssociatedVariables d current.incidence →
          Definition73AllEdgeRealAssociatedVariables d oldHead.incidence,
        ∃ nextRead : Definition73AllEdgeRealAssociatedVariables d nextHead.incidence →
            Definition73AllEdgeRealAssociatedVariables d oldHead.incidence,
          Measurable currentRead ∧ Measurable nextRead ∧
          (∀ atom : oldHead.incidence.Atom,
            (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true
              (generalCutOutputAtomEquiv current currentWF H true (atomMap atom)).val).val =
              (generalCutOutputAtomEquiv data wf {n, n'} true atom).val) ∧
          (∀ (state : Definition73AllEdgeRealAssociatedVariables d nextHead.incidence)
            (atom : oldHead.incidence.Atom), (nextRead state).2 atom = state.2 (atomMap atom)) ∧
          (∀ (state : Definition73AllEdgeRealAssociatedVariables d nextHead.incidence)
            (edge : {edge : oldHead.incidence.Edge // oldHead.incidence.edgeForm edge = .emptyEnd}),
            (nextRead state).1 edge.val = state.1 (emptyMap edge).val) ∧
          (∀ edge : {edge : oldHead.incidence.Edge // oldHead.incidence.edgeForm edge = .emptyEnd},
            freeCutEmptyOriginalEquiv data wf (Finset.univ.erase site)
              (freeCutEmptyOriginalEquiv current currentWF H (emptyMap edge)) =
                freeCutEmptyOriginalEquiv data wf {n, n'} edge) ∧
          (∀ epsilon : ℝ, ∀ᵐ original ∂actualSource data wf d epsilon,
            currentRead (freeReader data wf (Finset.univ.erase site) d original) =
              freeReader data wf {n, n'} d original) ∧
          (∀ epsilon : ℝ, ∀ᵐ state ∂actualSource current currentWF d epsilon,
            nextRead (freeReader current currentWF H d state) = currentRead state) ∧
          nextRead = (pairIso.incidenceIso.definition73RealStateMeasurableEquiv d).symm := by
    intro nextHead
    subst H
    exact ⟨q1217ActualChoiceOneNestedHeadDataIso data wf regular site n n' different inside,
      nested_head_square data wf regular site n n' different inside d⟩
  obtain ⟨pairIso, atomMap, emptyMap, currentRead, nextRead, measurableCurrent, measurableNext,
    nextAtomDecode, nextClock, nextEmpty, nextEmptyDecode, originalSquare, currentSquare, readIso⟩ :=
    charts {m, m'} headPair
  apply prepend_current_result data wf site n n' tau L m m' mDecode m'Decode atomMap emptyMap currentRead nextRead
    measurableNext nextAtomDecode nextClock nextEmpty nextEmptyDecode (currentSquare epsilon) pairIso
    readIso charge chargeLe _ next
  intro W measurableW
  have inherited := oneStep (W ∘ currentRead) (measurableW.comp measurableCurrent)
  have same : normalized_current_integral data wf d epsilon tau L
      ((W ∘ currentRead) ∘ freeReader data wf (Finset.univ.erase site) d) =
      normalized_current_integral data wf d epsilon tau L (W ∘ freeReader data wf {n, n'} d) := by
    unfold normalized_current_integral
    congr 1
    apply lintegral_congr_ae
    filter_upwards [originalSquare epsilon] with original read
    simp only [Function.comp_apply, read]
  rw [same] at inherited
  exact inherited

private theorem normal_tail_by_atom_count (bound : ℕ) :
    ∀ (data : MoleculeData) (wf : data.WellFormed), data.incidence.atomCount = bound →
      data.incidence.IsRegular → data.IsFull → data.incidence.NoTwoOvSegments →
      ∀ (T : data.incidence.proposition1217Tally) (n n' : data.incidence.Atom),
        T.steps.head? = some (Finset.univ, {n, n'}) →
        data.incidence.PieceIsFortyFour Finset.univ {n, n'} → T.fourCount = 0 →
        (∀ sa ∈ T.steps.tail, data.incidence.PieceIsTwo sa.1 sa.2 ∨
          data.incidence.PieceIsThree sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2) →
        ∀ {d : ℕ}, 0 < d → ∀ {epsilon : ℝ}, 0 < epsilon →
          ∀ (tau : PositiveLayerWidth) (L : ℝ), 0 ≤ L →
            Nonempty (q1217ActualChoiceOneNormalTailResult data wf n n' d epsilon tau L) := by
  induction bound using Nat.strong_induction_on with
  | h bound ih =>
      intro data wf count regular full noTwo T n n' head headShape four normal
        d dimension epsilon positive tau L nonnegative
      by_cases tailEmpty : T.steps.tail = []
      · exact whole_head_result data wf regular full noTwo T n n' head headShape tailEmpty d epsilon tau L
      have eliminate (R : data.incidence.proposition1217Tally)
          (rHead : R.steps.head? = some (Finset.univ, {n, n'}))
          (rFour : R.fourCount = 0)
          (rNormal : ∀ sa ∈ R.steps.tail, data.incidence.PieceIsTwo sa.1 sa.2 ∨
            data.incidence.PieceIsThree sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2)
          (S : Finset data.incidence.Atom) (site : data.incidence.Atom)
          (last : (S, {site}) ∈ R.steps.getLast?)
          (tailMember : (S, {site}) ∈ R.steps.tail)
          (shape : data.incidence.PieceIsTwo S {site} ∨ data.incidence.PieceIsThree S {site}) :
          Nonempty (q1217ActualChoiceOneNormalTailResult data wf n n' d epsilon tau L) := by
        have start : R.start = Finset.univ := (R.head _ rHead).symm
        let F := generalCutOutputData data wf (Finset.univ.erase site) true
        let fwf := generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true
        have fRegular := generalCutOutputData_isRegular data wf (Finset.univ.erase site) regular true
        have fFull := generalCutOutput_free_isFull data wf (Finset.univ.erase site) full
        have fNoTwo := p1218_actual_output_noTwoOvSegments data wf noTwo (Finset.univ.erase site) true
        have childCount := current_singleton_atom_count data wf site
        have decrease : F.incidence.atomCount < bound := by dsimp only [F]; omega
        rcases shape with two | three
        · obtain ⟨_wf, _reg, _full, _noTwo, fixedTwo, short, _start, steps, sameFour, shapes⟩ :=
            q1217_actual_choice_one_final_two_shortened_tally data wf regular full noTwo R start S site last two
          have shortFour : short.fourCount = 0 := sameFour.trans rFour
          apply finish_shortened_tally data wf regular R n n' rHead headShape rNormal S site tailMember
            short steps shortFour (fun sa belongs => (shapes sa belongs).2) tau L 0 (by omega)
          · intro W measurableW
            simpa only [pow_zero, one_mul] using
              normal_two_budget data wf site full fixedTwo dimension positive tau L W measurableW
          · intro m m' nextHead nextShape nextNormal
            exact ih F.incidence.atomCount decrease F fwf rfl fRegular fFull fNoTwo
              short m m' nextHead nextShape shortFour nextNormal dimension positive tau L nonnegative
        · obtain ⟨fixedThree, _reader⟩ := q1217_actual_choice_one_final_three_current_budget
            data wf regular full R n n' rHead S site last tailMember three dimension positive tau L nonnegative
          obtain ⟨short, _start, steps, sameFour, shapes⟩ :=
            q1217_actual_choice_one_final_three_shortened_tally data wf regular R start S site last three
          have shortFour : short.fourCount = 0 := sameFour.trans rFour
          apply finish_shortened_tally data wf regular R n n' rHead headShape rNormal S site tailMember
            short steps shortFour (fun sa belongs => (shapes sa belongs).2) tau L 1 (by omega)
          · intro W measurableW
            dsimp only [normalized_current_integral, normal_three_coefficient, Function.comp_apply]
            simpa only [pow_one] using q1217_actual_normal_singleton_retained_head_budget
              data wf site full fixedThree dimension positive tau L nonnegative W measurableW
          · intro m m' nextHead nextShape nextNormal
            exact ih F.incidence.atomCount decrease F fwf rfl fRegular fFull fNoTwo
              short m m' nextHead nextShape shortFour nextNormal dimension positive tau L nonnegative
      have record := head_record data T n n' head
      have lastNonempty : T.steps.tail.getLast? ≠ none := by
        intro absent
        exact tailEmpty (List.getLast?_eq_none_iff.mp absent)
      obtain ⟨entry, lastTail⟩ := Option.ne_none_iff_exists'.mp lastNonempty
      have last : entry ∈ T.steps.getLast? := by
        rw [record, List.getLast?_cons_of_ne_nil tailEmpty, lastTail]
        simp
      have tailMember : entry ∈ T.steps.tail := List.mem_of_mem_getLast? (by rw [lastTail]; simp)
      rcases normal entry tailMember with two | three | pair
      · have originalTwo := two
        obtain ⟨site, singleton, _degree⟩ := two
        have lastSingleton : (entry.1, {site}) ∈ T.steps.getLast? := by
          change (entry.1, entry.2) ∈ T.steps.getLast? at last
          rwa [singleton] at last
        have tailSingleton : (entry.1, {site}) ∈ T.steps.tail := by
          change (entry.1, entry.2) ∈ T.steps.tail at tailMember
          rwa [singleton] at tailMember
        apply eliminate T head four normal entry.1 site lastSingleton tailSingleton (Or.inl _)
        simpa only [singleton] using originalTwo
      · have originalThree := three
        obtain ⟨site, singleton, _degree⟩ := three
        have lastSingleton : (entry.1, {site}) ∈ T.steps.getLast? := by
          change (entry.1, entry.2) ∈ T.steps.getLast? at last
          rwa [singleton] at last
        have tailSingleton : (entry.1, {site}) ∈ T.steps.tail := by
          change (entry.1, entry.2) ∈ T.steps.tail at tailMember
          rwa [singleton] at tailMember
        apply eliminate T head four normal entry.1 site lastSingleton tailSingleton (Or.inr _)
        simpa only [singleton] using originalThree
      · have start : T.start = Finset.univ := (T.head _ head).symm
        obtain ⟨x, y, _different, _state, _carrier, firstThree, secondTwo,
          expanded, _expandedStart, expandedSteps, expandedFour, _child⟩ :=
          q1217_actual_choice_one_final_thirtyThreeA_shortening data wf regular full noTwo
            T start entry.1 entry.2 last pair
        have prefixSteps : T.steps.dropLast = (Finset.univ, {n, n'}) :: T.steps.tail.dropLast := by
          rw [record, List.dropLast_cons_of_ne_nil tailEmpty, List.tail_cons]
        have expandedHead : expanded.steps.head? = some (Finset.univ, {n, n'}) := by
          rw [expandedSteps, prefixSteps, List.cons_append, List.head?_cons]
        have expandedNormal : ∀ sa ∈ expanded.steps.tail, data.incidence.PieceIsTwo sa.1 sa.2 ∨
            data.incidence.PieceIsThree sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2 := by
          intro sa belongs
          rw [expandedSteps, prefixSteps, List.cons_append, List.tail_cons] at belongs
          rcases List.mem_append.mp belongs with earlier | added
          · exact normal sa (List.mem_of_mem_dropLast earlier)
          · rcases List.mem_cons.mp added with same | remaining
            · subst sa
              exact Or.inr (Or.inl firstThree)
            · rcases List.mem_cons.mp remaining with same | empty
              · subst sa
                exact Or.inl secondTwo
              · exact (List.not_mem_nil empty).elim
        have expandedLast : (entry.1.erase x, {y}) ∈ expanded.steps.getLast? := by
          rw [expandedSteps]
          simp
        have expandedTail : (entry.1.erase x, {y}) ∈ expanded.steps.tail := by
          rw [expandedSteps, prefixSteps, List.cons_append, List.tail_cons]
          exact List.mem_append_right _ (by simp)
        exact eliminate expanded expandedHead (expandedFour.trans four) expandedNormal
          (entry.1.erase x) y expandedLast expandedTail (Or.inl secondTwo)

/-- Pay the whole normal tail of the supplied actual complete Choice1
tally, retaining arbitrary measurable original head W. Each CURRENT cut
and its source is produced internally. The output is the final CURRENT
two-atom head source, its actual once-cut head data/source isomorphism,
and pointwise equality of the retained all-edge reader with that chart.
The exact Three coefficient is raised to a produced `paid ≤ atoms`, and
no comparison with its atom-count power is made when it is below one. -/
theorem q1217_actual_choice_one_normal_tail_current_budget
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (full : data.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments)
    (T : data.incidence.proposition1217Tally) (n n' : data.incidence.Atom)
    (head : T.steps.head? = some (Finset.univ, {n, n'}))
    (headShape : data.incidence.PieceIsFortyFour Finset.univ {n, n'})
    (four : T.fourCount = 0)
    (normal : ∀ sa ∈ T.steps.tail, data.incidence.PieceIsTwo sa.1 sa.2 ∨
      data.incidence.PieceIsThree sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2)
    {d : ℕ} (dimension : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (L : ℝ) (nonnegative : 0 ≤ L) :
    Nonempty (q1217ActualChoiceOneNormalTailResult data wf n n' d epsilon tau L) :=
  normal_tail_by_atom_count data.incidence.atomCount data wf rfl regular full noTwo
    T n n' head headShape four normal dimension positive tau L nonnegative

end
end Boltzmann.HardSphere

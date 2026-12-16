module

public import Boltzmann.Estimates.Prop1217OriginalComponentChoiceOneTally
public import Boltzmann.Molecule.Cutting.Prop1218ActualFreePairClassification
public import Boltzmann.Molecule.ActualGeneralFreeFullness
public import Boltzmann.Estimates.Prop1217CompletedOriginalChoiceOneRun
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop1217OriginalComponentChoiceOneTallySourceClauses

/-!
# The same Choice1 tally as a literal original Run

Choice1's actual free tally has one initial FortyFour piece and a normal
continuation. The original primitive pair independently supplies the
original initial FortyFour geometry. Replay the same tally's literal
list, retaining the original complement and its zero Four count.
The native operation witness remains attached to that generating tally.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

private theorem original_pair_bond {M : RawIncidence}
    (path : M.LinePathWellFormed)
    {n n' : M.Atom} (different : n ≠ n') (parent : M.OvParent n n') :
    M.PieceBondBetween Finset.univ {n, n'} n n' := by
  obtain ⟨upper, lower, upperAt, lowerAt, chain⟩ := parent
  obtain ⟨p, ownerP, sideP, edgeP⟩ := M.exists_port_of_edgeAtAtomOnSide upperAt
  obtain ⟨q, ownerQ, sideQ, edgeQ⟩ := M.exists_port_of_edgeAtAtomOnSide lowerAt
  have seesP : M.SeesAtom p n' := Or.inl ⟨sideP, lower, lowerAt, edgeP ▸ chain⟩
  have seesQ : M.SeesAtom q n := Or.inr ⟨sideQ, upper, upperAt, edgeQ ▸ chain⟩
  refine ⟨p, q, ownerP, ownerQ, ?_, ?_, seesP, seesQ⟩
  · exact M.piecePortForm_eq_bond_of_seesAtom path (by simp [SegmentIntact])
      (by simp) (by simpa only [ownerP] using different.symm) seesP
  · exact M.piecePortForm_eq_bond_of_seesAtom path (by simp [SegmentIntact])
      (by simp) (by simpa only [ownerQ] using different) seesQ

private theorem original_pair_shape {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (full : M.IsFull)
    {layers : LayerData M} {n n' : M.Atom} (primitive : M.PrimitivePair layers n n') :
    M.PieceIsFortyFour Finset.univ {n, n'} := by
  have different : n ≠ n' := by
    intro same
    have reach := M.precedes_of_ovParent path primitive.2.1
    subst n'
    exact acyclic n reach
  have degree (a : M.Atom) (member : a ∈ ({n, n'} : Finset M.Atom)) :
      M.pieceDegree Finset.univ {n, n'} a = 4 := by
    rw [M.pieceDegree_eq_degreeIn path regular member, M.degreeIn_univ_eq_degree path acyclic]
    exact (M.forall_degree_eq_four_iff_isFull path acyclic top bottom).mpr full a
  exact ⟨n, n', different, rfl, original_pair_bond path different primitive.2.1,
    degree n (by simp), degree n' (by simp)⟩

private theorem normal_not_fortyFour {M : RawIncidence} {S B : Finset M.Atom}
    (shape : M.PieceIsTwo S B ∨ M.PieceIsThree S B ∨
      M.PieceIsFour S B ∨ M.PieceIsThirtyThreeA S B) :
    ¬ M.PieceIsFortyFour S B := by
  intro bad
  rcases shape with two | three | four | pair
  · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsTwo two)
      (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad)
  · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsThree three)
      (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad)
  · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsFour four)
      (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad)
  · exact M.false_of_pieceIsPairOfDegree
      (M.pieceIsPairOfDegree_of_pieceIsThirtyThree pair.1)
      (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad) (by decide)

private theorem choice_one_literal_original_run
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (full : data.IsFull)
    (A : Finset data.incidence.Atom) :
    let M := data.incidence
    let F := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    ∀ (n n' : F.incidence.Atom) (T : F.incidence.proposition1217Tally),
      M.PrimitivePair data.layers (decode n) (decode n') →
      T.start = Finset.univ →
      T.steps.head? = some (Finset.univ, {n, n'}) →
      T.fourCount = 0 → T.fortyFourCount = 1 → T.thirtyThreeBCount = 0 →
      ∃ R : M.proposition1217Run,
        R.start = Finset.univ ∧ R.remaining = Finset.univ \ A ∧
        R.steps = T.steps.map
          (fun sa => (Finset.univ \ (A \ sa.1.image decode), sa.2.image decode)) ∧
        R.fourCount = T.fourCount ∧ R.fourCount = 0 ∧
        R.steps.head? = some (Finset.univ, {decode n, decode n'}) ∧
        M.PieceIsFortyFour Finset.univ {decode n, decode n'} ∧
        R.steps.countP (fun sa => decide (M.PieceIsFortyFour sa.1 sa.2)) = 1 ∧
        (∀ sa ∈ R.steps.tail, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
          M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
        (∀ sa ∈ R.steps, sa.2 ⊆ A) := by
  classical
  intro M F atoms decode n n' T primitive start head four fortyFour noB
  let wfF := generalCutOutputData_wellFormed data wf A true
  have regF := generalCutOutputData_isRegular data wf A regular true
  have fullF := ActualGeneralFreeFullness.generalCutOutput_free_isFull data wf A full
  have source44 : M.PieceIsFortyFour Finset.univ {decode n, decode n'} :=
    original_pair_shape wf.linePathWellFormed wf.parentAcyclic regular
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts full primitive
  have sourceDifferent : decode n ≠ decode n' := by
    intro same
    have reach := M.precedes_of_ovParent wf.linePathWellFormed primitive.2.1
    rw [same] at reach
    exact wf.parentAcyclic (decode n') reach
  have nativeDifferent : n ≠ n' := fun same => sourceDifferent (congrArg decode same)
  let first : Finset F.incidence.Atom × Finset F.incidence.Atom := (Finset.univ, {n, n'})
  have split : T.steps = first :: T.steps.tail := by
    cases recorded : T.steps with
    | nil => simp [recorded] at head
    | cons sa rest =>
        have equal : sa = first := by
          simpa only [recorded, List.head?_cons, Option.some.injEq, first] using head
        simp only [List.tail_cons, equal]
  have firstMember : first ∈ T.steps := by rw [split]; exact List.mem_cons_self
  have nativeDegree (a : F.incidence.Atom) (member : a ∈ ({n, n'} : Finset F.incidence.Atom)) :
      F.incidence.pieceDegree Finset.univ {n, n'} a = 4 := by
    rw [F.incidence.pieceDegree_eq_degreeIn wfF.linePathWellFormed regF member,
      F.incidence.degreeIn_univ_eq_degree wfF.linePathWellFormed wfF.parentAcyclic]
    exact (F.incidence.forall_degree_eq_four_iff_isFull wfF.linePathWellFormed
      wfF.parentAcyclic wfF.atomsHaveTwoTopPorts wfF.atomsHaveTwoBottomPorts).mpr fullF a
  have native44 : F.incidence.PieceIsFortyFour Finset.univ {n, n'} := by
    rcases T.elementary first firstMember with two | three | single | pair | bad
    · have count := F.incidence.card_eq_one_of_pieceIsTwo two
      change ({n, n'} : Finset F.incidence.Atom).card = 1 at count
      rw [Finset.card_pair nativeDifferent] at count
      omega
    · have count := F.incidence.card_eq_one_of_pieceIsThree three
      change ({n, n'} : Finset F.incidence.Atom).card = 1 at count
      rw [Finset.card_pair nativeDifferent] at count
      omega
    · have count := F.incidence.card_eq_one_of_pieceIsFour single
      change ({n, n'} : Finset F.incidence.Atom).card = 1 at count
      rw [Finset.card_pair nativeDifferent] at count
      omega
    · have degreeThree := F.incidence.pieceDegree_eq_three_of_pieceIsThirtyThree pair n
        (by change n ∈ ({n, n'} : Finset F.incidence.Atom); simp)
      have degreeFour := nativeDegree n (by simp)
      change F.incidence.pieceDegree Finset.univ {n, n'} n = 3 at degreeThree
      omega
    · exact bad
  have tailCount : T.steps.tail.countP
      (fun sa => decide (F.incidence.PieceIsFortyFour sa.1 sa.2)) = 0 := by
    change T.steps.countP (fun sa => decide (F.incidence.PieceIsFortyFour sa.1 sa.2)) = 1 at fortyFour
    rw [split, List.countP_cons] at fortyFour
    simp only [first, native44, decide_true, ite_true] at fortyFour
    omega
  have nativeTail (sa : Finset F.incidence.Atom × Finset F.incidence.Atom)
      (member : sa ∈ T.steps.tail) :
      F.incidence.PieceIsTwo sa.1 sa.2 ∨ F.incidence.PieceIsThree sa.1 sa.2 ∨
        F.incidence.PieceIsFour sa.1 sa.2 ∨ F.incidence.PieceIsThirtyThreeA sa.1 sa.2 := by
    have allMember : sa ∈ T.steps := by rw [split]; exact List.mem_cons_of_mem _ member
    rcases T.elementary sa allMember with two | three | single | pair | bad
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inl single))
    · apply Or.inr ∘ Or.inr ∘ Or.inr
      by_contra notA
      exact (List.countP_eq_zero.mp noB sa allMember) (decide_eq_true ⟨pair, notA⟩)
    · exact ((List.countP_eq_zero.mp tailCount sa member) (decide_eq_true bad)).elim
  let state := fun V : Finset F.incidence.Atom => Finset.univ \ (A \ V.image decode)
  let entry := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
    (state sa.1, sa.2.image decode)
  have injective : Function.Injective decode := fun _ _ equal => atoms.injective (Subtype.ext equal)
  have selected (a : F.incidence.Atom) : decode a ∈ A := of_decide_eq_true (atoms a).property
  have imageMember (V : Finset F.incidence.Atom) (a : F.incidence.Atom) :
      decode a ∈ V.image decode ↔ a ∈ V := by
    constructor
    · intro member
      obtain ⟨b, inV, equal⟩ := Finset.mem_image.mp member
      exact injective equal ▸ inV
    · intro member
      exact Finset.mem_image.mpr ⟨a, member, rfl⟩
  have whole : (Finset.univ.image decode : Finset M.Atom) = A := by
    ext a
    constructor
    · intro member
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp member
      exact selected b
    · intro member
      let b := atoms.symm ⟨a, decide_eq_true member⟩
      exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _,
        congrArg Subtype.val (atoms.apply_symm_apply ⟨a, decide_eq_true member⟩)⟩
  have nativeState (V : Finset F.incidence.Atom) :
      (Finset.univ.filter (fun a => decode a ∉ A \ V.image decode)) = V := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      selected a, true_and, imageMember, not_not]
  have stateWhole : state Finset.univ = Finset.univ := by
    change Finset.univ \ (A \ Finset.univ.image decode) = Finset.univ
    rw [whole, Finset.sdiff_self, Finset.sdiff_empty]
  have firstRead : entry first = (Finset.univ, {decode n, decode n'}) := by
    simp only [entry, first, stateWhole, Finset.image_insert, Finset.image_singleton]
  have difference (V B : Finset F.incidence.Atom) :
      state (V \ B) = state V \ B.image decode := by
    change Finset.univ \ (A \ (V \ B).image decode) =
      (Finset.univ \ (A \ V.image decode)) \ B.image decode
    rw [Finset.image_sdiff V B injective]
    ext a
    simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨inS, keep⟩
      refine ⟨⟨inS, fun bad => keep ⟨bad.1, fun live => bad.2 live.1⟩⟩, ?_⟩
      intro inB
      obtain ⟨b, _, equal⟩ := Finset.mem_image.mp inB
      exact keep ⟨equal ▸ selected b, fun live => live.2 inB⟩
    · rintro ⟨⟨inS, keep⟩, outside⟩
      exact ⟨inS, fun bad => keep ⟨bad.1, fun live => bad.2 ⟨live, outside⟩⟩⟩
  have fourIff (sa : Finset F.incidence.Atom × Finset F.incidence.Atom)
      (member : sa ∈ T.steps) :
      F.incidence.PieceIsFour sa.1 sa.2 ↔ M.PieceIsFour (entry sa).1 (entry sa).2 := by
    have contained : sa.2 ⊆ Finset.univ.filter (fun a => decode a ∉ A \ sa.1.image decode) := by
      rw [nativeState]
      exact T.piece_subset sa member
    have comparison := p1218_lower_actual_free_piece_shapes data wf regular A
      (A \ sa.1.image decode) Finset.sdiff_subset sa.2 contained
    change (F.incidence.PieceIsFour
        (Finset.univ.filter (fun a => decode a ∉ A \ sa.1.image decode)) sa.2 ↔
        M.PieceIsFour (entry sa).1 (entry sa).2) ∧ _ at comparison
    rw [nativeState] at comparison
    exact comparison.1
  have originalTail (sa : Finset F.incidence.Atom × Finset F.incidence.Atom)
      (member : sa ∈ T.steps.tail) :
      M.PieceIsTwo (entry sa).1 (entry sa).2 ∨ M.PieceIsThree (entry sa).1 (entry sa).2 ∨
        M.PieceIsFour (entry sa).1 (entry sa).2 ∨ M.PieceIsThirtyThreeA (entry sa).1 (entry sa).2 := by
    have allMember : sa ∈ T.steps := by rw [split]; exact List.mem_cons_of_mem _ member
    have contained : sa.2 ⊆ Finset.univ.filter (fun a => decode a ∉ A \ sa.1.image decode) := by
      rw [nativeState]
      exact T.piece_subset sa allMember
    rcases nativeTail sa member with two | three | single | pairA
    · obtain ⟨a, singleton, atTwo⟩ := two
      have inPiece : a ∈ sa.2 := by rw [singleton]; simp
      have survives : decode a ∉ A \ sa.1.image decode := by
        intro removed
        exact (Finset.mem_sdiff.mp removed).2
          (Finset.mem_image.mpr ⟨a, T.piece_subset sa allMember inPiece, rfl⟩)
      have nativeAt : F.incidence.PieceIsTwoAt sa.1 {a} a := by
        simpa only [singleton] using atTwo
      have read := p1218_actual_free_twoAt data wf regular A
        (A \ sa.1.image decode) Finset.sdiff_subset a survives
      rw [nativeState sa.1] at read
      refine Or.inl ⟨decode a, ?_, ?_⟩
      · change sa.2.image decode = {decode a}
        rw [singleton, Finset.image_singleton]
      · simpa only [entry, state, singleton, Finset.image_singleton] using read nativeAt
    · have comparison := p1218_lower_actual_free_piece_shapes data wf regular A
        (A \ sa.1.image decode) Finset.sdiff_subset sa.2 contained
      rw [nativeState] at comparison
      have shapes := comparison.2 (Or.inl three)
      rcases shapes with originalThree | originalFour | originalPair
      · exact Or.inr (Or.inl originalThree)
      · exact Or.inr (Or.inr (Or.inl originalFour))
      · obtain ⟨a, singleton, _⟩ := three
        have card := M.card_eq_two_of_pieceIsThirtyThree originalPair
        rw [singleton, Finset.image_singleton, Finset.card_singleton] at card
        omega
    · exact Or.inr (Or.inr (Or.inl ((fourIff sa allMember).mp single)))
    · apply Or.inr ∘ Or.inr ∘ Or.inr
      have read := p1218_actual_free_thirtyThreeA data wf regular A
        (A \ sa.1.image decode) Finset.sdiff_subset sa.2
      rw [nativeState sa.1] at read
      exact read (T.piece_subset sa allMember) pairA
  let R : M.proposition1217Run :=
    { start := state T.start
      steps := T.steps.map entry
      piece_subset := by
        intro sa member
        obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
        intro a cut
        obtain ⟨b, bCut, rfl⟩ := Finset.mem_image.mp cut
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun removed =>
          (Finset.mem_sdiff.mp removed).2
            (Finset.mem_image.mpr ⟨b, T.piece_subset old oldMember bCut, rfl⟩)⟩
      elementary := by
        intro sa member
        obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
        rw [split] at oldMember
        rcases List.mem_cons.mp oldMember with same | tailMember
        · rw [same, firstRead]
          exact Or.inr (Or.inr (Or.inr (Or.inr source44)))
        · rcases originalTail old tailMember with two | three | single | pairA
          · exact M.pieceIsElementary_of_pieceIsTwo two
          · exact M.pieceIsElementary_of_pieceIsThree three
          · exact M.pieceIsElementary_of_pieceIsFour single
          · exact M.pieceIsElementary_of_pieceIsThirtyThree pairA.1
      chain := by
        apply List.isChain_map_of_isChain entry _ T.chain
        intro sa sb link
        change state sb.1 = state sa.1 \ sa.2.image decode
        rw [link, difference]
      head := by
        intro sa member
        have mapped : (T.steps.map entry).head? = some sa := member
        rw [List.head?_map] at mapped
        obtain ⟨old, oldHead, rfl⟩ := Option.map_eq_some_iff.mp mapped
        change state old.1 = state T.start
        rw [T.head old oldHead] }
  have remaining (V : Finset F.incidence.Atom)
      (steps : List (Finset F.incidence.Atom × Finset F.incidence.Atom)) :
      M.proposition1217Remaining (state V) (steps.map entry) =
        state (F.incidence.proposition1217Remaining V steps) := by
    induction steps generalizing V with
    | nil => rfl
    | cons sa rest ih =>
        change M.proposition1217Remaining (state V \ sa.2.image decode) (rest.map entry) =
          state (F.incidence.proposition1217Remaining (V \ sa.2) rest)
        rw [← difference]
        exact ih (V \ sa.2)
  have exactFour : R.fourCount = T.fourCount := by
    change (T.steps.map entry).countP (fun sa => decide (M.PieceIsFour sa.1 sa.2)) =
      T.steps.countP (fun sa => decide (F.incidence.PieceIsFour sa.1 sa.2))
    rw [List.countP_map]
    apply List.countP_congr
    intro sa member
    simpa only [Function.comp_apply, decide_eq_true_eq] using (fourIff sa member).symm
  have sourceSplit : R.steps = entry first :: T.steps.tail.map entry := by
    change T.steps.map entry = _
    exact congrArg (List.map entry) split
  have sourceTail : ∀ sa ∈ R.steps.tail,
      M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2 := by
    intro sa member
    rw [sourceSplit, List.tail_cons] at member
    obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
    exact originalTail old oldMember
  have sourceCount : R.steps.countP
      (fun sa => decide (M.PieceIsFortyFour sa.1 sa.2)) = 1 := by
    have tailZero : R.steps.tail.countP
        (fun sa => decide (M.PieceIsFortyFour sa.1 sa.2)) = 0 := by
      apply List.countP_eq_zero.mpr
      intro sa member
      simpa only [decide_eq_true_eq] using normal_not_fortyFour (sourceTail sa member)
    have cons : R.steps = (Finset.univ, {decode n, decode n'}) :: R.steps.tail := by
      rw [sourceSplit, List.tail_cons, firstRead]
    rw [cons, List.countP_cons]
    simp only [source44, decide_true, ite_true, tailZero]
  refine ⟨R, ?_, ?_, rfl, exactFour, exactFour.trans four, ?_, source44, sourceCount,
    sourceTail, ?_⟩
  · change state T.start = Finset.univ
    rw [start, stateWhole]
  · change M.proposition1217Remaining (state T.start) (T.steps.map entry) = Finset.univ \ A
    rw [remaining, T.complete]
    simp only [state, Finset.image_empty, Finset.sdiff_empty]
  · rw [sourceSplit, List.head?_cons, firstRead]
  · intro sa member a cut
    obtain ⟨old, _, rfl⟩ := List.mem_map.mp member
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp cut
    exact selected b

/-- The original component's actual Choice1 tally and its native operation
produce one literal original Run. Its unique initial FortyFour piece is
proved from the original primitive pair; every later piece is normal.
All counters and the operation witness refer to the same generating tally. -/
theorem q1217_original_component_choice_one_run_of_source_forests
    (M N : LabeledMolecule)
    (sourceForests : ∀ ell : AtomLayer M.data.layers.bounds,
      M.data.ExactLayerClusterGraphIsForest M.wellFormed ell)
    (trace : ODeletionPrefix M.data N.data)
    (layer : AtomLayer N.data.layers.bounds)
    (component : N.data.incidence.BondComponent (N.data.layers.atomsAt layer))
    (regular : N.data.incidence.IsRegular) (full : N.data.IsFull)
    (noTwo : N.data.incidence.NoTwoOvSegments)
    {d : ℕ} (D : N.data.incidence.SplittingData d) :
    let A := N.data.incidence.componentOfClass (N.data.layers.atomsAt layer) component
    let F := generalCutOutputData N.data N.wellFormed A true
    let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
    let point : Definition94Variables d F.incidence :=
      ((fun e => (nativeD.x e, nativeD.v e)), nativeD.t)
    ∀ n n' : N.data.incidence.Atom, n ∈ A → n' ∈ A →
      N.data.incidence.definition124IsStronglyDegenerate N.data.layers D n n' →
      N.data.incidence.PrimitivePair N.data.layers n n' →
      ∃ (nativeN nativeN' : F.incidence.Atom) (T : F.incidence.proposition1217Tally)
        (R : N.data.incidence.proposition1217Run),
        decode nativeN = n ∧ decode nativeN' = n' ∧
        T.start = Finset.univ ∧ 1 ≤ T.goodCount nativeD ∧ T.fourCount = 0 ∧
        T.fortyFourCount = 1 ∧ T.thirtyThreeBCount = 0 ∧
        T.steps.head? = some (Finset.univ, {nativeN, nativeN'}) ∧
        R.start = Finset.univ ∧ R.remaining = Finset.univ \ A ∧
        R.steps = T.steps.map
          (fun sa => (Finset.univ \ (A \ sa.1.image decode), sa.2.image decode)) ∧
        R.fourCount = T.fourCount ∧ R.fourCount = 0 ∧
        R.steps.head? = some (Finset.univ, {n, n'}) ∧
        N.data.incidence.PieceIsFortyFour Finset.univ {n, n'} ∧
        ((CutComponent.remainderOf N.data.incidence Finset.univ).piece {n, n'}).IsFortyFour ∧
        R.steps.countP (fun sa => decide (N.data.incidence.PieceIsFortyFour sa.1 sa.2)) = 1 ∧
        (∀ sa ∈ R.steps.tail, N.data.incidence.PieceIsTwo sa.1 sa.2 ∨
          N.data.incidence.PieceIsThree sa.1 sa.2 ∨ N.data.incidence.PieceIsFour sa.1 sa.2 ∨
          N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
        (∀ sa ∈ R.steps.tail,
          ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsTwo ∨
          ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsThree ∨
          ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsFour ∨
          ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsThirtyThreeA) ∧
        (∀ sa ∈ R.steps, sa.2 ⊆ A) ∧
        (let tree := OperationTree.ofCuts F.incidence (Definition94Variables d F.incidence)
           (T.steps.map Prod.snd) 0
         let branch := OperationTree.branchOfCuts F.incidence (Definition94Variables d F.incidence)
           (T.steps.map Prod.snd) 0
         let state : OperationTree.State F.incidence (Definition94Variables d F.incidence) :=
           ⟨CutMolecule.optional (CutComponent.remainderOf F.incidence Finset.univ), {point}⟩
         tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal state ∧
           branch.run state = ⟨q1217TallyComponents T, {point}⟩) := by
  classical
  intro A F atoms decode nativeD point n n' firstIn secondIn strong primitive
  obtain ⟨nativeN, nativeN', T, firstRead, secondRead, start, good, four,
    fortyFour, noB, head, operation⟩ :=
    q1217_original_component_choice_one_tally_of_source_forests M N sourceForests trace layer component
      regular full noTwo D n n' firstIn secondIn strong primitive
  have sourcePrimitive :
      N.data.incidence.PrimitivePair N.data.layers (decode nativeN) (decode nativeN') := by
    change N.data.incidence.PrimitivePair N.data.layers (atoms nativeN).val (atoms nativeN').val
    rw [firstRead, secondRead]
    exact primitive
  obtain ⟨R, rStart, rEnd, recorded, exactFour, zeroFour, originalHead, source44,
    sourceCount, tailShapes, cuts⟩ :=
    choice_one_literal_original_run N.data N.wellFormed regular full A nativeN nativeN'
      T sourcePrimitive start head four fortyFour noB
  have decodedFirst : decode nativeN = n := firstRead
  have decodedSecond : decode nativeN' = n' := secondRead
  have headOriginal : R.steps.head? = some (Finset.univ, {n, n'}) := by
    change R.steps.head? = some (Finset.univ, {decode nativeN, decode nativeN'}) at originalHead
    simpa only [decodedFirst, decodedSecond] using originalHead
  have original44 : N.data.incidence.PieceIsFortyFour Finset.univ {n, n'} := by
    change N.data.incidence.PieceIsFortyFour Finset.univ {decode nativeN, decode nativeN'} at source44
    simpa only [decodedFirst, decodedSecond] using source44
  have component44 :
      ((CutComponent.remainderOf N.data.incidence Finset.univ).piece {n, n'}).IsFortyFour :=
    (CutComponent.piece_remainderOf_isFortyFour_iff N.data.incidence
      N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular Finset.univ {n, n'}).mpr
        original44
  have componentTail : ∀ sa ∈ R.steps.tail,
      ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsTwo ∨
      ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsThree ∨
      ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsFour ∨
      ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsThirtyThreeA := by
    intro sa stepMember
    rcases tailShapes sa stepMember with two | three | single | pairA
    · exact Or.inl ((CutComponent.piece_remainderOf_isTwo_iff N.data.incidence
        N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular sa.1 sa.2).mpr two)
    · exact Or.inr (Or.inl ((CutComponent.piece_remainderOf_isThree_iff N.data.incidence
        N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular sa.1 sa.2).mpr three))
    · exact Or.inr (Or.inr (Or.inl ((CutComponent.piece_remainderOf_isFour_iff N.data.incidence
        N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular sa.1 sa.2).mpr single)))
    · exact Or.inr (Or.inr (Or.inr ((CutComponent.piece_remainderOf_isThirtyThreeA_iff
        N.data.incidence N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular
        sa.1 sa.2).mpr pairA)))
  exact ⟨nativeN, nativeN', T, R, firstRead, secondRead, start, good, four, fortyFour,
    noB, head, rStart, rEnd, recorded, exactFour, zeroFour, headOriginal, original44,
    component44, sourceCount, tailShapes, componentTail, cuts, operation⟩


end Boltzmann.HardSphere

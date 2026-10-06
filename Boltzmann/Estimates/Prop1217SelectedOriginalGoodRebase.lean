module

public import Boltzmann.Molecule.Cutting.Prop1218StageThreeOriginalRunRebase
public import Boltzmann.Molecule.Cutting.Definition94

/-!
# Choice3 contextual credit survives the same original SELECT rebase

Terminal SELECT isolation produces equivalent pieces at every recorded
state and in every earlier prefix. The same original ports, physical
context and chronological indices retain the Three, ThirtyThreeA and Four
good witnesses. Only the actual Choice3 normal component shapes are used;
no FortyFour credit is transported. The final wrapper constructs the same
rebased Run with its exact states, endpoint and Four counter.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem selected_piece_equiv
    {M : RawIncidence} (path : M.LinePathWellFormed)
    {S H : Finset M.Atom} {G : Finset (Finset M.Atom)}
    (family : M.proposition1218StageThreeSelectFamily S H G)
    (terminal : M.proposition1218StageThreeSelectTerminal S H G)
    {A : Finset M.Atom} (part : A ∈ G)
    {V C R : Finset M.Atom} (inside : V ⊆ S) (cut : C ⊆ A)
    (removed : R ⊆ (G.erase A).biUnion id) :
    ((CutComponent.remainderOf M V).piece C).Equiv
      ((CutComponent.remainderOf M (V \ R)).piece C) := by
  refine ⟨rfl, ?_⟩
  intro p member
  change (¬ M.SegmentIntact V (M.portEdge p) ↔
    ¬ M.SegmentIntact (V \ R) (M.portEdge p))
  exact not_congr (p1218_selectTerminal_otherParts_port_isolation
    path family terminal part inside removed (cut member)).1.symm

private theorem choice_three_no_exceptional {M : RawIncidence} {X : M.CutComponent}
    (normal : X.IsTwo ∨ X.IsThree ∨ X.IsFour ∨ X.IsThirtyThreeA) :
    ¬ X.IsThirtyThreeB ∧ ¬ X.IsFortyFour := by
  classical
  have singlePair (n m k : M.Atom) (single : X.atoms = {n})
      (different : m ≠ k) (pair : X.atoms = {m, k}) : False := by
    have one : X.atoms.card = 1 := by rw [single, Finset.card_singleton]
    have two : X.atoms.card = 2 := by rw [pair, Finset.card_pair different]
    omega
  have single (n : M.Atom) (carrier : X.atoms = {n}) :
      ¬ X.IsThirtyThreeB ∧ ¬ X.IsFortyFour := by
    constructor
    · rintro ⟨⟨m, k, different, pair, _bond, _first, _last⟩, _notA⟩
      exact singlePair n m k carrier different pair
    · rintro ⟨m, k, different, pair, _bond, _first, _last⟩
      exact singlePair n m k carrier different pair
  rcases normal with ⟨n, carrier, _two⟩ | ⟨n, carrier, _three⟩ |
    ⟨n, carrier, _four⟩ | pairA
  · exact single n carrier
  · exact single n carrier
  · exact single n carrier
  · refine ⟨fun bad => bad.2 pairA, ?_⟩
    obtain ⟨m, n, _different, carrier, _bond, degreeM, degreeN⟩ := pairA.1
    rintro ⟨p, q, _different, pair, _bond, degreeP, _degreeQ⟩
    have member : p ∈ X.atoms := by rw [pair]; simp
    rw [carrier, Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with rfl | rfl <;> omega

private theorem choice_three_good_equiv
    {M : RawIncidence} {d : ℕ} (ctx : GoodnessContext d M)
    {X Y : M.CutComponent} (equiv : X.Equiv Y)
    (normal : X.IsTwo ∨ X.IsThree ∨ X.IsFour ∨ X.IsThirtyThreeA)
    (before after : M.CutMolecule)
    (prior : ∀ n p, GoodnessContext.EarlierLivePort before n p →
      GoodnessContext.EarlierLivePort after n p)
    (good : ctx.IsGood before X) : ctx.IsGood after Y := by
  have fixed (p : M.Port) (ending : X.IsFixedPort p) : Y.IsFixedPort p :=
    ⟨equiv.atoms_eq ▸ ending.1, (equiv.portForm_eq ending.1).symm.trans ending.2⟩
  have free (p : M.Port) (ending : X.IsFreePort p) : Y.IsFreePort p :=
    ⟨equiv.atoms_eq ▸ ending.1, (equiv.portForm_eq ending.1).symm.trans ending.2⟩
  have ending (p : M.Port) (portEnd : X.IsEndPort p) : Y.IsEndPort p := by
    obtain ⟨status, form⟩ := portEnd.2
    exact ⟨equiv.atoms_eq ▸ portEnd.1, status, (equiv.portForm_eq portEnd.1).symm.trans form⟩
  have pair (n : M.Atom) (p q : M.Port) (ends : X.EndPairAt n p q) : Y.EndPairAt n p q := by
    obtain ⟨ownerP, ownerQ, different, endP, endQ, nonserial⟩ := ends
    exact ⟨ownerP, ownerQ, different, ending p endP, ending q endQ, nonserial⟩
  rcases good with three | pairA | pairB | fortyFour | four
  · obtain ⟨shape, n, atoms, p, fixedPort, owner, witness⟩ := three
    refine Or.inl ⟨equiv.isThree_iff.mp shape, n, equiv.atoms_eq.symm.trans atoms,
      p, fixed p fixedPort, owner, ?_⟩
    rcases witness with ⟨old, q, earlier, close⟩ | ⟨p, q, ends, close⟩
    · refine Or.inl ⟨old, q, prior old q earlier, ?_⟩
      rcases close with time | ⟨q', freePort, atN, nonserial, close⟩
      · exact Or.inl time
      · exact Or.inr ⟨q', free q' freePort, atN, nonserial, close⟩
    · exact Or.inr ⟨p, q, pair n p q ends, close⟩
  · obtain ⟨shape, n, n', different, atoms, p, q, first, ownerP, last, ownerQ, far⟩ := pairA
    exact Or.inr (Or.inl ⟨equiv.isThirtyThreeA_iff.mp shape, n, n', different,
      equiv.atoms_eq.symm.trans atoms, p, q, fixed p first, ownerP, fixed q last, ownerQ, far⟩)
  · exact ((choice_three_no_exceptional normal).1 pairB.1).elim
  · exact ((choice_three_no_exceptional normal).2 fortyFour.1).elim
  · obtain ⟨shape, n, atoms, witness⟩ := four
    refine Or.inr (Or.inr (Or.inr (Or.inr
      ⟨equiv.isFour_iff.mp shape, n, equiv.atoms_eq.symm.trans atoms, ?_⟩)))
    rcases witness with ⟨old, q, earlier, p, freePort, owner, close⟩ | ⟨p, q, ends, close⟩
    · exact Or.inl ⟨old, q, prior old q earlier, p, free p freePort, owner, close⟩
    · exact Or.inr ⟨p, q, pair n p q ends, close⟩

/-- On the actual normal original component list, deleting atoms in the
other terminal SELECT parts retains every good witness at the same index
and does not decrease the contextual good count. -/
theorem q1217_selected_original_good_rebase
    {M : RawIncidence} (path : M.LinePathWellFormed)
    {S H : Finset M.Atom} {G : Finset (Finset M.Atom)}
    (family : M.proposition1218StageThreeSelectFamily S H G)
    (terminal : M.proposition1218StageThreeSelectTerminal S H G)
    {A : Finset M.Atom} (part : A ∈ G)
    {R : Finset M.Atom} (removed : R ⊆ (G.erase A).biUnion id)
    (Q : M.proposition1217Run) (startInside : Q.start ⊆ S)
    (cuts : ∀ sa ∈ Q.steps, sa.2 ⊆ A)
    (normal : ∀ sa ∈ Q.steps,
      ((CutComponent.remainderOf M sa.1).piece sa.2).IsTwo ∨
      ((CutComponent.remainderOf M sa.1).piece sa.2).IsThree ∨
      ((CutComponent.remainderOf M sa.1).piece sa.2).IsFour ∨
      ((CutComponent.remainderOf M sa.1).piece sa.2).IsThirtyThreeA)
    {d : ℕ} (ctx : GoodnessContext d M) :
    let pieces := Q.steps.map (fun sa => (CutComponent.remainderOf M sa.1).piece sa.2)
    let rebased := Q.steps.map (fun sa => (CutComponent.remainderOf M (sa.1 \ R)).piece sa.2)
    (∀ (i : ℕ) (sa : Finset M.Atom × Finset M.Atom), Q.steps[i]? = some sa →
      ctx.IsGood (pieces.take i) ((CutComponent.remainderOf M sa.1).piece sa.2) →
      ctx.IsGood (rebased.take i) ((CutComponent.remainderOf M (sa.1 \ R)).piece sa.2)) ∧
    ctx.goodCount pieces ≤ ctx.goodCount rebased := by
  classical
  intro pieces rebased
  let oldPiece := fun sa : Finset M.Atom × Finset M.Atom =>
    (CutComponent.remainderOf M sa.1).piece sa.2
  let newPiece := fun sa : Finset M.Atom × Finset M.Atom =>
    (CutComponent.remainderOf M (sa.1 \ R)).piece sa.2
  have states (sa : Finset M.Atom × Finset M.Atom) (member : sa ∈ Q.steps) : sa.1 ⊆ S :=
    (proposition1217_state_subset_of_mem Q.chain Q.piece_subset Q.head member).trans startInside
  have equiv (sa : Finset M.Atom × Finset M.Atom) (member : sa ∈ Q.steps) :
      (oldPiece sa).Equiv (newPiece sa) :=
    selected_piece_equiv path family terminal part (states sa member) (cuts sa member) removed
  have prior (i : ℕ) (n : M.Atom) (p : M.Port)
      (earlier : GoodnessContext.EarlierLivePort (pieces.take i) n p) :
      GoodnessContext.EarlierLivePort (rebased.take i) n p := by
    obtain ⟨X, before, atom, owner, portMember, live⟩ := earlier
    change X ∈ (Q.steps.map oldPiece).take i at before
    rw [← List.map_take] at before
    obtain ⟨sa, inTake, rfl⟩ := List.mem_map.mp before
    have same := equiv sa (List.mem_of_mem_take inTake)
    refine ⟨newPiece sa, ?_, same.atoms_eq ▸ atom, owner, same.atoms_eq ▸ portMember, ?_⟩
    · change newPiece sa ∈ (Q.steps.map newPiece).take i
      rw [← List.map_take]
      exact List.mem_map.mpr ⟨sa, inTake, rfl⟩
    · rw [← same.portForm_eq portMember]
      exact live
  have transport (i : ℕ) (sa : Finset M.Atom × Finset M.Atom)
      (atIndex : Q.steps[i]? = some sa)
      (good : ctx.IsGood (pieces.take i) (oldPiece sa)) :
      ctx.IsGood (rebased.take i) (newPiece sa) := by
    have member : sa ∈ Q.steps := List.mem_of_getElem? atIndex
    exact choice_three_good_equiv ctx (equiv sa member) (normal sa member)
      (pieces.take i) (rebased.take i) (prior i) good
  refine ⟨transport, ?_⟩
  have lengthEq : pieces.length = rebased.length := by
    change (Q.steps.map oldPiece).length = (Q.steps.map newPiece).length
    simp only [List.length_map]
  unfold GoodnessContext.goodCount
  rw [lengthEq]
  simp only [← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro i _ counted
  simp only [decide_eq_true_eq] at counted ⊢
  obtain ⟨X, atIndex, good⟩ := counted
  change (Q.steps.map oldPiece)[i]? = some X at atIndex
  rw [List.getElem?_map] at atIndex
  obtain ⟨sa, originalIndex, rfl⟩ := Option.map_eq_some_iff.mp atIndex
  refine ⟨newPiece sa, ?_, transport i sa originalIndex good⟩
  change (Q.steps.map newPiece)[i]? = some (newPiece sa)
  simp only [List.getElem?_map, originalIndex, Option.map_some]

/-- Construct the same rebased original Run and retain its contextual
Choice3 credit together with the exact endpoint, step list and Four count. -/
theorem q1217_selected_original_run_good_rebase
    {M : RawIncidence} (path : M.LinePathWellFormed)
    {S H : Finset M.Atom} {G : Finset (Finset M.Atom)}
    (family : M.proposition1218StageThreeSelectFamily S H G)
    (terminal : M.proposition1218StageThreeSelectTerminal S H G)
    {A : Finset M.Atom} (part : A ∈ G)
    {R : Finset M.Atom} (removed : R ⊆ (G.erase A).biUnion id)
    (Q : M.proposition1217Run) (start : Q.start = S) (finished : Q.remaining = S \ A)
    (cuts : ∀ sa ∈ Q.steps, sa.2 ⊆ A)
    (normal : ∀ sa ∈ Q.steps,
      ((CutComponent.remainderOf M sa.1).piece sa.2).IsTwo ∨
      ((CutComponent.remainderOf M sa.1).piece sa.2).IsThree ∨
      ((CutComponent.remainderOf M sa.1).piece sa.2).IsFour ∨
      ((CutComponent.remainderOf M sa.1).piece sa.2).IsThirtyThreeA)
    {d : ℕ} (ctx : GoodnessContext d M) :
    let pieces := Q.steps.map (fun sa => (CutComponent.remainderOf M sa.1).piece sa.2)
    ∃ Q' : M.proposition1217Run,
      Q'.start = S \ R ∧ Q'.remaining = (S \ A) \ R ∧
      Q'.steps = Q.steps.map (fun sa => (sa.1 \ R, sa.2)) ∧ Q'.fourCount = Q.fourCount ∧
      let rebased := Q'.steps.map (fun sa => (CutComponent.remainderOf M sa.1).piece sa.2)
      (∀ (i : ℕ) (sa : Finset M.Atom × Finset M.Atom), Q.steps[i]? = some sa →
        ctx.IsGood (pieces.take i) ((CutComponent.remainderOf M sa.1).piece sa.2) →
        ctx.IsGood (rebased.take i) ((CutComponent.remainderOf M (sa.1 \ R)).piece sa.2)) ∧
      ctx.goodCount pieces ≤ ctx.goodCount rebased := by
  intro pieces
  obtain ⟨Q', start', finished', steps', four', _shapeReader⟩ :=
    p1218_selectTerminal_original_run_rebase path family terminal part removed Q start finished
  have startInside : Q.start ⊆ S := by
    simpa only [start] using (Finset.Subset.refl S)
  have credit := q1217_selected_original_good_rebase path family terminal part removed
    Q startInside cuts normal ctx
  refine ⟨Q', start', finished', steps', four', ?_⟩
  intro rebased
  simpa only [pieces, rebased, steps', List.map_map, Function.comp_def] using credit

end Boltzmann.HardSphere

module

public import Boltzmann.Estimates.Prop97ActualRawPairGoodFortyFour
public import Boltzmann.Estimates.Prop1217ActualUniformExceptionRunBudget
public import Boltzmann.Molecule.Section14GoodCountConcatenation
public import Boltzmann.Molecule.Cutting.Prop123Run
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop1217CompletedOriginalChoiceOneRunSourceClauses
public import Boltzmann.Estimates.Prop1217CompletedOriginalFamilyChoiceOneRunSourceClauses
public import Boltzmann.Estimates.Prop1217OriginalComponentChoiceOneTallySourceClauses

/-!
# The actual One ledger pays its selected components on the same context

Each recorded block starts with its original selected pair. Terminal SELECT
isolation retains that pair's actual port forms and fixed remainder after the
earlier blocks have been removed. Its Good44 clause therefore holds on the
unchanged support. Chronological good-count concatenation pays the literal
ledger once; no new pair, Run, state or splitting is selected here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem equivalent_two_after_fixing {M : RawIncidence}
    {X Y : M.CutComponent} (same : X.Equiv Y) {k : M.Atom}
    (kept : k ∈ X.atoms) (f : M.Port) (old : X.IsTwoAfterFixing k f) :
    Y.IsTwoAfterFixing k f := by
  have fixed (p : M.Port) (member : p ∈ M.portsAtAtom k) :
      X.FixedAfterFixing k f p ↔ Y.FixedAfterFixing k f p := by
    have owner : M.portAtom p = k := (M.mem_portsAtAtom _ _).mp member
    have remains : M.portAtom p ∈ (X.remainder (X.atoms.erase k)).atoms := by
      change M.portAtom p ∈ X.atoms \ X.atoms.erase k
      rw [owner]
      exact Finset.mem_sdiff.mpr ⟨kept, fun erased => (Finset.mem_erase.mp erased).1 rfl⟩
    have form := (same.remainder (X.atoms.erase k)).portForm_eq remains
    unfold CutComponent.FixedAfterFixing
    rw [← same.atoms_eq]
    rw [form]
  obtain ⟨count, cSide, oNonserial⟩ := old
  refine ⟨?_, ?_, ?_⟩
  · have filters : (M.portsAtAtom k).filter (fun p => ¬ Y.FixedAfterFixing k f p) =
        (M.portsAtAtom k).filter (fun p => ¬ X.FixedAfterFixing k f p) := by
      apply Finset.filter_congr
      intro p member
      exact not_congr (fixed p member).symm
    rw [filters]
    exact count
  · intro kind
    rcases cSide kind with top | bottom
    · left
      intro p member marked
      exact top p member ((fixed p member).mpr marked)
    · right
      intro p member marked
      exact bottom p member ((fixed p member).mpr marked)
  · intro kind p member marked q member' marked' different
    exact oNonserial kind p member ((fixed p member).mpr marked)
      q member' ((fixed q member').mpr marked') different

private theorem equivalent_good_fortyFour {M : RawIncidence} {d : ℕ}
    (ctx : GoodnessContext d M) {X Y : M.CutComponent} (same : X.Equiv Y)
    (old : ctx.IsGoodFortyFour X) : ctx.IsGoodFortyFour Y := by
  obtain ⟨shape, n, n', different, atoms, e, e', free, owner, free', owner',
    becomes, nearX, nearV⟩ := old
  have atN : n ∈ X.atoms := by rw [atoms]; exact Finset.mem_insert_self _ _
  have atN' : n' ∈ X.atoms := by
    rw [atoms]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self n')
  have freeY : Y.IsFreePort e :=
    ⟨same.atoms_eq ▸ free.1, (same.portForm_eq free.1).symm.trans free.2⟩
  have freeY' : Y.IsFreePort e' :=
    ⟨same.atoms_eq ▸ free'.1, (same.portForm_eq free'.1).symm.trans free'.2⟩
  have becomesY : Y.BecomesThirtyThreeA n n' e e' := by
    rcases becomes with first | second
    · exact Or.inl (equivalent_two_after_fixing same atN' e' first)
    · exact Or.inr (equivalent_two_after_fixing same atN e second)
  exact ⟨same.isFortyFour_iff.mp shape, n, n', different,
    same.atoms_eq.symm.trans atoms, e, e', freeY, owner, freeY', owner',
    becomesY, nearX, nearV⟩

private theorem selected_head_equiv
    {M : RawIncidence} (path : M.LinePathWellFormed)
    {L : Finset M.Atom} {G : Finset (Finset M.Atom)}
    (family : M.proposition1218StageThreeSelectFamily Finset.univ L G)
    (terminal : M.proposition1218StageThreeSelectTerminal Finset.univ L G)
    {C : Finset M.Atom} (chosen : C ∈ G) {mask : Finset M.Atom}
    (removed : mask ⊆ (G.erase C).biUnion id) {pair : Finset M.Atom}
    (inside : pair ⊆ C) :
    ((CutComponent.remainderOf M Finset.univ).piece pair).Equiv
      ((CutComponent.remainderOf M (Finset.univ \ mask)).piece pair) := by
  refine ⟨rfl, ?_⟩
  intro p owner
  change (¬ M.SegmentIntact Finset.univ (M.portEdge p) ↔
    ¬ M.SegmentIntact (Finset.univ \ mask) (M.portEdge p))
  exact not_congr (p1218_selectTerminal_otherParts_port_isolation
    path family terminal chosen (Finset.subset_univ _) removed (inside owner)).1.symm

private theorem recorded_head_cons {α : Type*} (steps : List α) (first : α)
    (head : steps.head? = some first) : steps = first :: steps.tail := by
  cases recorded : steps with
  | nil => simp [recorded] at head
  | cons sa rest =>
    have equal : sa = first := by
      simpa only [recorded, List.head?_cons, Option.some.injEq] using head
    simp only [List.tail_cons, equal]

private theorem list_unit_credit {α : Type*} (credit : α → ℕ) (entries : List α)
    (paid : ∀ entry ∈ entries, 1 ≤ credit entry) :
    entries.length ≤ (entries.map credit).sum := by
  induction entries with
  | nil => exact Nat.le_refl 0
  | cons entry rest ih =>
    have first := paid entry (List.mem_cons_self)
    have after := ih (fun later member => paid later (List.mem_cons_of_mem _ member))
    simpa only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_comm] using
      Nat.add_le_add first after

/-- The actual selected One heads count as Good44 on this SAME whole
context after their recorded SELECT masks. The original ledger is used once. -/
theorem q97_actual_uniform_choice_one_goodCount (data : MoleculeData)
    (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (L : Finset data.incidence.Atom) {d : ℕ} (D : data.incidence.SplittingData d)
    (support : Set (Definition94Variables d data.incidence))
    (family : Finset (data.incidence.Atom × data.incidence.Atom)) (gamma : ℕ)
    (result : ActualUniformOriginalChoice13Runs data L D support family gamma) :
    result.selected.card ≤
      (GoodnessContext.mk D.eps support data.links data.layers :
        GoodnessContext d data.incidence).goodCount
        (result.one.steps.map fun sa =>
          (CutComponent.remainderOf data.incidence sa.1).piece sa.2) := by
  let ctx : GoodnessContext d data.incidence := ⟨D.eps, support, data.links, data.layers⟩
  let piece := fun sa : Finset data.incidence.Atom × Finset data.incidence.Atom =>
    (CutComponent.remainderOf data.incidence sa.1).piece sa.2
  let block := fun entry : data.incidence.BondComponent L × Finset data.incidence.Atom =>
    (result.oneParts entry.1).steps.map fun sa => piece (sa.1 \ entry.2, sa.2)
  have paid (entry : data.incidence.BondComponent L × Finset data.incidence.Atom)
      (member : entry ∈ result.ledger) : 1 ≤ ctx.goodCount (block entry) := by
    obtain ⟨selected, removed⟩ := result.ledgerMasks entry member
    have facts := result.pairFacts entry.1 selected
    have pairMember := facts.1
    obtain ⟨_present, _family, owners⟩ := result.fiberOwners entry.1 selected
    have inside : {(result.pair entry.1).1, (result.pair entry.1).2} ⊆
        data.incidence.componentOfClass L entry.1 := by
      intro atom inPair
      rcases Finset.mem_insert.mp inPair with first | second
      · rw [first]
        exact (owners _ pairMember).1
      · rw [Finset.mem_singleton.mp second]
        exact (owners _ pairMember).2
    have chosen : data.incidence.componentOfClass L entry.1 ∈
        result.selected.image (data.incidence.componentOfClass L) :=
      Finset.mem_image.mpr ⟨entry.1, selected, rfl⟩
    have same := selected_head_equiv wf.linePathWellFormed
      result.selectFamily result.selectTerminal chosen removed inside
    obtain ⟨different, e, e', owner, owner', shape, free, free', _regular,
      _regular', after, nearX, nearV⟩ := facts.2.1
    have originalGood : ctx.IsGoodFortyFour
        (data.incidence.pairPiece (result.pair entry.1).1 (result.pair entry.1).2) := by
      apply q97_actual_pair_goodFortyFour_of_raw_afterFixing wf.linePathWellFormed
        wf.parentAcyclic regular wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts
        ctx different owner owner' shape free free' after
      · intro state stateMember
        change dist (state.1 (data.incidence.portEdge e)).1
          (state.1 (data.incidence.portEdge e')).1 ≤ D.epsOneMinusUpsilon
        exact nearX state stateMember
      · intro state stateMember
        change dist (state.1 (data.incidence.portEdge e)).2
          (state.1 (data.incidence.portEdge e')).2 ≤ D.epsOneMinusUpsilon
        exact nearV state stateMember
    have actualGood : ctx.IsGoodFortyFour
        (piece (Finset.univ \ entry.2,
          {(result.pair entry.1).1, (result.pair entry.1).2})) :=
      equivalent_good_fortyFour ctx same originalGood
    have recorded := recorded_head_cons (result.oneParts entry.1).steps
      (Finset.univ, {(result.pair entry.1).1, (result.pair entry.1).2})
      facts.2.2.2.2.2.2.1
    have starts : block entry =
        piece (Finset.univ \ entry.2, {(result.pair entry.1).1, (result.pair entry.1).2}) ::
          ((result.oneParts entry.1).steps.tail.map fun sa => piece (sa.1 \ entry.2, sa.2)) := by
      dsimp only [block]
      exact congrArg (fun steps => steps.map fun sa => piece (sa.1 \ entry.2, sa.2)) recorded
    have counted := (ctx.mem_goodIndices_of_decomposition
      (l₁ := []) starts (Or.inr (Or.inr (Or.inr (Or.inl actualGood))))).1
    rw [ctx.goodCount_eq_card_goodIndices]
    exact Finset.card_pos.mpr ⟨0, counted⟩
  have count : result.ledger.length = result.selected.card := by
    calc
      result.ledger.length = (result.ledger.map Prod.fst).length := by
        simp only [List.length_map]
      _ = (result.ledger.map Prod.fst).toFinset.card :=
        (List.toFinset_card_of_nodup result.ledgerNodup).symm
      _ = result.selected.card := congrArg Finset.card result.ledgerComponents
  have output : result.one.steps.map piece = (result.ledger.map block).flatten := by
    rw [result.oneSteps, List.map_flatMap]
    simp only [List.map_map]
    exact List.flatMap_def
  change result.selected.card ≤ ctx.goodCount (result.one.steps.map piece)
  rw [output, ← count]
  have combined := section14_goodCount_flatten ctx (result.ledger.map block)
  rw [List.map_map] at combined
  exact (list_unit_credit (fun entry => ctx.goodCount (block entry)) result.ledger paid).trans
    combined

end
end Boltzmann.HardSphere

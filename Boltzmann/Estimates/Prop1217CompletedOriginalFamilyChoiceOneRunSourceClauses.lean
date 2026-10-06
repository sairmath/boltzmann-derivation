module

public import Boltzmann.Estimates.Prop1217CompletedOriginalChoiceOneRun
public import Boltzmann.Molecule.ActualPartialDeletionLiteralInput
public import Boltzmann.Estimates.Prop1217OriginalPairFamilyComponents
public import Boltzmann.Estimates.Prop1217OriginalLayerSelectedFamily
public import Boltzmann.Molecule.Cutting.Prop1218StageThreeOriginalRunRebase
public import Boltzmann.Molecule.Cutting.Prop1218StageOneRun
public import Mathlib.Data.List.Nodup
public import Boltzmann.Estimates.Prop1217CompletedOriginalFamilyChoiceOneRun
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop1217CompletedOriginalChoiceOneRunSourceClauses
public import Boltzmann.Estimates.Prop1217OriginalComponentChoiceOneTallySourceClauses

/-!
# One original Choice1 Run for the original primitive pair family

Use the original restricted-layer fibers and choose one actual strong
primitive pair in each nonempty fiber. Its actual Choice1 producer gives
the original local Run. Terminal SELECT isolation rebases those same Runs
and preserves their initial FortyFour pieces and zero Four cost.
The exact ledger records every original head and every mapped block.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

private theorem original_component_carrier_injective
    (M : RawIncidence) (L : Finset M.Atom) :
    Function.Injective (M.componentOfClass L) := by
  intro c c' same
  have here : (Quotient.out c).val ∈ M.componentOfClass L c :=
    (M.mem_componentOfClass L c _).mpr
      ⟨(Quotient.out c).property, Quotient.out_eq c⟩
  have there : (Quotient.out c).val ∈ M.componentOfClass L c' := same ▸ here
  obtain ⟨_inside, first⟩ := (M.mem_componentOfClass L c _).mp here
  obtain ⟨_inside', last⟩ := (M.mem_componentOfClass L c' _).mp there
  exact first.symm.trans last

private theorem list_eq_head_cons {α : Type*} (steps : List α) (first : α)
    (head : steps.head? = some first) : steps = first :: steps.tail := by
  cases recorded : steps with
  | nil => simp [recorded] at head
  | cons sa rest =>
      have equal : sa = first := by
        simpa only [recorded, List.head?_cons, Option.some.injEq] using head
      simp only [List.tail_cons, equal]

private theorem other_parts_fortyFour_iff
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular)
    {S H : Finset M.Atom} {G : Finset (Finset M.Atom)}
    (family : M.proposition1218StageThreeSelectFamily S H G)
    (terminal : M.proposition1218StageThreeSelectTerminal S H G)
    {A : Finset M.Atom} (part : A ∈ G)
    {D : Finset M.Atom} (removed : D ⊆ (G.erase A).biUnion id)
    {V C : Finset M.Atom} (inside : V ⊆ S) (cut : C ⊆ A) :
    M.PieceIsFortyFour (V \ D) C ↔ M.PieceIsFortyFour V C := by
  have equiv : ((CutComponent.remainderOf M V).piece C).Equiv
      ((CutComponent.remainderOf M (V \ D)).piece C) := by
    refine ⟨rfl, ?_⟩
    intro p owned
    change (¬ M.SegmentIntact V (M.portEdge p) ↔
      ¬ M.SegmentIntact (V \ D) (M.portEdge p))
    exact not_congr (p1218_selectTerminal_otherParts_port_isolation
      path family terminal part inside removed (cut owned)).1.symm
  exact (CutComponent.piece_remainderOf_isFortyFour_iff M path acyclic regular
    (V \ D) C).symm.trans (equiv.isFortyFour_iff.symm.trans
      (CutComponent.piece_remainderOf_isFortyFour_iff M path acyclic regular V C))

private theorem selected_choice_one_assemble
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (L : Finset M.Atom)
    (selected : Finset (M.BondComponent L)) :
    let carrier := M.componentOfClass L
    let G := selected.image carrier
    M.proposition1218StageThreeSelectFamily Finset.univ L G →
    M.proposition1218StageThreeSelectTerminal Finset.univ L G →
    ∀ Q : M.BondComponent L → M.proposition1217Run,
      (∀ c ∈ selected,
        (Q c).start = Finset.univ ∧ (Q c).remaining = Finset.univ \ carrier c ∧
        (Q c).fourCount = 0 ∧
        (Q c).steps.countP (fun sa => decide (M.PieceIsFortyFour sa.1 sa.2)) = 1 ∧
        (∀ sa ∈ (Q c).steps, sa.2 ⊆ carrier c) ∧
        (∀ sa ∈ (Q c).steps,
          (M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
            M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∨
            M.PieceIsFortyFour sa.1 sa.2)) →
      ∃ (ledger : List (M.BondComponent L × Finset M.Atom))
        (R : M.proposition1217Run),
        (ledger.map Prod.fst).toFinset = selected ∧
        (ledger.map Prod.fst).Nodup ∧
        (∀ entry ∈ ledger,
          entry.1 ∈ selected ∧ entry.2 ⊆ (G.erase (carrier entry.1)).biUnion id) ∧
        R.start = Finset.univ ∧ R.remaining = Finset.univ \ G.biUnion id ∧
        R.fourCount = 0 ∧
        R.steps.countP (fun sa => decide (M.PieceIsFortyFour sa.1 sa.2)) = selected.card ∧
        R.steps = ledger.flatMap (fun entry =>
          (Q entry.1).steps.map (fun sa => (sa.1 \ entry.2, sa.2))) ∧
        (∀ sa ∈ R.steps, sa.2 ⊆ G.biUnion id) ∧
        (∀ sa ∈ R.steps,
          (M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
            M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∨
            M.PieceIsFortyFour sa.1 sa.2) := by
  classical
  intro carrier G family terminal Q parts
  have injective : Function.Injective carrier := original_component_carrier_injective M L
  have assemble (K : Finset (M.BondComponent L)) : K ⊆ selected →
      ∃ (ledger : List (M.BondComponent L × Finset M.Atom))
        (R : M.proposition1217Run),
        (ledger.map Prod.fst).toFinset = K ∧
        (ledger.map Prod.fst).Nodup ∧
        (∀ entry ∈ ledger, entry.1 ∈ K ∧ entry.2 ⊆ (G.erase (carrier entry.1)).biUnion id) ∧
        R.start = Finset.univ ∧ R.remaining = Finset.univ \ (K.image carrier).biUnion id ∧
        R.fourCount = 0 ∧
        R.steps.countP (fun sa => decide (M.PieceIsFortyFour sa.1 sa.2)) = K.card ∧
        R.steps = ledger.flatMap (fun entry =>
          (Q entry.1).steps.map (fun sa => (sa.1 \ entry.2, sa.2))) ∧
        (∀ sa ∈ R.steps, sa.2 ⊆ (K.image carrier).biUnion id) ∧
        (∀ sa ∈ R.steps,
          (M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
            M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∨
            M.PieceIsFortyFour sa.1 sa.2) := by
    induction K using Finset.induction_on with
    | empty =>
        intro _
        refine ⟨[], M.p1218_emptyRun Finset.univ, by simp, by simp, ?_, rfl, ?_, ?_, ?_,
          rfl, ?_, ?_⟩
        · intro entry member
          simp at member
        · simp [p1218_emptyRun, proposition1217Run.remaining, proposition1217Remaining]
        · simp [p1218_emptyRun, proposition1217Run.fourCount]
        · simp [p1218_emptyRun]
        · intro sa member
          simp only [p1218_emptyRun, List.not_mem_nil] at member
        · intro sa member
          simp only [p1218_emptyRun, List.not_mem_nil] at member
    | @insert c K fresh ih =>
        intro inside
        have chosen : c ∈ selected := inside (Finset.mem_insert_self c K)
        have restInside : K ⊆ selected := fun _ member =>
          inside (Finset.mem_insert_of_mem member)
        obtain ⟨ledger, P, pLedger, pNodup, pMasks, pStart, pEnd, pFour, pCount,
          pSteps, pCuts, pRaw⟩ := ih restInside
        let D := (K.image carrier).biUnion id
        have part : carrier c ∈ G := Finset.mem_image.mpr ⟨c, chosen, rfl⟩
        have removed : D ⊆ (G.erase (carrier c)).biUnion id := by
          intro a member
          obtain ⟨B, inImage, inB⟩ := Finset.mem_biUnion.mp member
          obtain ⟨c', inK, equal⟩ := Finset.mem_image.mp inImage
          have different : B ≠ carrier c := by
            intro same
            exact fresh ((injective (equal.trans same)) ▸ inK)
          exact Finset.mem_biUnion.mpr
            ⟨B, Finset.mem_erase.mpr
              ⟨different, Finset.mem_image.mpr ⟨c', restInside inK, equal⟩⟩, inB⟩
        obtain ⟨qStart, qEnd, qFour, qCount, qCuts, qRaw⟩ := parts c chosen
        obtain ⟨Q', start', end', steps', four', normalReader⟩ :=
          p1218_selectTerminal_original_run_rebase path family terminal part removed
            (Q c) qStart qEnd
        have fortyReader (sa : Finset M.Atom × Finset M.Atom) (member : sa ∈ (Q c).steps) :
            M.PieceIsFortyFour (sa.1 \ D) sa.2 ↔ M.PieceIsFortyFour sa.1 sa.2 :=
          other_parts_fortyFour_iff path acyclic regular family terminal part removed
            (Finset.subset_univ _) (qCuts sa member)
        have count' : Q'.steps.countP
            (fun sa => decide (M.PieceIsFortyFour sa.1 sa.2)) = 1 := by
          calc
            _ = (Q c).steps.countP (fun sa => decide (M.PieceIsFortyFour sa.1 sa.2)) := by
              rw [steps', List.countP_map]
              apply List.countP_congr
              intro sa member
              simpa only [Function.comp_apply, decide_eq_true_eq] using fortyReader sa member
            _ = 1 := qCount
        have middle : Q'.start = P.remaining := start'.trans pEnd.symm
        have absent : c ∉ ledger.map Prod.fst := by
          intro member
          apply fresh
          rw [← pLedger]
          exact List.mem_toFinset.mpr member
        refine ⟨ledger ++ [(c, D)], P.appendRun Q' middle, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_⟩
        · simp [List.map_append, pLedger]
        · simp only [List.map_append, List.map_cons, List.map_nil]
          simpa only [List.concat_eq_append] using List.Nodup.concat absent pNodup
        · intro entry member
          rcases List.mem_append.mp member with old | new
          · exact ⟨Finset.mem_insert_of_mem (pMasks entry old).1, (pMasks entry old).2⟩
          · have equal : entry = (c, D) := List.mem_singleton.mp new
            subst entry
            exact ⟨Finset.mem_insert_self c K, removed⟩
        · exact (P.appendRun_start Q' middle).trans pStart
        · rw [P.appendRun_remaining Q' middle, end', Finset.image_insert,
            Finset.biUnion_insert]
          ext a
          simp only [D, Finset.mem_sdiff, Finset.mem_union]
          tauto
        · rw [P.appendRun_fourCount Q' middle, pFour, four', qFour]
        · change (P.steps ++ Q'.steps).countP
              (fun sa => decide (M.PieceIsFortyFour sa.1 sa.2)) = (insert c K).card
          rw [List.countP_append, pCount, count', Finset.card_insert_of_notMem fresh]
        · change P.steps ++ Q'.steps = _
          rw [List.flatMap_append]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
          rw [pSteps, steps']
        · intro sa member
          change sa ∈ P.steps ++ Q'.steps at member
          rw [Finset.image_insert, Finset.biUnion_insert]
          rcases List.mem_append.mp member with old | rebased
          · exact fun a cut => Finset.mem_union_right (carrier c) (pCuts sa old cut)
          · rw [steps'] at rebased
            obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp rebased
            exact fun a cut => Finset.mem_union_left _ (qCuts old oldMember cut)
        · intro sa member
          change sa ∈ P.steps ++ Q'.steps at member
          rcases List.mem_append.mp member with old | rebased
          · exact pRaw sa old
          · rw [steps'] at rebased
            obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp rebased
            rcases qRaw old oldMember with normal | forty
            · exact Or.inl ((normalReader old oldMember).mpr normal)
            · exact Or.inr ((fortyReader old oldMember).mpr forty)
  exact assemble selected (Finset.Subset.refl selected)

/-- Choose one real pair in each original physical fiber, generate its
actual Choice1 Run, and assemble the same Runs on the original incidence.
The exact selected-component count is the actual FortyFour counter.
Each ledger entry retains its original pair and its rebased head. -/
theorem q1217_completed_original_family_choice_one_run_of_source_forests
    (M N : LabeledMolecule)
    (sourceForests : ∀ ell : AtomLayer M.data.layers.bounds,
      M.data.ExactLayerClusterGraphIsForest M.wellFormed ell)
    (trace : ODeletionPrefix M.data N.data)
    (layer : AtomLayer M.data.layers.bounds)
    (regular : N.data.incidence.IsRegular) (full : N.data.IsFull)
    (noTwo : N.data.incidence.NoTwoOvSegments)
    {d : ℕ} (D : N.data.incidence.SplittingData d)
    (family : Finset (N.data.incidence.Atom × N.data.incidence.Atom))
    (onLayer : ∀ pr ∈ family,
      N.data.layers.atomLayer pr.1 = AtomLayer.cast trace.bounds_eq layer)
    (evidence : ∀ pr ∈ family,
      N.data.incidence.definition124IsStronglyDegenerate N.data.layers D pr.1 pr.2 ∧
      N.data.incidence.PrimitivePair N.data.layers pr.1 pr.2 ∧
      (GoodnessContext.mk D.eps {((fun e => (D.x e, D.v e)), D.t)} N.data.links N.data.layers :
        GoodnessContext d N.data.incidence).ChoiceThreePortPair pr.1 pr.2) :
    let L := N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)
    let Component := N.data.incidence.BondComponent L
    let carrier := N.data.incidence.componentOfClass L
    let ctx : GoodnessContext d N.data.incidence :=
      ⟨D.eps, {((fun e => (D.x e, D.v e)), D.t)}, N.data.links, N.data.layers⟩
    ∃ (selected : Finset Component)
      (fiber : Component → Finset (N.data.incidence.Atom × N.data.incidence.Atom))
      (pair : Component → N.data.incidence.Atom × N.data.incidence.Atom)
      (runs : Component → N.data.incidence.proposition1217Run)
      (ledger : List (Component × Finset N.data.incidence.Atom))
      (R : N.data.incidence.proposition1217Run),
      family.card = ∑ c ∈ selected, (fiber c).card ∧
      (∀ c ∈ selected, (fiber c).Nonempty ∧ fiber c ⊆ family ∧
        ∀ pr ∈ fiber c, pr.1 ∈ carrier c ∧ pr.2 ∈ carrier c) ∧
      (∀ pr ∈ family, ∃ c ∈ selected, pr ∈ fiber c) ∧
      (∀ c c', c ≠ c' → Disjoint (fiber c) (fiber c')) ∧
      (∀ c ∈ selected,
        pair c ∈ fiber c ∧
        N.data.incidence.definition124IsStronglyDegenerate N.data.layers D (pair c).1 (pair c).2 ∧
        N.data.incidence.PrimitivePair N.data.layers (pair c).1 (pair c).2 ∧
        ctx.ChoiceThreePortPair (pair c).1 (pair c).2 ∧
        (runs c).start = Finset.univ ∧
        (runs c).remaining = Finset.univ \ carrier c ∧
        (runs c).fourCount = 0 ∧
        (runs c).steps.head? = some (Finset.univ, {(pair c).1, (pair c).2}) ∧
        N.data.incidence.PieceIsFortyFour Finset.univ {(pair c).1, (pair c).2} ∧
        (runs c).steps.countP
          (fun sa => decide (N.data.incidence.PieceIsFortyFour sa.1 sa.2)) = 1 ∧
        (∀ sa ∈ (runs c).steps.tail, N.data.incidence.PieceIsTwo sa.1 sa.2 ∨
          N.data.incidence.PieceIsThree sa.1 sa.2 ∨ N.data.incidence.PieceIsFour sa.1 sa.2 ∨
          N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
        (∀ sa ∈ (runs c).steps, sa.2 ⊆ carrier c)) ∧
      let G := selected.image carrier
      G.card = selected.card ∧
      N.data.incidence.proposition1218StageThreeSelectFamily Finset.univ L G ∧
      N.data.incidence.proposition1218StageThreeSelectTerminal Finset.univ L G ∧
      (ledger.map Prod.fst).toFinset = selected ∧ (ledger.map Prod.fst).Nodup ∧
      (∀ entry ∈ ledger,
        entry.1 ∈ selected ∧ entry.2 ⊆ (G.erase (carrier entry.1)).biUnion id) ∧
      R.start = Finset.univ ∧ R.remaining = Finset.univ \ G.biUnion id ∧
      R.fourCount = 0 ∧
      R.steps.countP (fun sa => decide (N.data.incidence.PieceIsFortyFour sa.1 sa.2)) = selected.card ∧
      R.steps = ledger.flatMap (fun entry =>
        (runs entry.1).steps.map (fun sa => (sa.1 \ entry.2, sa.2))) ∧
      (∀ sa ∈ R.steps, sa.2 ⊆ G.biUnion id) ∧
      (∀ sa ∈ R.steps,
        (N.data.incidence.PieceIsTwo sa.1 sa.2 ∨ N.data.incidence.PieceIsThree sa.1 sa.2 ∨
          N.data.incidence.PieceIsFour sa.1 sa.2 ∨ N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∨
          N.data.incidence.PieceIsFortyFour sa.1 sa.2) ∧
      (∀ sa ∈ R.steps,
        (((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsTwo ∨
          ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsThree ∨
          ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsFour ∨
          ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsThirtyThreeA) ∨
          ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsFortyFour) ∧
      (∀ entry ∈ ledger,
        (Finset.univ \ entry.2, {(pair entry.1).1, (pair entry.1).2}) ∈ R.steps ∧
        N.data.incidence.PieceIsFortyFour (Finset.univ \ entry.2)
          {(pair entry.1).1, (pair entry.1).2} ∧
        ((CutComponent.remainderOf N.data.incidence (Finset.univ \ entry.2)).piece
          {(pair entry.1).1, (pair entry.1).2}).IsFortyFour) := by
  classical
  intro L Component carrier ctx
  let source := N.data.incidence
  obtain ⟨selected, fiber, cardinal, owners, covers, disjoint⟩ :=
    q1217_original_pair_family_components N.data N.wellFormed
      (AtomLayer.cast trace.bounds_eq layer) family onLayer (fun pr mem => (evidence pr mem).2.1)
  have localRuns (c : Component) :
      ∃ (pr : source.Atom × source.Atom) (Q : source.proposition1217Run), c ∈ selected →
        pr ∈ fiber c ∧ Q.start = Finset.univ ∧ Q.remaining = Finset.univ \ carrier c ∧
        Q.fourCount = 0 ∧ Q.steps.head? = some (Finset.univ, {pr.1, pr.2}) ∧
        source.PieceIsFortyFour Finset.univ {pr.1, pr.2} ∧
        Q.steps.countP (fun sa => decide (source.PieceIsFortyFour sa.1 sa.2)) = 1 ∧
        (∀ sa ∈ Q.steps.tail, source.PieceIsTwo sa.1 sa.2 ∨ source.PieceIsThree sa.1 sa.2 ∨
          source.PieceIsFour sa.1 sa.2 ∨ source.PieceIsThirtyThreeA sa.1 sa.2) ∧
        (∀ sa ∈ Q.steps, sa.2 ⊆ carrier c) := by
    by_cases hc : c ∈ selected
    · obtain ⟨pr, prMember⟩ := (owners c hc).1
      obtain ⟨firstIn, secondIn⟩ := (owners c hc).2.2 pr prMember
      have physical := evidence pr ((owners c hc).2.1 prMember)
      obtain ⟨_nativeN, _nativeN', _T, Q, _firstRead, _secondRead, _tStart, _good,
        _tFour, _t44, _noB, _tHead, qStart, qEnd, _steps, _sameFour, qFour, qHead,
        q44, _component44, qCount, qTail, _componentTail, qCuts, _operation⟩ :=
        q1217_original_component_choice_one_run_of_source_forests M N sourceForests trace
          (AtomLayer.cast trace.bounds_eq layer) c regular full noTwo D
          pr.1 pr.2 firstIn secondIn physical.1 physical.2.1
      exact ⟨pr, Q, fun _ => ⟨prMember, qStart, qEnd, qFour, qHead, q44, qCount, qTail, qCuts⟩⟩
    · exact ⟨((Quotient.out c).val, (Quotient.out c).val),
        source.p1218_emptyRun Finset.univ, fun selected => (hc selected).elim⟩
  choose pair runs runFacts using localRuns
  let G := selected.image carrier
  have injective : Function.Injective carrier := original_component_carrier_injective source L
  have cardG : G.card = selected.card := Finset.card_image_of_injective selected injective
  have selectFamily := q1217_original_layer_selected_selectFamily N.data N.wellFormed
    (AtomLayer.cast trace.bounds_eq layer) selected
  have selectTerminal := q1217_original_layer_selected_selectTerminal N.data N.wellFormed
    (AtomLayer.cast trace.bounds_eq layer) selected
  have parts : ∀ c ∈ selected,
      (runs c).start = Finset.univ ∧ (runs c).remaining = Finset.univ \ carrier c ∧
      (runs c).fourCount = 0 ∧
      (runs c).steps.countP (fun sa => decide (source.PieceIsFortyFour sa.1 sa.2)) = 1 ∧
      (∀ sa ∈ (runs c).steps, sa.2 ⊆ carrier c) ∧
      (∀ sa ∈ (runs c).steps,
        (source.PieceIsTwo sa.1 sa.2 ∨ source.PieceIsThree sa.1 sa.2 ∨
          source.PieceIsFour sa.1 sa.2 ∨ source.PieceIsThirtyThreeA sa.1 sa.2) ∨
          source.PieceIsFortyFour sa.1 sa.2) := by
    intro c hc
    obtain ⟨_prMember, start, finished, four, head, forty, count, tail, cuts⟩ := runFacts c hc
    refine ⟨start, finished, four, count, cuts, ?_⟩
    intro sa stepMember
    rw [list_eq_head_cons (runs c).steps (Finset.univ, {(pair c).1, (pair c).2}) head] at stepMember
    rcases List.mem_cons.mp stepMember with same | member
    · subst sa
      exact Or.inr forty
    · exact Or.inl (tail sa member)
  obtain ⟨ledger, R, ledgerSet, ledgerNodup, masks, rStart, rEnd, rFour, rCount,
    recorded, rCuts, rRaw⟩ :=
    selected_choice_one_assemble N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic
      regular L selected selectFamily selectTerminal runs parts
  have pairFacts : ∀ c ∈ selected,
      pair c ∈ fiber c ∧
      source.definition124IsStronglyDegenerate N.data.layers D (pair c).1 (pair c).2 ∧
      source.PrimitivePair N.data.layers (pair c).1 (pair c).2 ∧
      ctx.ChoiceThreePortPair (pair c).1 (pair c).2 ∧
      (runs c).start = Finset.univ ∧ (runs c).remaining = Finset.univ \ carrier c ∧
      (runs c).fourCount = 0 ∧
      (runs c).steps.head? = some (Finset.univ, {(pair c).1, (pair c).2}) ∧
      source.PieceIsFortyFour Finset.univ {(pair c).1, (pair c).2} ∧
      (runs c).steps.countP (fun sa => decide (source.PieceIsFortyFour sa.1 sa.2)) = 1 ∧
      (∀ sa ∈ (runs c).steps.tail, source.PieceIsTwo sa.1 sa.2 ∨
        source.PieceIsThree sa.1 sa.2 ∨ source.PieceIsFour sa.1 sa.2 ∨
        source.PieceIsThirtyThreeA sa.1 sa.2) ∧
      (∀ sa ∈ (runs c).steps, sa.2 ⊆ carrier c) := by
    intro c hc
    obtain ⟨prMember, start, finished, four, head, forty, count, tail, cuts⟩ := runFacts c hc
    have physical := evidence (pair c) ((owners c hc).2.1 prMember)
    exact ⟨prMember, physical.1, physical.2.1, physical.2.2, start, finished, four, head,
      forty, count, tail, cuts⟩
  have componentShapes : ∀ sa ∈ R.steps,
      (((CutComponent.remainderOf source sa.1).piece sa.2).IsTwo ∨
        ((CutComponent.remainderOf source sa.1).piece sa.2).IsThree ∨
        ((CutComponent.remainderOf source sa.1).piece sa.2).IsFour ∨
        ((CutComponent.remainderOf source sa.1).piece sa.2).IsThirtyThreeA) ∨
        ((CutComponent.remainderOf source sa.1).piece sa.2).IsFortyFour := by
    intro sa stepMember
    rcases rRaw sa stepMember with normal | forty
    · apply Or.inl
      rcases normal with two | three | four | pairA
      · exact Or.inl ((CutComponent.piece_remainderOf_isTwo_iff source
          N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular sa.1 sa.2).mpr two)
      · exact Or.inr (Or.inl ((CutComponent.piece_remainderOf_isThree_iff source
          N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular sa.1 sa.2).mpr three))
      · exact Or.inr (Or.inr (Or.inl ((CutComponent.piece_remainderOf_isFour_iff source
          N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular sa.1 sa.2).mpr four)))
      · exact Or.inr (Or.inr (Or.inr ((CutComponent.piece_remainderOf_isThirtyThreeA_iff source
          N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular sa.1 sa.2).mpr pairA)))
    · exact Or.inr ((CutComponent.piece_remainderOf_isFortyFour_iff source
        N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular sa.1 sa.2).mpr forty)
  have heads : ∀ entry ∈ ledger,
      (Finset.univ \ entry.2, {(pair entry.1).1, (pair entry.1).2}) ∈ R.steps ∧
      source.PieceIsFortyFour (Finset.univ \ entry.2) {(pair entry.1).1, (pair entry.1).2} ∧
      ((CutComponent.remainderOf source (Finset.univ \ entry.2)).piece
        {(pair entry.1).1, (pair entry.1).2}).IsFortyFour := by
    intro entry entryMember
    obtain ⟨hc, removed⟩ := masks entry entryMember
    obtain ⟨_prMember, _start, _finished, _four, head, forty, _count, _tail, cuts⟩ :=
      runFacts entry.1 hc
    have headMember : (Finset.univ, {(pair entry.1).1, (pair entry.1).2}) ∈ (runs entry.1).steps := by
      rw [list_eq_head_cons (runs entry.1).steps _ head]
      exact List.mem_cons_self
    have part : carrier entry.1 ∈ G := Finset.mem_image.mpr ⟨entry.1, hc, rfl⟩
    have actual44 : source.PieceIsFortyFour (Finset.univ \ entry.2)
        {(pair entry.1).1, (pair entry.1).2} :=
      (other_parts_fortyFour_iff N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic
        regular selectFamily selectTerminal part removed (Finset.Subset.refl _)
        (cuts _ headMember)).mpr forty
    refine ⟨?_, actual44, ?_⟩
    · rw [recorded]
      apply List.mem_flatMap.mpr
      refine ⟨entry, entryMember, ?_⟩
      exact List.mem_map.mpr ⟨(Finset.univ, {(pair entry.1).1, (pair entry.1).2}), headMember, rfl⟩
    · exact (CutComponent.piece_remainderOf_isFortyFour_iff source
        N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular
        (Finset.univ \ entry.2) {(pair entry.1).1, (pair entry.1).2}).mpr actual44
  refine ⟨selected, fiber, pair, runs, ledger, R, cardinal, owners, covers, disjoint, pairFacts, ?_⟩
  intro _G
  exact ⟨cardG, selectFamily, selectTerminal, ledgerSet, ledgerNodup, masks, rStart, rEnd,
    rFour, rCount, recorded, rCuts, rRaw, componentShapes, heads⟩


end Boltzmann.HardSphere

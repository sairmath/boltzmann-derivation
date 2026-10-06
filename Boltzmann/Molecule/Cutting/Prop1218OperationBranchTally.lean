module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoLowerReplay
public import Boltzmann.Molecule.Cutting.UpRunSequence

/-!
# Original Tally from an actual elementary operation branch

Serialize the final components of a genuine legal operation branch from
an original remainder. Intermediate components need not be elementary:
raw serial steps preserve their exact component data and free-before-fixed
order. The actual final elementary classification then gives an original
complete Tally. This does not produce a Stage 4 or MAINUD execution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

private theorem operation_cutAt_raw_serial
    (S : Finset M.Atom) (mol : M.CutMolecule)
    (steps : List (Finset M.Atom × Finset M.Atom))
    (same : List.Forall₂
      (fun C sa => C = (CutComponent.remainderOf M sa.1).piece sa.2) mol steps)
    (pieces : ∀ sa ∈ steps, sa.2.Nonempty ∧ sa.2 ⊆ sa.1)
    (chain : steps.IsChain fun sa sb => sb.1 = sa.1 \ sa.2)
    (head : ∀ sa ∈ steps.head?, sa.1 = S)
    (complete : M.proposition1217Remaining S steps = ∅)
    (i : ℕ) (B : Finset M.Atom) (legal : mol.LegalCut i B) :
    ∃ steps',
      List.Forall₂
        (fun C sa => C = (CutComponent.remainderOf M sa.1).piece sa.2)
        (mol.cutAt i B) steps' ∧
      (∀ sa ∈ steps', sa.2.Nonempty ∧ sa.2 ⊆ sa.1) ∧
      (steps'.IsChain fun sa sb => sb.1 = sa.1 \ sa.2) ∧
      (∀ sa ∈ steps'.head?, sa.1 = S) ∧
      M.proposition1217Remaining S steps' = ∅ := by
  classical
  induction i generalizing S mol steps with
  | zero =>
      rcases legal with ⟨C, hC, hB⟩
      cases mol with
      | nil => simp at hC
      | cons D ds =>
          have hDC : D = C := by
            simpa only [List.getElem?_cons_zero, Option.some.injEq] using hC
          subst C
          rcases List.forall₂_cons_left_iff.mp same with
            ⟨sa, ss, hD, htail, rfl⟩
          rcases sa with ⟨T, A⟩
          have hT : T = S := head (T, A) rfl
          subst T
          have hDA : D.atoms = A :=
            congrArg (fun C : M.CutComponent => C.atoms) hD
          have hBA : B ⊆ A := by simpa only [hDA] using hB
          have hAnon : A.Nonempty := (pieces (S, A) (List.mem_cons_self)).1
          have hAS : A ⊆ S := (pieces (S, A) (List.mem_cons_self)).2
          have tailPieces : ∀ sa ∈ ss, sa.2.Nonempty ∧ sa.2 ⊆ sa.1 := by
            intro sa hsa
            exact pieces sa (List.mem_cons_of_mem _ hsa)
          have tailChain : ss.IsChain fun sa sb => sb.1 = sa.1 \ sa.2 :=
            (List.isChain_cons.mp chain).2
          have tailHead : ∀ sa ∈ ss.head?, sa.1 = S \ A :=
            (List.isChain_cons.mp chain).1
          have tailComplete : M.proposition1217Remaining (S \ A) ss = ∅ := complete
          by_cases hBempty : B = ∅
          · subst B
            have hrem : D.remainder ∅ = D := by
              calc
                D.remainder ∅ =
                    ((CutComponent.remainderOf M S).piece A).remainder ∅ :=
                  congrArg (fun C : M.CutComponent => C.remainder ∅) hD
                _ = (CutComponent.remainderOf M S).piece A := by
                  rw [CutComponent.piece_remainder_comm,
                    CutComponent.remainder_remainderOf]
                  simp only [Finset.sdiff_empty]
                _ = D := hD.symm
            have hcut : CutMolecule.cutAt (D :: ds) 0 ∅ = D :: ds := by
              rw [CutMolecule.cutAt_eq_append (D :: ds) (i := 0) (C := D) rfl ∅,
                CutMolecule.optional_of_eq (D.piece ∅) rfl, hrem,
                CutMolecule.optional_of_ne D (by rw [hDA]; exact hAnon.ne_empty)]
              simp only [List.take_zero, List.drop_succ_cons, List.drop_zero,
                List.nil_append, List.cons_append]
            refine ⟨(S, A) :: ss, ?_, pieces, chain, head, complete⟩
            rw [hcut]
            exact same
          · by_cases hrest : A \ B = ∅
            · have hAB : A ⊆ B := Finset.sdiff_eq_empty_iff_subset.mp hrest
              have hBAeq : B = A := Finset.Subset.antisymm hBA hAB
              subst B
              have hpiece : D.piece A = D := by
                calc
                  D.piece A = ((CutComponent.remainderOf M S).piece A).piece A :=
                    congrArg (fun C : M.CutComponent => C.piece A) hD
                  _ = (CutComponent.remainderOf M S).piece A := rfl
                  _ = D := hD.symm
              have hcut : CutMolecule.cutAt (D :: ds) 0 A = D :: ds := by
                rw [CutMolecule.cutAt_eq_append_of_all (D :: ds) (i := 0) (C := D) rfl
                  hAnon.ne_empty (by rw [hDA, Finset.sdiff_self]), hpiece]
                simp only [List.take_zero, List.drop_succ_cons, List.drop_zero,
                  List.nil_append, List.cons_append]
              refine ⟨(S, A) :: ss, ?_, pieces, chain, head, complete⟩
              rw [hcut]
              exact same
            · have differenceLaw : (S \ B) \ (A \ B) = S \ A := by
                ext a
                constructor
                · intro ha
                  rcases Finset.mem_sdiff.mp ha with ⟨haSB, hnot⟩
                  rcases Finset.mem_sdiff.mp haSB with ⟨haS, haNotB⟩
                  refine Finset.mem_sdiff.mpr ⟨haS, ?_⟩
                  intro haA
                  exact hnot (Finset.mem_sdiff.mpr ⟨haA, haNotB⟩)
                · intro ha
                  rcases Finset.mem_sdiff.mp ha with ⟨haS, haNotA⟩
                  refine Finset.mem_sdiff.mpr
                    ⟨Finset.mem_sdiff.mpr ⟨haS, fun haB => haNotA (hBA haB)⟩, ?_⟩
                  intro haAB
                  exact haNotA (Finset.mem_sdiff.mp haAB).1
              have hfree : D.piece B = (CutComponent.remainderOf M S).piece B := by
                calc
                  D.piece B = ((CutComponent.remainderOf M S).piece A).piece B :=
                    congrArg (fun C : M.CutComponent => C.piece B) hD
                  _ = (CutComponent.remainderOf M S).piece B := rfl
              have hfixed : D.remainder B =
                  (CutComponent.remainderOf M (S \ B)).piece (A \ B) := by
                calc
                  D.remainder B =
                      ((CutComponent.remainderOf M S).piece A).remainder B :=
                    congrArg (fun C : M.CutComponent => C.remainder B) hD
                  _ = (CutComponent.remainderOf M (S \ B)).piece (A \ B) := by
                    rw [CutComponent.piece_remainder_comm,
                      CutComponent.remainder_remainderOf]
              have hcut : CutMolecule.cutAt (D :: ds) 0 B = D.piece B :: D.remainder B :: ds := by
                rw [CutMolecule.cutAt_eq_append_of_proper (D :: ds) (i := 0) (C := D) rfl
                  hBempty (by rw [hDA]; exact hrest)]
                simp only [List.take_zero, List.drop_succ_cons, List.drop_zero,
                  List.nil_append, List.cons_append]
              refine ⟨(S, B) :: (S \ B, A \ B) :: ss, ?_, ?_, ?_, ?_, ?_⟩
              · rw [hcut]
                exact List.Forall₂.cons hfree (List.Forall₂.cons hfixed htail)
              · intro sa hsa
                rcases List.mem_cons.mp hsa with rfl | hsa
                · exact ⟨Finset.nonempty_iff_ne_empty.mpr hBempty,
                    fun a ha => hAS (hBA ha)⟩
                · rcases List.mem_cons.mp hsa with rfl | hsa
                  · refine ⟨Finset.nonempty_iff_ne_empty.mpr hrest, ?_⟩
                    intro a ha
                    exact Finset.mem_sdiff.mpr
                      ⟨hAS (Finset.mem_sdiff.mp ha).1, (Finset.mem_sdiff.mp ha).2⟩
                  · exact tailPieces sa hsa
              · have secondChain : ((S \ B, A \ B) :: ss).IsChain
                    (fun sa sb => sb.1 = sa.1 \ sa.2) := by
                  apply tailChain.cons
                  intro sa hsa
                  change sa.1 = (S \ B) \ (A \ B)
                  rw [differenceLaw]
                  exact tailHead sa hsa
                apply secondChain.cons
                intro sa hsa
                have heq : (S \ B, A \ B) = sa := Option.mem_some_iff.mp hsa
                cases heq
                rfl
              · intro sa hsa
                have heq : (S, B) = sa := Option.mem_some_iff.mp hsa
                cases heq
                rfl
              · change M.proposition1217Remaining ((S \ B) \ (A \ B)) ss = ∅
                rw [differenceLaw]
                exact tailComplete
  | succ i ih =>
      cases mol with
      | nil =>
          rcases legal with ⟨C, hC, _⟩
          simp at hC
      | cons C mol =>
          rcases List.forall₂_cons_left_iff.mp same with
            ⟨sa, ss, hC, htail, rfl⟩
          rcases sa with ⟨T, A⟩
          have hT : T = S := head (T, A) rfl
          subst T
          have tailPieces : ∀ sa ∈ ss, sa.2.Nonempty ∧ sa.2 ⊆ sa.1 := by
            intro sa hsa
            exact pieces sa (List.mem_cons_of_mem _ hsa)
          have tailChain : ss.IsChain fun sa sb => sb.1 = sa.1 \ sa.2 :=
            (List.isChain_cons.mp chain).2
          have tailHead : ∀ sa ∈ ss.head?, sa.1 = S \ A :=
            (List.isChain_cons.mp chain).1
          have tailComplete : M.proposition1217Remaining (S \ A) ss = ∅ := complete
          rcases legal with ⟨D, hD, hB⟩
          have hDtail : mol[i]? = some D := by
            simpa only [List.getElem?_cons_succ] using hD
          have tailLegal : CutMolecule.LegalCut mol i B := ⟨D, hDtail, hB⟩
          obtain ⟨ss', same', pieces', chain', head', complete'⟩ :=
            ih (S \ A) mol ss htail tailPieces tailChain tailHead tailComplete tailLegal
          have hcut : CutMolecule.cutAt (C :: mol) (i + 1) B =
              C :: CutMolecule.cutAt mol i B := by
            rw [CutMolecule.cutAt_eq_append (C :: mol) hD B,
              CutMolecule.cutAt_eq_append mol hDtail B]
            simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append]
          refine ⟨(S, A) :: ss', ?_, ?_, ?_, ?_, ?_⟩
          · rw [hcut]
            exact List.Forall₂.cons hC same'
          · intro sa hsa
            rcases List.mem_cons.mp hsa with rfl | hsa
            · exact pieces (S, A) (List.mem_cons_self)
            · exact pieces' sa hsa
          · exact chain'.cons head'
          · intro sa hsa
            have heq : (S, A) = sa := Option.mem_some_iff.mp hsa
            cases heq
            rfl
          · change M.proposition1217Remaining (S \ A) ss' = ∅
            exact complete'

private theorem operation_branch_raw_serial {X : Type} {t : OperationTree M X}
    (branch : OperationTree.Branch t) (S : Finset M.Atom)
    (s : OperationTree.State M X)
    (steps : List (Finset M.Atom × Finset M.Atom))
    (same : List.Forall₂
      (fun C sa => C = (CutComponent.remainderOf M sa.1).piece sa.2) s.molecule steps)
    (pieces : ∀ sa ∈ steps, sa.2.Nonempty ∧ sa.2 ⊆ sa.1)
    (chain : steps.IsChain fun sa sb => sb.1 = sa.1 \ sa.2)
    (head : ∀ sa ∈ steps.head?, sa.1 = S)
    (complete : M.proposition1217Remaining S steps = ∅)
    (legal : branch.Legal s) :
    ∃ steps',
      List.Forall₂
        (fun C sa => C = (CutComponent.remainderOf M sa.1).piece sa.2)
        (branch.run s).molecule steps' ∧
      (∀ sa ∈ steps', sa.2.Nonempty ∧ sa.2 ⊆ sa.1) ∧
      (steps'.IsChain fun sa sb => sb.1 = sa.1 \ sa.2) ∧
      (∀ sa ∈ steps'.head?, sa.1 = S) ∧
      M.proposition1217Remaining S steps' = ∅ := by
  induction branch generalizing s steps with
  | leaf => exact ⟨steps, same, pieces, chain, head, complete⟩
  | @cut i B next b ih =>
      obtain ⟨steps', same', pieces', chain', head', complete'⟩ :=
        operation_cutAt_raw_serial S s.molecule steps same pieces chain head complete
          i B legal.1
      exact ih ⟨s.molecule.cutAt i B, s.restriction⟩ steps'
        same' pieces' chain' head' complete' legal.2
  | @split n cases next j b ih =>
      exact ih ⟨s.molecule, s.restriction ∩ cases j⟩ steps
        same pieces chain head complete legal.2

private theorem operation_serial_tally
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (S : Finset M.Atom) (mol : M.CutMolecule)
    (steps : List (Finset M.Atom × Finset M.Atom))
    (same : List.Forall₂
      (fun C sa => C = (CutComponent.remainderOf M sa.1).piece sa.2) mol steps)
    (pieces : ∀ sa ∈ steps, sa.2.Nonempty ∧ sa.2 ⊆ sa.1)
    (chain : steps.IsChain fun sa sb => sb.1 = sa.1 \ sa.2)
    (head : ∀ sa ∈ steps.head?, sa.1 = S)
    (complete : M.proposition1217Remaining S steps = ∅)
    (elementary : ∀ C ∈ mol, C.IsElementary) :
    ∃ T : M.proposition1217Tally,
      T.start = S ∧
      List.Forall₂
        (fun C sa => C = (CutComponent.remainderOf M sa.1).piece sa.2) mol T.steps := by
  have transfer : (∀ C ∈ mol, C.IsElementary) →
      ∀ sa ∈ steps, M.PieceIsElementary sa.1 sa.2 := by
    clear pieces chain head complete elementary
    induction same with
    | nil => simp
    | @cons C sa mol steps equal _ ih =>
        intro all x hx
        rcases List.mem_cons.mp hx with hx | hx
        · subst x
          apply (CutComponent.piece_remainderOf_isElementary_iff M hpath hacyclic
            hreg sa.1 sa.2).mp
          rw [← equal]
          exact all C (by simp)
        · exact ih (fun D hD => all D (List.mem_cons_of_mem C hD)) x hx
  exact ⟨{ start := S
           steps := steps
           piece_subset := fun sa hsa => (pieces sa hsa).2
           elementary := transfer elementary
           chain := chain
           head := head
           complete := complete }, rfl, same⟩

/-- Serialize the final leaves of an actual legal cutting branch as original
elementary steps, preserving their order and complete component data. -/
theorem p1218_operationBranch_original_tally
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) {X : Type}
    (S : Finset M.Atom) (restriction : Set X)
    {t : OperationTree M X} (branch : OperationTree.Branch t)
    (legal : branch.Legal
      ⟨CutMolecule.optional (CutComponent.remainderOf M S), restriction⟩)
    (elementary : (branch.run
      ⟨CutMolecule.optional (CutComponent.remainderOf M S), restriction⟩).OnlyElementary) :
    ∃ T : M.proposition1217Tally,
      T.start = S ∧
      List.Forall₂
        (fun C sa => C = (CutComponent.remainderOf M sa.1).piece sa.2)
        (branch.run
          ⟨CutMolecule.optional (CutComponent.remainderOf M S), restriction⟩).molecule
        T.steps := by
  classical
  have initial : ∃ steps : List (Finset M.Atom × Finset M.Atom),
      List.Forall₂
        (fun C sa => C = (CutComponent.remainderOf M sa.1).piece sa.2)
        (CutMolecule.optional (CutComponent.remainderOf M S)) steps ∧
      (∀ sa ∈ steps, sa.2.Nonempty ∧ sa.2 ⊆ sa.1) ∧
      (steps.IsChain fun sa sb => sb.1 = sa.1 \ sa.2) ∧
      (∀ sa ∈ steps.head?, sa.1 = S) ∧
      M.proposition1217Remaining S steps = ∅ := by
    by_cases empty : S = ∅
    · subst S
      refine ⟨[], ?_, ?_, ?_, ?_, ?_⟩
      · rw [CutMolecule.optional_of_eq _ rfl]
        exact List.Forall₂.nil
      · simp
      · simp
      · simp
      · rfl
    · refine ⟨[(S, S)], ?_, ?_, ?_, ?_, ?_⟩
      · rw [CutMolecule.optional_of_ne _ empty]
        exact List.Forall₂.cons rfl List.Forall₂.nil
      · simpa using And.intro (Finset.nonempty_iff_ne_empty.mpr empty) (Finset.Subset.refl S)
      · simp
      · simp
      · simp [proposition1217Remaining]
  obtain ⟨steps, same, pieces, chain, head, complete⟩ := initial
  obtain ⟨steps', same', pieces', chain', head', complete'⟩ :=
    operation_branch_raw_serial branch S
      ⟨CutMolecule.optional (CutComponent.remainderOf M S), restriction⟩
      steps same pieces chain head complete legal
  exact operation_serial_tally hpath hacyclic hreg S _ steps'
    same' pieces' chain' head' complete' elementary

end Boltzmann.Molecule.RawIncidence

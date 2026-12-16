module

public import Boltzmann.Molecule.Cutting.Prop1218StageOneCleanup
public import Boltzmann.Molecule.Cutting.Prop122DownOne
public import Boltzmann.Molecule.Cutting.UpRunSequence

/-!
# Stage 4: an actual incoming fixed-upper DOWN branch

Fullness and the unique incoming surviving bond give the local no-bottom
condition. One native terminal DOWN reach constructs a legal cutting branch
on the fixed subset, retaining the literal free complement and its ports.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Fullness and a unique incoming boundary bond produce the local fixed-side DOWN condition. -/
theorem p1218_stageFour_incoming_noBottom
    (hpath : M.LinePathWellFormed)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed}
    {S A : Finset M.Atom} (inside : A ⊆ S)
    (full : M.r106IsFullIn S A) {e : M.BondEdge}
    (boundary : M.udIntactBondsBetween hbond S A (S \ A) = {e})
    (incoming : hbond.childAtom e ∈ A) :
    A.Nonempty ∧ (S \ A).Nonempty ∧ M.NoCBottomFixedEndIn A A := by
  classical
  have edgeMember : e ∈ M.udIntactBondsBetween hbond S A (S \ A) := by
    rw [boundary]
    exact Finset.mem_singleton_self e
  have parent : hbond.parentAtom e ∈ S \ A := by
    rcases ((M.ud_mem_udIntactBondsBetween hbond S A (S \ A) e).mp edgeMember).1 with
      direct | reverse
    · exact False.elim ((Finset.mem_sdiff.mp direct.2).2 incoming)
    · exact reverse.1
  let D : M.proposition1217UD :=
    ⟨S, S \ A, A, by
      ext a
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · exact fun member => member.elim (fun hs => hs.1) (fun ha => inside ha)
      · intro hs
        by_cases ha : a ∈ A
        · exact Or.inr ha
        · exact Or.inl ⟨hs, ha⟩,
      Finset.disjoint_left.mpr (fun _ hb ha => (Finset.mem_sdiff.mp hb).2 ha)⟩
  have noReverse : ∀ x ∈ D.lower, ∀ y ∈ D.upper, ¬ M.Parent x y := by
    intro x hx y hy relation
    obtain ⟨q, parentEq, childEq⟩ :=
      (hbond.parent_iff_exists_bondEdge x y).mp relation
    have qparent : hbond.parentAtom q ∈ A := by
      rw [← parentEq]
      exact hx
    have qchild : hbond.childAtom q ∈ S \ A := by
      rw [← childEq]
      exact hy
    have intact : M.SegmentIntact S q.1 :=
      M.r106_segmentIntact_of_parentVia_of_isFullIn hpath htop hbottom full
        (hbond.parentVia_endpoints q) qparent
    have member : q ∈ M.udIntactBondsBetween hbond S A (S \ A) :=
      (M.ud_mem_udIntactBondsBetween hbond S A (S \ A) q).mpr
        ⟨Or.inl ⟨qparent, qchild⟩, intact⟩
    rw [boundary] at member
    have equal : q = e := Finset.mem_singleton.mp member
    exact (Finset.mem_sdiff.mp qchild).2 (equal.symm ▸ incoming)
  have oldNoBottom : M.NoCBottomFixedEndIn S A := by
    intro p member kind side fixed
    have empty : M.fixedPortsIn S (M.portAtom p) = ∅ :=
      (M.r106_degreeIn_eq_four_iff_fixedPortsIn_eq_empty htop hbottom S
        (M.portAtom p)).mp (full _ member)
    have present : p ∈ M.fixedPortsIn S (M.portAtom p) :=
      (M.mem_fixedPortsIn S (M.portAtom p) p).mpr ⟨rfl, fixed⟩
    rw [empty] at present
    exact Finset.notMem_empty p present
  refine ⟨⟨_, incoming⟩, ⟨_, parent⟩, ?_⟩
  intro p member kind side fixed
  obtain ⟨b, hbState, hbRemoved, ovParent, _, _, _⟩ :=
    M.exists_cut_ovChild_of_newlyFixed_bottom hpath inside kind side member
      (oldNoBottom p member kind side) fixed
  exact p1218_not_ovParentIn_lower_upper hpath (U := D) noReverse member
    (Finset.mem_sdiff.mpr ⟨hbState, hbRemoved⟩) ovParent

private theorem downReaches_canonical_branch
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hNoTwo : M.NoTwoOvSegments)
    {st fin : DownState M} (reach : M.DownReaches st fin)
    (inv : M.DownInvariant st) (mono : M.MonoDownProperty st) :
    ∃ (cuts : List (Finset M.Atom)) (outputs : M.CutMolecule),
      (∀ (prefix_ : M.CutMolecule) {X : Type} (restriction : Set X),
        let branch := OperationTree.branchOfCuts M X cuts prefix_.length
        let initial : OperationTree.State M X :=
          ⟨prefix_ ++ CutMolecule.optional
            (CutComponent.remainderOf M st.remaining), restriction⟩
        branch.Legal initial ∧
        branch.run initial =
          ⟨prefix_ ++ outputs ++ CutMolecule.optional
            (CutComponent.remainderOf M fin.remaining), restriction⟩) ∧
      (∀ C ∈ outputs, C.IsElementary) := by
  classical
  have stepFacts : ∀ {start next : DownState M} {B : Finset M.Atom},
      M.DownStep start B next → M.DownInvariant start →
        B ⊆ start.remaining ∧ next.remaining = start.remaining \ B := by
    intro start next B step invariant
    cases step with
    | @degTwo n _ member _ =>
        constructor
        · intro a ha
          obtain rfl := Finset.mem_singleton.mp ha
          exact member
        · simp only [Finset.sdiff_singleton_eq_erase]
    | chooseDegThree _ _ _ =>
        exact ⟨Finset.empty_subset _, by simp only [Finset.sdiff_empty]⟩
    | chooseAny _ _ _ _ =>
        exact ⟨Finset.empty_subset _, by simp only [Finset.sdiff_empty]⟩
    | @cutSingle m lowest _ =>
        constructor
        · intro a ha
          obtain rfl := Finset.mem_singleton.mp ha
          exact invariant.focus_subset lowest.1
        · simp only [Finset.sdiff_singleton_eq_erase]
    | @cutPair m k lowest _ member _ _ _ =>
        constructor
        · intro a ha
          rcases Finset.mem_insert.mp ha with equal | ha
          · subst a
            exact invariant.focus_subset lowest.1
          · obtain rfl := Finset.mem_singleton.mp ha
            exact member
        · rfl
  revert inv mono
  induction reach using Relation.ReflTransGen.head_induction_on with
  | refl =>
      intro inv mono
      refine ⟨[], [], ?_, ?_⟩
      · intro prefix_ X restriction
        constructor
        · change True
          exact True.intro
        · change (⟨prefix_ ++ CutMolecule.optional
              (CutComponent.remainderOf M fin.remaining), restriction⟩ :
              OperationTree.State M X) =
            ⟨prefix_ ++ [] ++ CutMolecule.optional
              (CutComponent.remainderOf M fin.remaining), restriction⟩
          simp only [List.append_nil]
      · intro C member
        exact False.elim (List.not_mem_nil member)
  | @head start next nextStep tail ih =>
      intro inv mono
      obtain ⟨B, step⟩ := nextStep
      obtain ⟨subset, remaining⟩ := stepFacts step inv
      have nextInv : M.DownInvariant next := step.downInvariant inv
      have nextMono : M.MonoDownProperty next :=
        M.monoDownProperty_step hpath hacyclic hreg htop hbottom step inv mono
      obtain ⟨cuts, outputs, tailBranch, tailElementary⟩ := ih nextInv nextMono
      by_cases empty : B = ∅
      · subst B
        have unchanged : next.remaining = start.remaining := by
          simpa only [Finset.sdiff_empty] using remaining
        refine ⟨cuts, outputs, ?_, tailElementary⟩
        intro prefix_ X restriction
        have result := tailBranch prefix_ (X := X) restriction
        rw [unchanged] at result
        exact result
      · have nonempty : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr empty
        let C : M.CutComponent := CutComponent.remainderOf M start.remaining
        have carrierNonempty : C.atoms ≠ ∅ := by
          intro equal
          obtain ⟨a, member⟩ := nonempty
          have inside : a ∈ C.atoms := subset member
          rw [equal] at inside
          exact Finset.notMem_empty a inside
        have optional : CutMolecule.optional C = [C] :=
          CutMolecule.optional_of_ne C carrierNonempty
        have pieceOptional : CutMolecule.optional (C.piece B) = [C.piece B] :=
          CutMolecule.optional_of_ne (C.piece B) empty
        have remainder : C.remainder B =
            CutComponent.remainderOf M next.remaining := by
          change (CutComponent.remainderOf M start.remaining).remainder B = _
          rw [CutComponent.remainder_remainderOf, ← remaining]
        have originalElementary : M.PieceIsElementary start.remaining B :=
          M.d122a_downStep_pieceIsElementary hpath hacyclic hreg htop hbottom
            hNoTwo step inv mono nonempty
        have pieceElementary : (C.piece B).IsElementary :=
          (CutComponent.piece_remainderOf_isElementary_iff M hpath hacyclic
            hreg start.remaining B).mpr originalElementary
        refine ⟨B :: cuts, C.piece B :: outputs, ?_, ?_⟩
        · intro prefix_ X restriction
          obtain ⟨tailLegal, tailRun⟩ :=
            tailBranch (prefix_ ++ [C.piece B]) (X := X) restriction
          have get : (prefix_ ++ [C])[prefix_.length]? = some C := by
            rw [List.getElem?_append_right le_rfl, Nat.sub_self]
            rfl
          have drop : (prefix_ ++ [C]).drop (prefix_.length + 1) = [] := by
            apply List.drop_eq_nil_of_le
            simp only [List.length_append, List.length_cons, List.length_nil,
              Nat.le_refl]
          have cut : CutMolecule.cutAt (prefix_ ++ [C]) prefix_.length B =
              (prefix_ ++ [C.piece B]) ++ CutMolecule.optional
                (CutComponent.remainderOf M next.remaining) := by
            rw [CutMolecule.cutAt_eq_append _ get B, List.take_left, drop,
              pieceOptional, remainder, List.append_nil]
          have prefixLength : (prefix_ ++ [C.piece B]).length =
              prefix_.length + 1 := by
            simp only [List.length_append, List.length_cons, List.length_nil]
          constructor
          · change CutMolecule.LegalCut (prefix_ ++ CutMolecule.optional C)
                prefix_.length B ∧
              (OperationTree.branchOfCuts M X cuts (prefix_.length + 1)).Legal
                ⟨CutMolecule.cutAt (prefix_ ++ CutMolecule.optional C)
                  prefix_.length B, restriction⟩
            rw [optional]
            refine ⟨⟨C, get, subset⟩, ?_⟩
            rw [cut, ← prefixLength]
            exact tailLegal
          · change (OperationTree.branchOfCuts M X cuts (prefix_.length + 1)).run
                ⟨CutMolecule.cutAt (prefix_ ++ CutMolecule.optional C)
                  prefix_.length B, restriction⟩ =
              ⟨prefix_ ++ (C.piece B :: outputs) ++ CutMolecule.optional
                (CutComponent.remainderOf M fin.remaining), restriction⟩
            rw [optional, cut]
            calc
              (OperationTree.branchOfCuts M X cuts (prefix_.length + 1)).run
                  ⟨(prefix_ ++ [C.piece B]) ++ CutMolecule.optional
                    (CutComponent.remainderOf M next.remaining), restriction⟩ =
                  ⟨(prefix_ ++ [C.piece B]) ++ outputs ++ CutMolecule.optional
                    (CutComponent.remainderOf M fin.remaining), restriction⟩ := by
                rw [← prefixLength]
                exact tailRun
              _ = ⟨prefix_ ++ (C.piece B :: outputs) ++ CutMolecule.optional
                    (CutComponent.remainderOf M fin.remaining), restriction⟩ := by
                simp only [List.append_assoc, List.cons_append, List.nil_append]
        · intro D member
          rcases List.mem_cons.mp member with equal | member
          · subst D
            exact pieceElementary
          · exact tailElementary D member

/-- The incoming single-boundary Stage 4 operation cuts the upper subset as
fixed and realizes one terminal DOWN run while retaining the free complement. -/
theorem p1218_stageFour_fixed_upper_down_branch
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hNoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {W : M.proposition1217UD}
    {A : Finset M.Atom} (inside : A ⊆ W.upper)
    (full : ∀ a ∈ A, M.degreeIn W.state a = 4)
    {e : M.BondEdge}
    (boundary : M.udIntactBondsBetween hbond W.state A (W.state \ A) = {e})
    (incoming : hbond.childAtom e ∈ A)
    {X : Type} (restriction : Set X) :
    ∃ (cuts : List (Finset M.Atom)) (outputs : M.CutMolecule),
      let branch : OperationTree.Branch
          (OperationTree.cut 0 (W.state \ A)
            (OperationTree.ofCuts M X cuts 1)) :=
        OperationTree.Branch.cut (OperationTree.branchOfCuts M X cuts 1)
      let initial : OperationTree.State M X :=
        ⟨CutMolecule.optional (CutComponent.remainderOf M W.state), restriction⟩
      branch.Legal initial ∧
      branch.run initial =
        ⟨[(CutComponent.remainderOf M W.state).piece (W.state \ A)] ++
          outputs, restriction⟩ ∧
      (∀ C ∈ outputs, C.IsElementary) := by
  classical
  have subset : A ⊆ W.state := inside.trans (proposition1217_upper_subset_state W)
  obtain ⟨nonempty, complementNonempty, noBottom⟩ :=
    p1218_stageFour_incoming_noBottom hpath htop hbottom subset full boundary incoming
  let st : DownState M := ⟨A, ∅, ∅⟩
  have inv : M.DownInvariant st :=
    ⟨Finset.empty_subset _, Or.inl ⟨rfl, rfl⟩,
      fun n equal => False.elim ((Finset.singleton_ne_empty n) equal.symm)⟩
  have mono : M.MonoDownProperty st := by
    constructor
    · intro p member
      simp only [st, Finset.empty_sdiff, Finset.notMem_empty] at member
    · simpa only [st, Finset.empty_sdiff, Finset.sdiff_empty] using noBottom
  obtain ⟨fin, reach, terminal⟩ := M.exists_terminal_downRun hacyclic st inv
  obtain ⟨cuts, outputs, replay, elementary⟩ :=
    downReaches_canonical_branch hpath hacyclic hreg htop hbottom hNoTwo reach inv mono
  let prefix_ : M.CutMolecule :=
    [(CutComponent.remainderOf M W.state).piece (W.state \ A)]
  obtain ⟨legal, run⟩ := replay prefix_ restriction
  change (OperationTree.branchOfCuts M X cuts 1).Legal
    ⟨prefix_ ++ CutMolecule.optional (CutComponent.remainderOf M A), restriction⟩ at legal
  have terminalOptional : CutMolecule.optional (CutComponent.remainderOf M fin.remaining) = [] :=
    CutMolecule.optional_of_eq _ terminal
  rw [terminalOptional, List.append_nil] at run
  change (OperationTree.branchOfCuts M X cuts 1).run
      ⟨prefix_ ++ CutMolecule.optional (CutComponent.remainderOf M A), restriction⟩ =
    ⟨prefix_ ++ outputs, restriction⟩ at run
  have present : CutMolecule.optional (CutComponent.remainderOf M W.state) =
      [CutComponent.remainderOf M W.state] :=
    CutMolecule.optional_of_ne _ (nonempty.mono subset).ne_empty
  have freePresent : CutMolecule.optional
      ((CutComponent.remainderOf M W.state).piece (W.state \ A)) = prefix_ :=
    CutMolecule.optional_of_ne _ complementNonempty.ne_empty
  have remaining : W.state \ (W.state \ A) = A := by
    ext a
    simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨hs, hnot⟩
      by_contra ha
      exact hnot ⟨hs, ha⟩
    · intro ha
      exact ⟨subset ha, fun h => h.2 ha⟩
  have cut : CutMolecule.cutAt
      (CutMolecule.optional (CutComponent.remainderOf M W.state)) 0 (W.state \ A) =
      prefix_ ++ CutMolecule.optional (CutComponent.remainderOf M A) := by
    rw [present, CutMolecule.cutAt_eq_append _ (i := 0)
      (C := CutComponent.remainderOf M W.state) rfl (W.state \ A),
      freePresent, CutComponent.remainder_remainderOf, remaining]
    simp only [List.take_zero, List.drop_succ_cons, List.drop_zero,
      List.nil_append, List.append_nil]
  refine ⟨cuts, outputs, ?_⟩
  dsimp only
  refine ⟨?_, ?_, elementary⟩
  · change CutMolecule.LegalCut
      (CutMolecule.optional (CutComponent.remainderOf M W.state)) 0 (W.state \ A) ∧ _
    refine ⟨⟨CutComponent.remainderOf M W.state, ?_, Finset.sdiff_subset⟩, ?_⟩
    · rw [present]
      rfl
    · change (OperationTree.branchOfCuts M X cuts 1).Legal
        ⟨CutMolecule.cutAt
          (CutMolecule.optional (CutComponent.remainderOf M W.state)) 0 (W.state \ A),
            restriction⟩
      rw [cut]
      exact legal
  · change (OperationTree.branchOfCuts M X cuts 1).run
      ⟨CutMolecule.cutAt
        (CutMolecule.optional (CutComponent.remainderOf M W.state)) 0 (W.state \ A),
          restriction⟩ = _
    rw [cut]
    exact run

end Boltzmann.Molecule.RawIncidence

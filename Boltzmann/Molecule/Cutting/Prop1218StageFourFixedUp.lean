module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoUpper
public import Boltzmann.Molecule.Cutting.UpRunSequence

/-!
# Stage 4: an actual outgoing fixed-upper UP branch

Fullness and the unique outgoing surviving bond produce the local no-top
condition. Freeing the complement leaves the selected subset fixed, and one
terminal UP trace runs legally there with the literal free complement retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Fullness and a unique outgoing boundary bond produce the local fixed-side UP condition. -/
theorem p1218_stageFour_outgoing_noTop
    (hpath : M.LinePathWellFormed)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed}
    {S A : Finset M.Atom} (inside : A ⊆ S)
    (full : M.r106IsFullIn S A) {e : M.BondEdge}
    (boundary : M.udIntactBondsBetween hbond S A (S \ A) = {e})
    (outgoing : hbond.parentAtom e ∈ A) :
    A.Nonempty ∧ (S \ A).Nonempty ∧ M.NoCTopFixedEndIn A A := by
  classical
  have edgeMember : e ∈ M.udIntactBondsBetween hbond S A (S \ A) := by
    rw [boundary]
    exact Finset.mem_singleton_self e
  have child : hbond.childAtom e ∈ S \ A := by
    rcases ((M.ud_mem_udIntactBondsBetween hbond S A (S \ A) e).mp edgeMember).1 with
      direct | reverse
    · exact direct.2
    · exact False.elim ((Finset.mem_sdiff.mp reverse.1).2 outgoing)
  let D : M.proposition1217UD :=
    ⟨S, A, S \ A, by
      ext a
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · exact fun member => member.elim (fun ha => inside ha) (fun hs => hs.1)
      · intro hs
        by_cases ha : a ∈ A
        · exact Or.inl ha
        · exact Or.inr ⟨hs, ha⟩,
      Finset.disjoint_left.mpr (fun _ ha hb => (Finset.mem_sdiff.mp hb).2 ha)⟩
  have noReverse : ∀ x ∈ D.lower, ∀ y ∈ D.upper, ¬ M.Parent x y := by
    intro x hx y hy parent
    obtain ⟨q, parentEq, childEq⟩ :=
      (hbond.parent_iff_exists_bondEdge x y).mp parent
    have qparent : hbond.parentAtom q ∈ S \ A := by
      rw [← parentEq]
      exact hx
    have qchild : hbond.childAtom q ∈ A := by
      rw [← childEq]
      exact hy
    have intact : M.SegmentIntact S q.1 :=
      M.r106_segmentIntact_of_isFullIn hpath htop hbottom full qchild
        (M.r106_mem_segmentAtoms_of_parentVia (hbond.parentVia_endpoints q)).2
    have member : q ∈ M.udIntactBondsBetween hbond S A (S \ A) :=
      (M.ud_mem_udIntactBondsBetween hbond S A (S \ A) q).mpr
        ⟨Or.inr ⟨qparent, qchild⟩, intact⟩
    rw [boundary] at member
    have equal : q = e := Finset.mem_singleton.mp member
    exact (Finset.mem_sdiff.mp qparent).2 (equal.symm ▸ outgoing)
  have oldNoTop : M.NoCTopFixedEndIn S A := by
    intro p member kind side fixed
    have empty : M.fixedPortsIn S (M.portAtom p) = ∅ :=
      (M.r106_degreeIn_eq_four_iff_fixedPortsIn_eq_empty htop hbottom S
        (M.portAtom p)).mp (full _ member)
    have present : p ∈ M.fixedPortsIn S (M.portAtom p) :=
      (M.mem_fixedPortsIn S (M.portAtom p) p).mpr ⟨rfl, fixed⟩
    rw [empty] at present
    exact Finset.notMem_empty p present
  exact ⟨⟨_, outgoing⟩, ⟨_, child⟩, p1218_noTop_upper hpath (U := D) noReverse oldNoTop⟩

private theorem upRun_canonical_branch_legal_elementary
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hNoTwo : M.NoTwoOvSegments)
    {st fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (trace : M.ToyUpRun st steps fin) (inv : M.UpInvariant st)
    (mono : M.MonoProperty st) :
    (∀ (prefix_ : M.CutMolecule) {X : Type} (restriction : Set X),
      (OperationTree.branchOfCuts M X (M.upRunCuts steps) prefix_.length).Legal
        ⟨prefix_ ++ CutMolecule.optional
          (CutComponent.remainderOf M st.remaining), restriction⟩) ∧
    (∀ C ∈ M.upRunPieces steps, C.IsElementary) := by
  classical
  revert inv mono
  induction trace with
  | nil st =>
      intro inv mono
      constructor
      · intro prefix_ X restriction
        change True
        exact True.intro
      · intro C member
        exact False.elim (List.not_mem_nil member)
  | @cons st next fin A steps step tail ih =>
      intro inv mono
      have nextInv : M.UpInvariant next := step.upInvariant inv
      have nextMono : M.MonoProperty next :=
        M.monoProperty_step hpath hacyclic hreg htop hbottom step inv mono
      obtain ⟨tailLegal, tailElementary⟩ := ih nextInv nextMono
      by_cases empty : A = ∅
      · subst A
        have remaining : next.remaining = st.remaining := by
          simpa only [Finset.sdiff_empty] using step.remaining_eq_sdiff
        constructor
        · intro prefix_ X restriction
          rw [M.upRunCuts_cons_of_empty]
          have legal := tailLegal prefix_ (X := X) restriction
          rw [remaining] at legal
          exact legal
        · simpa only [upRunPieces, ite_true] using tailElementary
      · have subset : A ⊆ st.remaining := step.cut_subset inv
        have nonempty : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr empty
        let C : M.CutComponent := CutComponent.remainderOf M st.remaining
        have carrierNonempty : C.atoms ≠ ∅ := by
          intro equal
          obtain ⟨a, member⟩ := nonempty
          have inside : a ∈ C.atoms := subset member
          rw [equal] at inside
          exact Finset.notMem_empty a inside
        have optional : CutMolecule.optional C = [C] :=
          CutMolecule.optional_of_ne C carrierNonempty
        have pieceOptional : CutMolecule.optional (C.piece A) = [C.piece A] :=
          CutMolecule.optional_of_ne (C.piece A) empty
        have remainder : C.remainder A =
            CutComponent.remainderOf M next.remaining := by
          change (CutComponent.remainderOf M st.remaining).remainder A = _
          rw [CutComponent.remainder_remainderOf, ← step.remaining_eq_sdiff]
        have originalElementary : M.PieceIsElementary st.remaining A :=
          M.upStep_pieceIsElementary hpath hacyclic hreg htop hbottom hNoTwo
            step inv mono nonempty
        have pieceElementary : (C.piece A).IsElementary :=
          (CutComponent.piece_remainderOf_isElementary_iff M hpath hacyclic
            hreg st.remaining A).mpr originalElementary
        constructor
        · intro prefix_ X restriction
          have get : (prefix_ ++ [C])[prefix_.length]? = some C := by
            rw [List.getElem?_append_right le_rfl, Nat.sub_self]
            rfl
          have drop : (prefix_ ++ [C]).drop (prefix_.length + 1) = [] := by
            apply List.drop_eq_nil_of_le
            simp only [List.length_append, List.length_cons, List.length_nil,
              Nat.le_refl]
          have cut : CutMolecule.cutAt (prefix_ ++ [C]) prefix_.length A =
              (prefix_ ++ [C.piece A]) ++ CutMolecule.optional
                (CutComponent.remainderOf M next.remaining) := by
            rw [CutMolecule.cutAt_eq_append _ get A, List.take_left, drop,
              pieceOptional, remainder, List.append_nil]
          have prefixLength : (prefix_ ++ [C.piece A]).length =
              prefix_.length + 1 := by
            simp only [List.length_append, List.length_cons, List.length_nil]
          rw [M.upRunCuts_cons_of_ne st empty]
          change CutMolecule.LegalCut (prefix_ ++ CutMolecule.optional C)
              prefix_.length A ∧
            (OperationTree.branchOfCuts M X (M.upRunCuts steps)
              (prefix_.length + 1)).Legal
                ⟨CutMolecule.cutAt (prefix_ ++ CutMolecule.optional C)
                  prefix_.length A, restriction⟩
          rw [optional]
          refine ⟨⟨C, get, subset⟩, ?_⟩
          rw [cut, ← prefixLength]
          exact tailLegal (prefix_ ++ [C.piece A]) (X := X) restriction
        · intro D member
          have member' : D ∈ C.piece A :: M.upRunPieces steps := by
            simpa only [upRunPieces, ite_eq_right empty] using member
          rcases List.mem_cons.mp member' with equal | member
          · subst D
            exact pieceElementary
          · exact tailElementary D member

/-- The outgoing single-boundary Stage 4 operation cuts the upper subset as
fixed and realizes one terminal UP trace while retaining the free complement. -/
theorem p1218_stageFour_fixed_upper_up_branch
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hNoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {W : M.proposition1217UD}
    {A : Finset M.Atom} (inside : A ⊆ W.upper)
    (full : ∀ a ∈ A, M.degreeIn W.state a = 4)
    {e : M.BondEdge}
    (boundary : M.udIntactBondsBetween hbond W.state A (W.state \ A) = {e})
    (outgoing : hbond.parentAtom e ∈ A)
    {X : Type} (restriction : Set X) :
    ∃ (steps : List (UpState M × Finset M.Atom)) (fin : UpState M),
      M.ToyUpRun (⟨A, ∅, ∅⟩ : UpState M) steps fin ∧
      fin.remaining = ∅ ∧
      let branch : OperationTree.Branch
          (OperationTree.cut 0 (W.state \ A)
            (OperationTree.ofCuts M X (M.upRunCuts steps) 1)) :=
        OperationTree.Branch.cut
          (OperationTree.branchOfCuts M X (M.upRunCuts steps) 1)
      let initial : OperationTree.State M X :=
        ⟨CutMolecule.optional (CutComponent.remainderOf M W.state), restriction⟩
      branch.Legal initial ∧
      branch.run initial =
        ⟨[(CutComponent.remainderOf M W.state).piece (W.state \ A)] ++
          M.upRunPieces steps, restriction⟩ ∧
      (∀ C ∈ M.upRunPieces steps, C.IsElementary) := by
  classical
  have subset : A ⊆ W.state := inside.trans (proposition1217_upper_subset_state W)
  obtain ⟨nonempty, complementNonempty, noTop⟩ :=
    p1218_stageFour_outgoing_noTop hpath htop hbottom subset full boundary outgoing
  let st : UpState M := ⟨A, ∅, ∅⟩
  have inv : M.UpInvariant st :=
    ⟨Finset.empty_subset _, Or.inl ⟨rfl, rfl⟩,
      fun n equal => False.elim ((Finset.singleton_ne_empty n) equal.symm)⟩
  have mono : M.MonoProperty st := by
    constructor
    · intro p member
      simp only [st, Finset.empty_sdiff, Finset.notMem_empty] at member
    · simpa only [st, Finset.empty_sdiff, Finset.sdiff_empty] using noTop
  obtain ⟨fin, reach, terminal⟩ := M.exists_terminal_upRun hacyclic st inv
  obtain ⟨steps, trace⟩ := M.toyUpRun_of_upReaches reach
  let prefix_ : M.CutMolecule :=
    [(CutComponent.remainderOf M W.state).piece (W.state \ A)]
  obtain ⟨legalAll, elementary⟩ :=
    upRun_canonical_branch_legal_elementary hpath hacyclic hreg htop hbottom hNoTwo
      trace inv mono
  have legal := legalAll prefix_ restriction
  change (OperationTree.branchOfCuts M X (M.upRunCuts steps) 1).Legal
    ⟨prefix_ ++ CutMolecule.optional (CutComponent.remainderOf M A), restriction⟩ at legal
  have run := ToyUpRun.run_ofCuts M X trace inv prefix_ restriction
  have terminalOptional : CutMolecule.optional (CutComponent.remainderOf M fin.remaining) = [] :=
    CutMolecule.optional_of_eq _ terminal
  rw [terminalOptional, List.append_nil] at run
  change (OperationTree.branchOfCuts M X (M.upRunCuts steps) 1).run
      ⟨prefix_ ++ CutMolecule.optional (CutComponent.remainderOf M A), restriction⟩ =
    ⟨prefix_ ++ M.upRunPieces steps, restriction⟩ at run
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
  refine ⟨steps, fin, trace, terminal, ?_⟩
  dsimp only
  refine ⟨?_, ?_, elementary⟩
  · change CutMolecule.LegalCut
      (CutMolecule.optional (CutComponent.remainderOf M W.state)) 0 (W.state \ A) ∧ _
    refine ⟨⟨CutComponent.remainderOf M W.state, ?_, Finset.sdiff_subset⟩, ?_⟩
    · rw [present]
      rfl
    · change (OperationTree.branchOfCuts M X (M.upRunCuts steps) 1).Legal
        ⟨CutMolecule.cutAt
          (CutMolecule.optional (CutComponent.remainderOf M W.state)) 0 (W.state \ A),
            restriction⟩
      rw [cut]
      exact legal
  · change (OperationTree.branchOfCuts M X (M.upRunCuts steps) 1).run
      ⟨CutMolecule.cutAt
        (CutMolecule.optional (CutComponent.remainderOf M W.state)) 0 (W.state \ A),
          restriction⟩ = _
    rw [cut]
    exact run

end Boltzmann.Molecule.RawIncidence

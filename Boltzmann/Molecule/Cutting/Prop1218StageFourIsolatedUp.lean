module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoOvBoundary
public import Boltzmann.Molecule.Cutting.UpRunSequence

/-!
# Stage 4(i): an actual UP operation on an isolated upper subset

Zero surviving boundary supplies the local no-top condition and the
port-local equivalence of the actual free component with its original
remainder. A single terminal UP trace then runs legally on that component,
preserving the fixed complement and producing elementary outputs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

theorem p1218_stageFour_isolated_segmentIntact
    (hpath : M.LinePathWellFormed) (S A : Finset M.Atom) (inside : A ⊆ S)
    (isolated : ∀ a ∈ A, ∀ b ∈ S \ A, ¬ M.PostCutBondAdjacent S a b)
    {e : M.Edge} {a : M.Atom} (intact : M.SegmentIntact S e)
    (member : a ∈ A) (onSegment : a ∈ M.segmentAtoms e) :
    M.SegmentIntact A e := by
  classical
  let D : M.proposition1217UD := ⟨S, ∅, S, by simp, by simp⟩
  have noReverse : ∀ x ∈ D.lower, ∀ y ∈ D.upper, ¬ M.Parent x y := by
    simp [D]
  have preserves : ∀ x y : M.AtomIn D.lower,
      Relation.EqvGen
        (fun u v : M.AtomIn D.lower =>
          M.proposition1218SegmentBondAdjacent D.state e u.1 v.1) x y →
      (x.1 ∈ A ↔ y.1 ∈ A) := by
    intro x y path
    induction path with
    | rel u v edge =>
        obtain ⟨f, _, hf, via⟩ := edge
        have adjacent : M.PostCutBondAdjacent S u.1 v.1 := ⟨f, hf, via⟩
        constructor
        · intro hu
          by_contra hv
          exact isolated u.1 hu v.1 (Finset.mem_sdiff.mpr ⟨v.2, hv⟩) adjacent
        · intro hv
          by_contra hu
          exact isolated v.1 hv u.1 (Finset.mem_sdiff.mpr ⟨u.2, hu⟩)
            (M.postCutBondAdjacent_symm adjacent)
    | refl x => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  intro b hb
  have path := p1218_boundary_lower_segment_connected hpath (U := D) noReverse
    intact (x := ⟨a, inside member⟩) (y := ⟨b, intact hb⟩) onSegment hb
  exact (preserves _ _ path).mp member

theorem p1218_stageFour_isolated_noTop_equiv
    (hpath : M.LinePathWellFormed) {W : M.proposition1217UD}
    (ambientNoTop : M.NoCTopFixedEndIn W.state W.upper)
    {A : Finset M.Atom} (inside : A ⊆ W.upper)
    (isolated : ∀ a ∈ A, ∀ b ∈ W.state \ A,
      ¬ M.PostCutBondAdjacent W.state a b) :
    M.NoCTopFixedEndIn A A ∧
      ((CutComponent.remainderOf M W.state).piece A).Equiv
        (CutComponent.remainderOf M A) := by
  classical
  have subset : A ⊆ W.state := inside.trans (proposition1217_upper_subset_state W)
  have intact_iff : ∀ p : M.Port, M.portAtom p ∈ A →
      (M.SegmentIntact A (M.portEdge p) ↔ M.SegmentIntact W.state (M.portEdge p)) := by
    intro p hp
    constructor
    · exact fun h => h.mono subset
    · intro h
      exact p1218_stageFour_isolated_segmentIntact hpath W.state A subset isolated h hp
        (M.portAtom_mem_segmentAtoms p)
  have forms : ∀ p : M.Port, M.portAtom p ∈ A →
      M.portForm A p = M.portForm W.state p := by
    intro p hp
    by_cases h : M.SegmentIntact A (M.portEdge p)
    · rw [M.portForm_of_intact h, M.portForm_of_intact ((intact_iff p hp).mp h)]
    · exact M.portForm_eq_of_both_broken h (fun hs => h ((intact_iff p hp).mpr hs))
  refine ⟨?_, ⟨rfl, ?_⟩⟩
  · intro p hp hC htop
    rw [forms p hp]
    exact ambientNoTop p (inside hp) hC htop
  · intro p hp
    change (¬ M.SegmentIntact W.state (M.portEdge p)) ↔
      ¬ M.SegmentIntact A (M.portEdge p)
    exact not_congr (intact_iff p hp).symm

private theorem upRun_equiv_component_branch
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hNoTwo : M.NoTwoOvSegments)
    {st fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (trace : M.ToyUpRun st steps fin) (inv : M.UpInvariant st)
    (mono : M.MonoProperty st) (terminal : fin.remaining = ∅)
    (C : M.CutComponent)
    (equiv : C.Equiv (CutComponent.remainderOf M st.remaining))
    (prefix_ suffix : M.CutMolecule) {X : Type} (restriction : Set X) :
    ∃ outputs : M.CutMolecule,
      let branch := OperationTree.branchOfCuts M X (M.upRunCuts steps) prefix_.length
      let initial : OperationTree.State M X :=
        ⟨prefix_ ++ CutMolecule.optional C ++ suffix, restriction⟩
      branch.Legal initial ∧
      branch.run initial = ⟨prefix_ ++ outputs ++ suffix, restriction⟩ ∧
      List.Forall₂ CutComponent.Equiv outputs (M.upRunPieces steps) ∧
      (∀ D ∈ outputs, D.IsElementary) := by
  classical
  revert inv mono terminal C equiv prefix_ suffix
  induction trace with
  | nil st =>
      intro inv mono terminal C equiv prefix_ suffix
      have atoms : C.atoms = ∅ := equiv.atoms_eq.trans terminal
      have optional : CutMolecule.optional C = [] :=
        CutMolecule.optional_of_eq C atoms
      refine ⟨[], ?_, ?_, List.Forall₂.nil, ?_⟩
      · change True
        exact True.intro
      · change (⟨prefix_ ++ CutMolecule.optional C ++ suffix, restriction⟩ :
          OperationTree.State M X) = ⟨prefix_ ++ [] ++ suffix, restriction⟩
        rw [optional]
      · intro D member
        exact False.elim (List.not_mem_nil member)
  | @cons st next fin A steps step tail ih =>
      intro inv mono terminal C equiv prefix_ suffix
      have nextInv : M.UpInvariant next := step.upInvariant inv
      have nextMono : M.MonoProperty next :=
        M.monoProperty_step hpath hacyclic hreg htop hbottom step inv mono
      by_cases empty : A = ∅
      · subst A
        have remaining : next.remaining = st.remaining := by
          simpa only [Finset.sdiff_empty] using step.remaining_eq_sdiff
        have nextEquiv : C.Equiv (CutComponent.remainderOf M next.remaining) := by
          rw [remaining]
          exact equiv
        obtain ⟨outputs, legal, run, paired, elementary⟩ :=
          ih nextInv nextMono terminal C nextEquiv prefix_ suffix
        refine ⟨outputs, ?_, ?_, ?_, elementary⟩
        · rw [M.upRunCuts_cons_of_empty]
          exact legal
        · rw [M.upRunCuts_cons_of_empty]
          exact run
        · simpa only [upRunPieces, ite_true] using paired
      · have subset : A ⊆ st.remaining := step.cut_subset inv
        have atoms : C.atoms = st.remaining := equiv.atoms_eq
        have cutInside : A ⊆ C.atoms := by
          rw [atoms]
          exact subset
        have nonempty : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr empty
        have carrierNonempty : C.atoms ≠ ∅ := by
          intro equal
          obtain ⟨a, member⟩ := nonempty
          have inside := cutInside member
          rw [equal] at inside
          exact Finset.notMem_empty a inside
        have optional : CutMolecule.optional C = [C] :=
          CutMolecule.optional_of_ne C carrierNonempty
        have pieceOptional : CutMolecule.optional (C.piece A) = [C.piece A] :=
          CutMolecule.optional_of_ne (C.piece A) empty
        have nextEquiv : (C.remainder A).Equiv
            (CutComponent.remainderOf M next.remaining) := by
          have transferred := equiv.remainder A
          rw [CutComponent.remainder_remainderOf,
            ← step.remaining_eq_sdiff] at transferred
          exact transferred
        have pieceEquiv : (C.piece A).Equiv
            ((CutComponent.remainderOf M st.remaining).piece A) :=
          equiv.piece cutInside
        have originalElementary : M.PieceIsElementary st.remaining A :=
          M.upStep_pieceIsElementary hpath hacyclic hreg htop hbottom hNoTwo
            step inv mono nonempty
        have pieceElementary : (C.piece A).IsElementary :=
          pieceEquiv.isElementary_iff.mpr
            ((CutComponent.piece_remainderOf_isElementary_iff M hpath hacyclic
              hreg st.remaining A).mpr originalElementary)
        obtain ⟨outputs, tailLegal, tailRun, paired, elementary⟩ :=
          ih nextInv nextMono terminal (C.remainder A) nextEquiv
            (prefix_ ++ [C.piece A]) suffix
        have prefixLength : (prefix_ ++ [C.piece A]).length = prefix_.length + 1 := by
          simp only [List.length_append, List.length_cons, List.length_nil]
        have get : ((prefix_ ++ [C]) ++ suffix)[prefix_.length]? = some C := by
          rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
          rfl
        have take : ((prefix_ ++ [C]) ++ suffix).take prefix_.length = prefix_ := by
          rw [List.append_assoc, List.take_left]
        have drop : ((prefix_ ++ [C]) ++ suffix).drop (prefix_.length + 1) = suffix := by
          have length : (prefix_ ++ [C]).length = prefix_.length + 1 := by
            simp only [List.length_append, List.length_cons, List.length_nil]
          rw [← length, List.drop_left]
        have cut : CutMolecule.cutAt ((prefix_ ++ [C]) ++ suffix) prefix_.length A =
            (prefix_ ++ [C.piece A]) ++ CutMolecule.optional (C.remainder A) ++ suffix := by
          rw [CutMolecule.cutAt_eq_append _ get A, take, drop, pieceOptional]
        refine ⟨C.piece A :: outputs, ?_, ?_, ?_, ?_⟩
        · rw [M.upRunCuts_cons_of_ne st empty]
          change CutMolecule.LegalCut
              (prefix_ ++ CutMolecule.optional C ++ suffix) prefix_.length A ∧
            (OperationTree.branchOfCuts M X (M.upRunCuts steps) (prefix_.length + 1)).Legal
              ⟨CutMolecule.cutAt (prefix_ ++ CutMolecule.optional C ++ suffix)
                prefix_.length A, restriction⟩
          rw [optional]
          refine ⟨⟨C, get, cutInside⟩, ?_⟩
          rw [cut]
          rw [← prefixLength]
          exact tailLegal
        · rw [M.upRunCuts_cons_of_ne st empty]
          change (OperationTree.branchOfCuts M X (M.upRunCuts steps)
              (prefix_.length + 1)).run
                ⟨CutMolecule.cutAt (prefix_ ++ CutMolecule.optional C ++ suffix)
                  prefix_.length A, restriction⟩ =
            ⟨prefix_ ++ (C.piece A :: outputs) ++ suffix, restriction⟩
          rw [optional, cut]
          calc
            (OperationTree.branchOfCuts M X (M.upRunCuts steps)
                (prefix_.length + 1)).run
                  ⟨(prefix_ ++ [C.piece A]) ++
                    CutMolecule.optional (C.remainder A) ++ suffix, restriction⟩ =
                ⟨(prefix_ ++ [C.piece A]) ++ outputs ++ suffix, restriction⟩ := by
              rw [← prefixLength]
              exact tailRun
            _ = ⟨prefix_ ++ (C.piece A :: outputs) ++ suffix, restriction⟩ := by
              simp only [List.append_assoc, List.cons_append, List.nil_append]
        · simpa only [upRunPieces, ite_eq_right empty] using
            (List.Forall₂.cons pieceEquiv paired)
        · intro D member
          rcases List.mem_cons.mp member with equal | member
          · subst D
            exact pieceElementary
          · exact elementary D member

/-- Carry out one zero-boundary upper UP operation on the actual molecule,
retaining its fixed complement and the emitted pieces of that same execution. -/
theorem p1218_stageFour_isolated_upper_up_branch
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hNoTwo : M.NoTwoOvSegments)
    {W : M.proposition1217UD}
    (ambientNoTop : M.NoCTopFixedEndIn W.state W.upper)
    {A : Finset M.Atom} (inside : A ⊆ W.upper) (nonempty : A.Nonempty)
    (isolated : ∀ a ∈ A, ∀ b ∈ W.state \ A,
      ¬ M.PostCutBondAdjacent W.state a b)
    {X : Type} (restriction : Set X) :
    ∃ (steps : List (UpState M × Finset M.Atom)) (fin : UpState M)
        (outputs : M.CutMolecule),
      M.ToyUpRun (⟨A, ∅, ∅⟩ : UpState M) steps fin ∧
      fin.remaining = ∅ ∧
      let branch : OperationTree.Branch
          (OperationTree.cut 0 A (OperationTree.ofCuts M X (M.upRunCuts steps) 0)) :=
        OperationTree.Branch.cut
          (OperationTree.branchOfCuts M X (M.upRunCuts steps) 0)
      let initial : OperationTree.State M X :=
        ⟨CutMolecule.optional (CutComponent.remainderOf M W.state), restriction⟩
      branch.Legal initial ∧
      branch.run initial =
        ⟨outputs ++ CutMolecule.optional
          (CutComponent.remainderOf M (W.state \ A)), restriction⟩ ∧
      List.Forall₂ CutComponent.Equiv outputs (M.upRunPieces steps) ∧
      (∀ C ∈ outputs, C.IsElementary) := by
  classical
  obtain ⟨noTop, equiv⟩ := p1218_stageFour_isolated_noTop_equiv hpath ambientNoTop inside isolated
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
  let suffix := CutMolecule.optional (CutComponent.remainderOf M (W.state \ A))
  obtain ⟨outputs, legal, run, same, elementary⟩ :=
    upRun_equiv_component_branch hpath hacyclic hreg htop hbottom hNoTwo
      trace inv mono terminal ((CutComponent.remainderOf M W.state).piece A)
      equiv [] suffix restriction
  simp only [List.length_nil, List.nil_append] at legal run
  have subset : A ⊆ W.state := inside.trans (proposition1217_upper_subset_state W)
  have present : CutMolecule.optional (CutComponent.remainderOf M W.state) =
      [CutComponent.remainderOf M W.state] :=
    CutMolecule.optional_of_ne _ (nonempty.mono subset).ne_empty
  have cut : CutMolecule.cutAt
      (CutMolecule.optional (CutComponent.remainderOf M W.state)) 0 A =
      CutMolecule.optional ((CutComponent.remainderOf M W.state).piece A) ++ suffix := by
    rw [present, CutMolecule.cutAt_eq_append _ (i := 0)
      (C := CutComponent.remainderOf M W.state) rfl A,
      CutComponent.remainder_remainderOf]
    simp only [List.take_zero, List.drop_succ_cons, List.drop_zero,
      List.nil_append, List.append_nil, suffix]
  refine ⟨steps, fin, outputs, trace, terminal, ?_⟩
  dsimp only
  refine ⟨?_, ?_, same, elementary⟩
  · change CutMolecule.LegalCut
        (CutMolecule.optional (CutComponent.remainderOf M W.state)) 0 A ∧ _
    refine ⟨⟨CutComponent.remainderOf M W.state, ?_, subset⟩, ?_⟩
    · rw [present]
      rfl
    · change (OperationTree.branchOfCuts M X (M.upRunCuts steps) 0).Legal
        ⟨CutMolecule.cutAt
          (CutMolecule.optional (CutComponent.remainderOf M W.state)) 0 A, restriction⟩
      rw [cut]
      exact legal
  · change (OperationTree.branchOfCuts M X (M.upRunCuts steps) 0).run
      ⟨CutMolecule.cutAt
        (CutMolecule.optional (CutComponent.remainderOf M W.state)) 0 A, restriction⟩ = _
    rw [cut]
    exact run

end Boltzmann.Molecule.RawIncidence

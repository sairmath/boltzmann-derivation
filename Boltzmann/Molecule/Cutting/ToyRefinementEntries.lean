module

public import Boltzmann.Molecule.Cutting.ToyRefinementNested
public import Boltzmann.Molecule.Cutting.ToyMainCount

/-!
# Ordered macro refinements on their actual freed carriers

The existing chronological refinement list is transported through the
existing free-piece atom map. At every position the nested current state
and every emitted port form agree with the original ambient bookkeeping.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Original-identity pullback commutes with cutting away an atom set. -/
theorem toyRefinementAtoms_sdiff (M : RawIncidence) (A R B : Finset M.Atom) :
    M.toyRefinementAtoms A (R \ B) = M.toyRefinementAtoms A R \ M.toyRefinementAtoms A B := by
  ext n
  simp only [M.mem_toyRefinementAtoms, Finset.mem_sdiff]

/-- The initial macro carrier is all actual free-piece atoms. -/
theorem toyRefinementAtoms_eq_univ (M : RawIncidence)
    {S A : Finset M.Atom} (hAS : A ⊆ S) :
    M.toyRefinementAtoms A S = Finset.univ := by
  ext n
  simp only [M.mem_toyRefinementAtoms, Finset.mem_univ, iff_true]
  exact hAS (M.toyFreeAtomEquiv A n).2

/-- Ambient survivors and macro survivors have the same original-identity
pullback after the displayed internal cut. -/
theorem toyRefinementAtoms_remaining (M : RawIncidence)
    {S A : Finset M.Atom} (hAS : A ⊆ S) (B : Finset M.Atom) :
    M.toyRefinementAtoms A (S \ B) = M.toyRefinementAtoms A (A \ B) := by
  ext n
  simp only [M.mem_toyRefinementAtoms, Finset.mem_sdiff,
    hAS (M.toyFreeAtomEquiv A n).2, (M.toyFreeAtomEquiv A n).2, true_and]

/-- Transport an existing state through the actual macro atom map. Focus
and anchor remain bookkeeping on the same retained identities. -/
noncomputable def toyRefinementState (M : RawIncidence) (S A : Finset M.Atom)
    (st : UpState M) : (M.toyRefinementPiece S A).UpState :=
  ⟨M.toyRefinementAtoms A st.remaining, M.toyRefinementAtoms A st.focus,
    M.toyRefinementAtoms A st.anchor⟩

/-- The exact chronological list of internal cut states is the pullback of
the ambient refinement list; list order and every cut carrier are preserved. -/
theorem toyRefinementEntries_transport (M : RawIncidence) (S A : Finset M.Atom)
    (st : UpState M) (pieces : List (Finset M.Atom)) :
    (toyRefinementEntries st pieces).map
        (fun entry => (M.toyRefinementState S A entry.1, M.toyRefinementAtoms A entry.2)) =
      toyRefinementEntries (M.toyRefinementState S A st) (pieces.map (M.toyRefinementAtoms A)) := by
  induction pieces generalizing st with
  | nil => rfl
  | cons C rest ih =>
      simp only [toyRefinementEntries, List.map_cons]
      rw [ih]
      congr 1
      congr 1
      unfold toyRefinementState
      rw [M.toyRefinementAtoms_sdiff]

/-- Every position of a disjoint refinement has an actual already-cut
subset B of the original macro, and its next cut lies in A\\B. -/
theorem toyRefinementEntries_position (M : RawIncidence)
    {A : Finset M.Atom} (st : UpState M) (pieces : List (Finset M.Atom))
    (hsub : ∀ C ∈ pieces, C ⊆ A) (hdis : pieces.Pairwise Disjoint) :
    ∀ entry ∈ toyRefinementEntries st pieces, ∃ B : Finset M.Atom,
      B ⊆ A ∧ entry.1.remaining = st.remaining \ B ∧ entry.2 ⊆ A \ B := by
  induction pieces generalizing A st with
  | nil => simp [toyRefinementEntries]
  | cons C rest ih =>
      have hCA := hsub C (List.mem_cons_self ..)
      have hd := List.pairwise_cons.mp hdis
      have hrest : ∀ E ∈ rest, E ⊆ A \ C := by
        intro E he n hn
        exact Finset.mem_sdiff.mpr ⟨hsub E (List.mem_cons_of_mem _ he) hn,
          fun hnC => Finset.disjoint_left.mp (hd.1 E he) hnC hn⟩
      intro entry he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨∅, Finset.empty_subset _, by simp, by simpa only [Finset.sdiff_empty] using hCA⟩
      · obtain ⟨B, hB, hrem, hcut⟩ := ih {st with remaining := st.remaining \ C} hrest hd.2 entry he
        refine ⟨C ∪ B, Finset.union_subset hCA (hB.trans Finset.sdiff_subset), ?_, ?_⟩
        · rw [hrem]
          ext n
          simp only [Finset.mem_sdiff, Finset.mem_union]
          tauto
        · intro n hn
          have hn' := Finset.mem_sdiff.mp (hcut hn)
          have hn'' := Finset.mem_sdiff.mp hn'.1
          exact Finset.mem_sdiff.mpr ⟨hn''.1, fun h =>
            (Finset.mem_union.mp h).elim hn''.2 hn'.2⟩

/-- Every syntactic refinement piece belongs to its original macro carrier. -/
theorem ToyMainAction.refinement_subset (op : ToyMainAction M) :
    ∀ C ∈ op.refinement, C ⊆ op.atoms := by
  cases op with
  | lowerGreedy op =>
      cases op <;> simp [ToyMainAction.refinement, ToyMainAction.atoms,
        ToyGreedyAction.refinement, ToyGreedyAction.atoms, Finset.subset_iff]
  | _ => simp [ToyMainAction.refinement, ToyMainAction.atoms, Finset.subset_iff]

/-- Actual legal main actions have disjoint internal pieces, including
lower-first split pairs and first-endpoint-first greedy triples. -/
theorem ToyMainStep.refinement_pairwise
    {kind : ToyMainKind} {U D X : Finset M.Atom}
    {st st' : ToyMainState M} {op : ToyMainAction M}
    (h : M.ToyMainStep kind U D X st op st') (hdis : Disjoint U D)
    (hf : st.up.focus ⊆ st.up.remaining ∩ U) : op.refinement.Pairwise Disjoint := by
  cases h with
  | @upperSplitPair n m _ hn hm _ _ _ =>
      have hne : m ≠ n := fun heq => Finset.disjoint_left.mp hdis
        (Finset.mem_inter.mp (hf hn.1)).2 (heq ▸ (Finset.mem_inter.mp hm).2)
      simpa [ToyMainAction.refinement, Finset.disjoint_singleton_left] using hne
  | @greedy op _ hop =>
      cases op with
      | pair r s => simp [ToyMainAction.refinement, ToyGreedyAction.refinement]
      | triple r s t =>
          have hrs := hop.2.2.2.2.1
          have hrt := hop.2.2.2.2.2.2.1
          simp [ToyMainAction.refinement, ToyGreedyAction.refinement,
            Finset.disjoint_singleton_left, hrs, hrt]
  | _ => simp [ToyMainAction.refinement]

/-- Each actual refined output is evaluated on the same original port
forms when the macro is first cut free and then refined internally. The
outer survivor equality is the existing main-step cut effect. -/
theorem ToyMainStep.refinement_nested_semantics
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {kind : ToyMainKind} {U D X : Finset M.Atom}
    {st st' : ToyMainState M} {op : ToyMainAction M}
    (h : M.ToyMainStep kind U D X st op st') (hdis : Disjoint U D)
    (hf : st.up.focus ⊆ st.up.remaining ∩ U) :
    op.refinement.foldl (fun T C => T \ C) st.up.remaining = st'.up.remaining ∧
      ∀ entry ∈ op.entries st.up, ∃ B : Finset M.Atom,
        B ⊆ op.atoms ∧ entry.1.remaining = st.up.remaining \ B ∧
          entry.2 ⊆ op.atoms \ B ∧
          ∀ p : (M.toyRefinementPiece st.up.remaining op.atoms).Port,
            M.portAtom (M.toyFreePortEquiv op.atoms p).1 ∈ entry.2 →
            (M.toyRefinementPiece st.up.remaining op.atoms).piecePortForm
              (M.toyRefinementAtoms op.atoms (op.atoms \ B))
              (M.toyRefinementAtoms op.atoms entry.2) p =
              M.piecePortForm entry.1.remaining entry.2 (M.toyFreePortEquiv op.atoms p).1 := by
  refine ⟨h.refinement_remaining, ?_⟩
  intro entry he
  obtain ⟨B, hB, hrem, hcut⟩ := M.toyRefinementEntries_position st.up op.refinement
    op.refinement_subset (h.refinement_pairwise hdis hf) entry he
  refine ⟨B, hB, hrem, hcut, ?_⟩
  intro p hp
  rw [hrem]
  exact M.toyRefinementPiece_nested_form hpath hC (h.atoms_subset hf) hB hcut p hp

end Boltzmann.Molecule.RawIncidence

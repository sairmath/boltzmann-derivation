module

public import Boltzmann.Estimates.Prop1217OriginalWeakAtomCount
public import Boltzmann.Molecule.Cutting.Prop124

/-!
# The actual free-first tree and chronology of a recorded tally

Each recorded step is a cut with its actual piece on the free side and
its remaining steps on the fixed side. The final empty leaf is exactly
the empty residue of a complete tally. Its support, disjoint cuts and
chronology are proved from the recorded chain, rather than supplied as
an independent order or a prior-atom witness.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- The literal free-first tree of the recorded steps, terminating at the
empty residue. For a complete tally its support is exactly its start. -/
def q1217StepsCutTree (M : RawIncidence) :
    List (Finset M.Atom × Finset M.Atom) → CutTree M
  | [] => .piece ∅
  | sa :: rest => .cut (.piece sa.2) (q1217StepsCutTree M rest)

private theorem support_iff {M : RawIncidence}
    (steps : List (Finset M.Atom × Finset M.Atom)) (n : M.Atom) :
    n ∈ (q1217StepsCutTree M steps).support ↔ ∃ sa ∈ steps, n ∈ sa.2 := by
  induction steps with
  | nil => simp [q1217StepsCutTree]
  | cons sa rest ih => simp [q1217StepsCutTree, ih]

/-- The tree uses all and only the atoms of this same complete tally. -/
theorem q1217_tally_cut_tree_support {M : RawIncidence} (T : M.proposition1217Tally) :
    (q1217StepsCutTree M T.steps).support = T.start := by
  ext n
  rw [support_iff]
  constructor
  · rintro ⟨sa, member, inPiece⟩
    exact proposition1217_state_subset_of_mem T.chain T.piece_subset T.head member
      (T.piece_subset sa member inPiece)
  · exact q1217_tally_atom_cut T n

private theorem tree_disjointed {M : RawIncidence}
    (steps : List (Finset M.Atom × Finset M.Atom))
    (disjoint : steps.Pairwise fun sa sb => Disjoint sa.2 sb.2) :
    (q1217StepsCutTree M steps).Disjointed := by
  induction steps with
  | nil => trivial
  | cons sa rest ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp disjoint
    refine ⟨?_, trivial, ih tail⟩
    rw [Finset.disjoint_left]
    intro n first second
    obtain ⟨sb, member, inPiece⟩ := (support_iff rest n).mp second
    exact Finset.disjoint_left.mp (head sb member) first inPiece

/-- Every actual cut in the tree has disjoint free and fixed supports. -/
theorem q1217_tally_cut_tree_disjointed {M : RawIncidence} (T : M.proposition1217Tally) :
    (q1217StepsCutTree M T.steps).Disjointed :=
  tree_disjointed T.steps (q1217_run_pairwise_disjoint T.toproposition1217Run)

private theorem tree_order_pairwise {M : RawIncidence}
    (steps : List (Finset M.Atom × Finset M.Atom))
    (chain : steps.IsChain fun sa sb => sb.1 = sa.1 \ sa.2)
    (subset : ∀ sa ∈ steps, sa.2 ⊆ sa.1) :
    steps.Pairwise fun sa sb =>
      M.CutPrecedes (q1217StepsCutTree M steps) sa.2 sb.2 ∧ Disjoint sa.2 sb.1 := by
  induction steps with
  | nil => exact List.Pairwise.nil
  | cons sa rest ih =>
    obtain ⟨link, tail⟩ := List.isChain_cons.mp chain
    have subset' : ∀ sb ∈ rest, sb.2 ⊆ sb.1 :=
      fun sb member => subset sb (List.mem_cons_of_mem _ member)
    refine List.pairwise_cons.mpr ⟨?_, ?_⟩
    · intro sb member
      refine ⟨CutPrecedes.split (Finset.Subset.refl _) ?_, ?_⟩
      · intro n inPiece
        exact (support_iff rest n).mpr ⟨sb, member, inPiece⟩
      · rw [Finset.disjoint_left]
        intro n first second
        have alive := proposition1217_state_subset_of_mem tail subset' link member second
        exact (Finset.mem_sdiff.mp alive).2 first
    · exact (ih tail subset').imp fun h => ⟨CutPrecedes.fixed h.1, h.2⟩

private theorem compare_of_pairwise {α : Type*} {R : α → α → Prop} {xs : List α}
    (pairwise : xs.Pairwise R) {a b : α} (first : a ∈ xs) (second : b ∈ xs)
    (different : a ≠ b) : R a b ∨ R b a := by
  induction xs with
  | nil => simp at first
  | cons x rest ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp pairwise
    rcases List.mem_cons.mp first with sameA | inA
    · subst x
      exact Or.inl (head b (List.mem_of_ne_of_mem (Ne.symm different) second))
    · rcases List.mem_cons.mp second with sameB | inB
      · subst x
        exact Or.inr (head a inA)
      · exact ih tail inA inB

/-- Two distinct recorded steps have their actual tree order. Every atom
of the earlier piece is absent from the later step's current state. -/
theorem q1217_tally_steps_compare {M : RawIncidence} (T : M.proposition1217Tally)
    {sa sb : Finset M.Atom × Finset M.Atom} (first : sa ∈ T.steps) (second : sb ∈ T.steps)
    (different : sa ≠ sb) :
    (M.CutPrecedes (q1217StepsCutTree M T.steps) sa.2 sb.2 ∧ Disjoint sa.2 sb.1) ∨
    (M.CutPrecedes (q1217StepsCutTree M T.steps) sb.2 sa.2 ∧ Disjoint sb.2 sa.1) :=
  compare_of_pairwise (tree_order_pairwise T.steps T.chain T.piece_subset) first second different

end Boltzmann.HardSphere

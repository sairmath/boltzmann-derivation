module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Real.Basic

/-!
# Canonical sorting of the original affine ghost labels

`Tuple.sort` sorts the actual graph of the original label map. Its inverse
projection retains each original label; the sorted graph breaks equal keys
by that label. The key `(position, -velocity)` therefore implements exactly
the order `(position, -velocity, original label)`, without choosing an
equivalence from equal cardinalities. The negative velocity chooses the
incoming order at an affine crossing. These are finite sorting statements,
with no assertion of trajectory existence or temporal continuity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

variable {N : ℕ}

/-- The literal position and negative velocity of an original ghost label.
Equal keys are subsequently ordered by the original label in `Tuple.sort`. -/
def toyGhostKey (X V : Fin N → ℝ) (t : ℝ) (i : Fin N) : ℝ ×ₗ ℝ :=
  toLex (X i + t * V i, -V i)

/-- Rank-to-original-label permutation obtained by sorting the actual graph
of `toyGhostKey`, whose graph projection is the original label itself. -/
def toyGhostLabelPermutation (X V : Fin N → ℝ) (t : ℝ) : Equiv.Perm (Fin N) :=
  Tuple.sort (toyGhostKey X V t)

/-- The positions read through the original-label permutation are monotone
in physical rank, including ranks whose ghost positions coincide. -/
theorem toyGhostLabelPermutation_positions_monotone
    (X V : Fin N → ℝ) (t : ℝ) :
    Monotone (fun r =>
      X (toyGhostLabelPermutation X V t r) +
        t * V (toyGhostLabelPermutation X V t r)) := by
  exact Prod.Lex.monotone_fst_ofLex.comp (Tuple.monotone_sort (toyGhostKey X V t))

/-- Distinct original velocities make the position/negative-velocity key
injective at every time, even when some positions coincide. -/
theorem toyGhostKey_injective_of_velocity_injective
    (X V : Fin N → ℝ) (hV : Function.Injective V) (t : ℝ) :
    Function.Injective (toyGhostKey X V t) := by
  intro i j hij
  apply hV
  have hneg := congrArg (fun z : ℝ ×ₗ ℝ => (ofLex z).2) hij
  simpa [toyGhostKey] using hneg

set_option backward.isDefEq.respectTransparency false in
/-- Comparing the actual ranks of two original labels is exactly the
lexicographic comparison of position, negative velocity, and original label.
No distinctness or generic-position hypothesis is needed. -/
theorem toyGhostLabelPermutation_rank_lt_iff
    (X V : Fin N → ℝ) (t : ℝ) (i j : Fin N) :
    (toyGhostLabelPermutation X V t).symm i <
        (toyGhostLabelPermutation X V t).symm j ↔
      X i + t * V i < X j + t * V j ∨
      (X i + t * V i = X j + t * V j ∧
        (V j < V i ∨ (V i = V j ∧ i < j))) := by
  have hmono : StrictMono
      ((toyGhostLabelPermutation X V t).trans (Tuple.graphEquiv₁ (toyGhostKey X V t))) :=
    Tuple.eq_sort_iff'.mp rfl
  have hgraph := hmono.lt_iff_lt (a := (toyGhostLabelPermutation X V t).symm i)
    (b := (toyGhostLabelPermutation X V t).symm j)
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at hgraph
  rw [← hgraph]
  change (toLex (toyGhostKey X V t i, i) : (ℝ ×ₗ ℝ) ×ₗ Fin N) <
      toLex (toyGhostKey X V t j, j) ↔ _
  simp only [Prod.Lex.toLex_lt_toLex, toyGhostKey, toLex_inj, Prod.mk.injEq,
    neg_lt_neg_iff, neg_inj]
  tauto

/-- At equal positions, the earlier physical rank has strictly larger
incoming ghost velocity when original velocities are pairwise distinct.
The statement concerns the canonical event-time sorting convention. -/
theorem toyGhostLabelPermutation_incoming_velocity
    (X V : Fin N → ℝ) (hV : Function.Injective V) (t : ℝ)
    (r s : Fin N) (hrs : r < s)
    (hposition :
      X (toyGhostLabelPermutation X V t r) + t * V (toyGhostLabelPermutation X V t r) =
      X (toyGhostLabelPermutation X V t s) + t * V (toyGhostLabelPermutation X V t s)) :
    V (toyGhostLabelPermutation X V t s) < V (toyGhostLabelPermutation X V t r) := by
  have horder := (toyGhostLabelPermutation_rank_lt_iff X V t
    (toyGhostLabelPermutation X V t r) (toyGhostLabelPermutation X V t s)).mp
      (by simpa using hrs)
  rcases horder with hlt | ⟨_, hvelocity | ⟨heq, _⟩⟩
  · exact (hposition.not_lt hlt).elim
  · exact hvelocity
  · exact (hrs.ne ((toyGhostLabelPermutation X V t).injective (hV heq))).elim

end

end Boltzmann.Molecule

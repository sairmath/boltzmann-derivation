module

public import Boltzmann.HardSphere.Definition57PostcomposeLabelsCarrierInvariance
public import Boltzmann.HardSphere.RootedPenroseMolecule

/-!
# Orientation of canonical joinable pairs under the ambient action

Tracing the creation-trace transport obligation to its first concrete step.

The obligation is to relabel a physical base and carry its overlap schedule,
creation trace, and restriction realization along.  The schedule is a
duplicate-free list of `Definition510PossibleOverlap base`, so the first
question is whether that carrier is preserved by the ambient action.  It is
built from `Definition57CanonicalJoinableEdgePair`, and reading that definition
answers the question and explains why the earlier `.data`-only arguments do not
apply here.

A canonical joinable pair is a pair of edges whose *labels are strictly
increasing*:

    M.labels (lineOfEdge pair.1) < M.labels (lineOfEdge pair.2)

That is an order condition on labels, not a condition on molecule data.  An
admissible ambient normalization permutation is required only to fix root labels
and to map the window `Finset.Icc 1 N` into itself; it is not required to be
order preserving, and in general is not.  So relabeling genuinely changes which
oriented edge pairs are canonical.  This is the reason the creation-trace
transport is not the routine data-level bookkeeping that carried the pair
representatives and the retained classes.

What survives is the dichotomy proved here.  The two labels of a canonical pair
are distinct, so their images under an injective relabeling are distinct too,
and exactly one of the two orientations is canonical downstream.  Both cases are
constructed below.  Assembling them into a carrier bijection, and then
transporting the tagged creation chain along the resulting orientation swap, is
the remaining work; it is a statement about the Penrose construction rather than
bookkeeping, and nothing here discharges it.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

set_option autoImplicit false

noncomputable section

/-- The relabeled molecule reads each line label through the permutation. -/
@[simp]
theorem LabeledMolecule.postcomposeLabels_labels_apply (M : LabeledMolecule)
    (sigma : Equiv.Perm ℕ) (line : M.data.incidence.Line) :
    (M.postcomposeLabels sigma).labels line = sigma (M.labels line) := rfl

/-- The two lines of a canonical joinable pair carry distinct labels, so their
images under any permutation are distinct. -/
theorem Definition57CanonicalJoinableEdgePair.labels_ne_of_postcompose
    {M : LabeledMolecule} (sigma : Equiv.Perm ℕ)
    (pair : Definition57CanonicalJoinableEdgePair M) :
    sigma (M.labels (M.data.incidence.lineOfEdge pair.1.1)) ≠
      sigma (M.labels (M.data.incidence.lineOfEdge pair.1.2)) :=
  fun equal ↦ (ne_of_lt pair.2) (sigma.injective equal)

/-- Exactly one of the two orientations is canonical after relabeling. -/
theorem Definition57CanonicalJoinableEdgePair.orientation_dichotomy
    {M : LabeledMolecule} (sigma : Equiv.Perm ℕ)
    (pair : Definition57CanonicalJoinableEdgePair M) :
    sigma (M.labels (M.data.incidence.lineOfEdge pair.1.1)) <
        sigma (M.labels (M.data.incidence.lineOfEdge pair.1.2)) ∨
      sigma (M.labels (M.data.incidence.lineOfEdge pair.1.2)) <
        sigma (M.labels (M.data.incidence.lineOfEdge pair.1.1)) :=
  lt_or_gt_of_ne
    (Definition57CanonicalJoinableEdgePair.labels_ne_of_postcompose sigma pair)

/-- The order-preserving case: the same orientation stays canonical. -/
def Definition57CanonicalJoinableEdgePair.postcomposeLabels_keep
    {M : LabeledMolecule} {sigma : Equiv.Perm ℕ}
    (pair : Definition57CanonicalJoinableEdgePair M)
    (increasing :
      sigma (M.labels (M.data.incidence.lineOfEdge pair.1.1)) <
        sigma (M.labels (M.data.incidence.lineOfEdge pair.1.2))) :
    Definition57CanonicalJoinableEdgePair (M.postcomposeLabels sigma) :=
  ⟨pair.1, increasing⟩

/-- The order-reversing case: the swapped orientation is the canonical one. -/
def Definition57CanonicalJoinableEdgePair.postcomposeLabels_swap
    {M : LabeledMolecule} {sigma : Equiv.Perm ℕ}
    (pair : Definition57CanonicalJoinableEdgePair M)
    (decreasing :
      sigma (M.labels (M.data.incidence.lineOfEdge pair.1.2)) <
        sigma (M.labels (M.data.incidence.lineOfEdge pair.1.1))) :
    Definition57CanonicalJoinableEdgePair (M.postcomposeLabels sigma) :=
  ⟨pair.1.swap, decreasing⟩

/-- Both cases keep the same underlying unordered pair of edges: the transport
reorients, it never changes which two edges are joined. -/
theorem Definition57CanonicalJoinableEdgePair.postcomposeLabels_keep_val
    {M : LabeledMolecule} {sigma : Equiv.Perm ℕ}
    (pair : Definition57CanonicalJoinableEdgePair M)
    (increasing :
      sigma (M.labels (M.data.incidence.lineOfEdge pair.1.1)) <
        sigma (M.labels (M.data.incidence.lineOfEdge pair.1.2))) :
    (Definition57CanonicalJoinableEdgePair.postcomposeLabels_keep pair
      increasing).1 = pair.1 := rfl

/-- The swapped case, on the underlying pair. -/
theorem Definition57CanonicalJoinableEdgePair.postcomposeLabels_swap_val
    {M : LabeledMolecule} {sigma : Equiv.Perm ℕ}
    (pair : Definition57CanonicalJoinableEdgePair M)
    (decreasing :
      sigma (M.labels (M.data.incidence.lineOfEdge pair.1.2)) <
        sigma (M.labels (M.data.incidence.lineOfEdge pair.1.1))) :
    (Definition57CanonicalJoinableEdgePair.postcomposeLabels_swap pair
      decreasing).1 = pair.1.swap := rfl

/-! ## The orientation-swap bijection -/

/-- Reorient an edge pair so that its labels increase in the target molecule.

The same recipe serves both directions of the bijection below, which is why the
round trips reduce to the fact that `Prod.swap` is an involution. -/
def definition57CanonicalPairReorient (M : LabeledMolecule) (sigma : Equiv.Perm ℕ)
    (pair : Definition57CanonicalJoinableEdgePair M) :
    Definition57CanonicalJoinableEdgePair (M.postcomposeLabels sigma) := by
  classical
  by_cases increasing :
      sigma (M.labels (M.data.incidence.lineOfEdge pair.1.1)) <
        sigma (M.labels (M.data.incidence.lineOfEdge pair.1.2))
  · exact Definition57CanonicalJoinableEdgePair.postcomposeLabels_keep pair
      increasing
  · exact Definition57CanonicalJoinableEdgePair.postcomposeLabels_swap pair
      ((Definition57CanonicalJoinableEdgePair.orientation_dichotomy sigma
        pair).resolve_left increasing)

/-- Reorientation keeps the underlying unordered pair: the result is either the
pair itself or its swap. -/
theorem definition57CanonicalPairReorient_val (M : LabeledMolecule)
    (sigma : Equiv.Perm ℕ)
    (pair : Definition57CanonicalJoinableEdgePair M) :
    (definition57CanonicalPairReorient M sigma pair).1 = pair.1 ∨
      (definition57CanonicalPairReorient M sigma pair).1 = pair.1.swap := by
  classical
  unfold definition57CanonicalPairReorient
  by_cases increasing :
      sigma (M.labels (M.data.incidence.lineOfEdge pair.1.1)) <
        sigma (M.labels (M.data.incidence.lineOfEdge pair.1.2))
  · rw [dite_eq_left increasing]
    exact Or.inl rfl
  · rw [dite_eq_right increasing]
    exact Or.inr rfl

/-- Reorient a pair that is canonical downstream so that its labels increase in
the source molecule.

This cannot be obtained by reorienting along the inverse permutation: relabeling
twice does not return the original labeling definitionally, so the inverse is
built directly by the same recipe read in the source order. -/
def definition57CanonicalPairReorientBack (M : LabeledMolecule)
    (sigma : Equiv.Perm ℕ)
    (pair : Definition57CanonicalJoinableEdgePair (M.postcomposeLabels sigma)) :
    Definition57CanonicalJoinableEdgePair M := by
  classical
  by_cases increasing :
      M.labels (M.data.incidence.lineOfEdge pair.1.1) <
        M.labels (M.data.incidence.lineOfEdge pair.1.2)
  · exact ⟨pair.1, increasing⟩
  · refine ⟨pair.1.swap, ?_⟩
    have distinct : M.labels (M.data.incidence.lineOfEdge pair.1.1) ≠
        M.labels (M.data.incidence.lineOfEdge pair.1.2) := by
      intro equal
      exact (ne_of_lt pair.2) (congrArg sigma equal)
    exact (lt_or_gt_of_ne distinct).resolve_left increasing

theorem definition57CanonicalPairReorient_val_pos {M : LabeledMolecule}
    {sigma : Equiv.Perm ℕ} (pair : Definition57CanonicalJoinableEdgePair M)
    (increasing :
      sigma (M.labels (M.data.incidence.lineOfEdge pair.1.1)) <
        sigma (M.labels (M.data.incidence.lineOfEdge pair.1.2))) :
    (definition57CanonicalPairReorient M sigma pair).1 = pair.1 := by
  classical
  unfold definition57CanonicalPairReorient
  rw [dite_eq_left increasing]
  rfl

theorem definition57CanonicalPairReorient_val_neg {M : LabeledMolecule}
    {sigma : Equiv.Perm ℕ} (pair : Definition57CanonicalJoinableEdgePair M)
    (decreasing :
      ¬ sigma (M.labels (M.data.incidence.lineOfEdge pair.1.1)) <
        sigma (M.labels (M.data.incidence.lineOfEdge pair.1.2))) :
    (definition57CanonicalPairReorient M sigma pair).1 = pair.1.swap := by
  classical
  unfold definition57CanonicalPairReorient
  rw [dite_eq_right decreasing]
  rfl

theorem definition57CanonicalPairReorientBack_val_pos {M : LabeledMolecule}
    {sigma : Equiv.Perm ℕ}
    (pair : Definition57CanonicalJoinableEdgePair (M.postcomposeLabels sigma))
    (increasing :
      M.labels (M.data.incidence.lineOfEdge pair.1.1) <
        M.labels (M.data.incidence.lineOfEdge pair.1.2)) :
    (definition57CanonicalPairReorientBack M sigma pair).1 = pair.1 := by
  classical
  unfold definition57CanonicalPairReorientBack
  rw [dite_eq_left increasing]

theorem definition57CanonicalPairReorientBack_val_neg {M : LabeledMolecule}
    {sigma : Equiv.Perm ℕ}
    (pair : Definition57CanonicalJoinableEdgePair (M.postcomposeLabels sigma))
    (decreasing :
      ¬ M.labels (M.data.incidence.lineOfEdge pair.1.1) <
        M.labels (M.data.incidence.lineOfEdge pair.1.2)) :
    (definition57CanonicalPairReorientBack M sigma pair).1 = pair.1.swap := by
  classical
  unfold definition57CanonicalPairReorientBack
  rw [dite_eq_right decreasing]

/-- The orientation-swap bijection between the canonical joinable pairs of a
molecule and those of its relabeling.

Both directions reorder the same pair of edges, so the round trips are the
involutivity of `Prod.swap`. -/
def definition57CanonicalPairPostcomposeLabelsEquiv (M : LabeledMolecule)
    (sigma : Equiv.Perm ℕ) :
    Definition57CanonicalJoinableEdgePair M ≃
      Definition57CanonicalJoinableEdgePair (M.postcomposeLabels sigma) where
  toFun := definition57CanonicalPairReorient M sigma
  invFun := definition57CanonicalPairReorientBack M sigma
  left_inv pair := by
    classical
    refine Subtype.ext ?_
    by_cases increasing :
        sigma (M.labels (M.data.incidence.lineOfEdge pair.1.1)) <
          sigma (M.labels (M.data.incidence.lineOfEdge pair.1.2))
    · have forward := definition57CanonicalPairReorient_val_pos pair increasing
      have source : M.labels (M.data.incidence.lineOfEdge
            (definition57CanonicalPairReorient M sigma pair).1.1) <
          M.labels (M.data.incidence.lineOfEdge
            (definition57CanonicalPairReorient M sigma pair).1.2) := by
        rw [forward]; exact pair.2
      rw [definition57CanonicalPairReorientBack_val_pos _ source, forward]
    · have forward := definition57CanonicalPairReorient_val_neg pair increasing
      have source : ¬ M.labels (M.data.incidence.lineOfEdge
            (definition57CanonicalPairReorient M sigma pair).1.1) <
          M.labels (M.data.incidence.lineOfEdge
            (definition57CanonicalPairReorient M sigma pair).1.2) := by
        rw [forward]; exact asymm pair.2
      rw [definition57CanonicalPairReorientBack_val_neg _ source, forward]
      exact Prod.swap_swap _
  right_inv pair := by
    classical
    refine Subtype.ext ?_
    by_cases increasing :
        M.labels (M.data.incidence.lineOfEdge pair.1.1) <
          M.labels (M.data.incidence.lineOfEdge pair.1.2)
    · have backward :=
        definition57CanonicalPairReorientBack_val_pos pair increasing
      have target : sigma (M.labels (M.data.incidence.lineOfEdge
            (definition57CanonicalPairReorientBack M sigma pair).1.1)) <
          sigma (M.labels (M.data.incidence.lineOfEdge
            (definition57CanonicalPairReorientBack M sigma pair).1.2)) := by
        rw [backward]; exact pair.2
      rw [definition57CanonicalPairReorient_val_pos _ target, backward]
    · have backward :=
        definition57CanonicalPairReorientBack_val_neg pair increasing
      have target : ¬ sigma (M.labels (M.data.incidence.lineOfEdge
            (definition57CanonicalPairReorientBack M sigma pair).1.1)) <
          sigma (M.labels (M.data.incidence.lineOfEdge
            (definition57CanonicalPairReorientBack M sigma pair).1.2)) := by
        rw [backward]; exact asymm pair.2
      rw [definition57CanonicalPairReorient_val_neg _ target, backward]
      exact Prod.swap_swap _

end

end Boltzmann.HardSphere

import Boltzmann.HardSphere.Definition57PostcomposeLabelsCarrierInvariance
import Boltzmann.HardSphere.RootedPenroseMolecule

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

end

end Boltzmann.HardSphere

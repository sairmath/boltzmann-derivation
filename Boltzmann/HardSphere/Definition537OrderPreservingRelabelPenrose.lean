module

public import Boltzmann.HardSphere.Definition537PossibleOverlapRelabelEquiv

/-!
# The relabelings under which the Penrose order is invariant

The previous step established that the Penrose selection forest does not survive
an arbitrary ambient relabeling, because the selection keeps the *least* parent
candidate in a linear order whose leading components are particle labels, and an
admissible ambient permutation need not preserve the order of labels.

Reading the source shows that this is not an artifact of the formalization.  In
the proof of Proposition 5.10, right where the linear ordering on edge pairs is
introduced, the paper records exactly the same restriction: the ordering "is
invariant if we relabel the non-root particles, but keeping the order of
particle labels within each component".  So the obstruction is the paper's own,
and the paper names the condition that removes it.

This file records that condition and proves what it buys.  A relabeling that
preserves the order of the labels involved leaves every canonical joinable pair
in its original orientation, so the reorientation map is the identity on
underlying pairs and no swap ever happens.  That is the precise sense in which
the earlier obstruction is confined to order-scrambling relabelings.

`Definition537AmbientNormalizationPermutation` is deliberately not changed.  It
has two fields, root fixing and window preservation, and adding a third would
alter a definition consumed across the equation-(5.37) development for the sake
of one branch that does not need it.  The condition is stated separately, so a
caller who wants the Penrose transport can require it and a caller who does not
is unaffected.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

set_option autoImplicit false

noncomputable section

/-- A permutation preserving the order of the labels carried by a molecule's
lines.

This is the condition the proof of Proposition 5.10 names when it observes that
the linear ordering on edge pairs is invariant under relabelings that keep the
order of particle labels. -/
def Definition537LabelOrderPreserving (M : LabeledMolecule)
    (sigma : Equiv.Perm ℕ) : Prop :=
  ∀ first second : M.data.incidence.Line,
    M.labels first < M.labels second → sigma (M.labels first) < sigma (M.labels second)

/-- Under an order-preserving relabeling the reorientation keeps every canonical
joinable pair as it stands. -/
theorem definition57CanonicalPairReorient_val_of_orderPreserving
    {M : LabeledMolecule} {sigma : Equiv.Perm ℕ}
    (preserving : Definition537LabelOrderPreserving M sigma)
    (pair : Definition57CanonicalJoinableEdgePair M) :
    (definition57CanonicalPairReorient M sigma pair).1 = pair.1 :=
  definition57CanonicalPairReorient_val_pos pair
    (preserving (M.data.incidence.lineOfEdge pair.1.1)
      (M.data.incidence.lineOfEdge pair.1.2) pair.2)

/-- Consequently the possible-overlap carrier equivalence keeps both edges of
every overlap, so no reorientation occurs anywhere in the schedule. -/
theorem definition510PossibleOverlapRelabelEquiv_val_of_orderPreserving
    {N ell s : ℕ} {sigma : Equiv.Perm ℕ}
    (admissible : Definition537AmbientNormalizationPermutation N s sigma)
    {base : Definition55FullOneLayerCMolecule N ell}
    (preserving :
      Definition537LabelOrderPreserving (definition510BaseLabeledMolecule base)
        sigma)
    (overlap : Definition510PossibleOverlap base) :
    ((definition510PossibleOverlapRelabelEquiv admissible base overlap).1.1 =
      overlap.1.1) :=
  definition57CanonicalPairReorient_val_of_orderPreserving preserving overlap.1

/-- In particular both edges of every overlap are kept, which is what the
Penrose order comparison reads. -/
theorem definition510PossibleOverlapRelabelEquiv_edges_of_orderPreserving
    {N ell s : ℕ} {sigma : Equiv.Perm ℕ}
    (admissible : Definition537AmbientNormalizationPermutation N s sigma)
    {base : Definition55FullOneLayerCMolecule N ell}
    (preserving :
      Definition537LabelOrderPreserving (definition510BaseLabeledMolecule base)
        sigma)
    (overlap : Definition510PossibleOverlap base) :
    ((definition510PossibleOverlapRelabelEquiv admissible base
        overlap).firstEdge = overlap.firstEdge) ∧
      ((definition510PossibleOverlapRelabelEquiv admissible base
        overlap).secondEdge = overlap.secondEdge) := by
  have pair_eq :=
    definition510PossibleOverlapRelabelEquiv_val_of_orderPreserving admissible
      preserving overlap
  constructor
  · show (definition510PossibleOverlapRelabelEquiv admissible base
      overlap).1.1.1 = _
    rw [pair_eq]
    rfl
  · show (definition510PossibleOverlapRelabelEquiv admissible base
      overlap).1.1.2 = _
    rw [pair_eq]
    rfl

end

end Boltzmann.HardSphere

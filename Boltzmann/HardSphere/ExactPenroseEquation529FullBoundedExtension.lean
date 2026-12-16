module

public import Boltzmann.HardSphere.ExactPenroseEquation529FullBoundedEquation515
public import Boltzmann.HardSphere.Definition514MarkedPenroseWeightNaturalityLocal

/-!
# Extending the full-bounded Penrose family to all one-layer molecules

Locked source: arXiv:2408.07818v3, Definition 5.7(2) and equation (5.15),
printed page 41.

The full-bounded equation-(5.15) endpoint produces a Penrose family indexed
by full bounded molecules, while the Section-5.4 marked chain consumes a
family indexed by every one-layer molecule.  This file extends a subdomain
family by zero outside the subdomain and shows that equation (5.15) holds at
every pair inside the subdomain, so that the full-bounded theorem feeds the
pair-local naturality of `Definition514MarkedPenroseWeightNaturalityLocal.lean`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped Classical

noncomputable section

variable {d N ell : ℕ}

/-- Membership in the full bounded domain, as a predicate on one-layer
molecules. -/
def Definition57IsFullBounded (N : ℕ) (M : Definition57OneLayerMolecule ell) : Prop :=
  Definition57LabelsInAmbientRange N M ∧ M.molecule.data.IsFull

/-- The full bounded molecule carried by a member of the domain. -/
def definition57FullBoundedOfIsFullBounded {M : Definition57OneLayerMolecule ell}
    (h : Definition57IsFullBounded N M) : Definition57FullBoundedOneLayerMolecule N ell :=
  ⟨⟨M, h.1⟩, h.2⟩

/-- Extend a full-bounded Penrose family by zero to every one-layer molecule. -/
def definition57FullBoundedPenroseExtend
    (penrose : Definition57SubdomainCarrierExactPenroseFamily d
      (definition57FullBoundedEmbedding N ell)) :
    Definition57CarrierExactPenroseFamily d ell :=
  fun M =>
    if h : Definition57IsFullBounded N M then penrose (definition57FullBoundedOfIsFullBounded h)
    else 0

theorem definition57FullBoundedPenroseExtend_of_isFullBounded
    (penrose : Definition57SubdomainCarrierExactPenroseFamily d
      (definition57FullBoundedEmbedding N ell))
    {M : Definition57OneLayerMolecule ell} (h : Definition57IsFullBounded N M) :
    definition57FullBoundedPenroseExtend penrose M =
      penrose (definition57FullBoundedOfIsFullBounded h) := by
  simp [definition57FullBoundedPenroseExtend, h]

/-- **Equation (5.15) at every pair inside the full bounded domain**, for the
extended family, from the full-bounded equation (5.15). -/
theorem definition57FullBoundedPenroseExtend_equation515AtPair
    {penrose : Definition57SubdomainCarrierExactPenroseFamily d
      (definition57FullBoundedEmbedding N ell)}
    (h515 : Definition57FullBoundedEquation515CarrierExact d N ell penrose)
    {source target : Definition57OneLayerMolecule ell}
    (hsource : Definition57IsFullBounded N source)
    (htarget : Definition57IsFullBounded N target)
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule) :
    Definition57Equation515AtPair (definition57FullBoundedPenroseExtend penrose) relabeling := by
  unfold Definition57Equation515AtPair
  rw [definition57FullBoundedPenroseExtend_of_isFullBounded penrose hsource,
    definition57FullBoundedPenroseExtend_of_isFullBounded penrose htarget]
  exact h515 (definition57FullBoundedOfIsFullBounded hsource)
    (definition57FullBoundedOfIsFullBounded htarget) relabeling

/-- The instance of (5.15) needed by a marked order-preserving isomorphism
between full bounded marked molecules. -/
theorem Definition514MarkedOrderPreservingIso.equation515Instance_ofFullBounded
    {parameters : Definition57Parameters} {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedOrderPreservingIso source target)
    {penrose : Definition57SubdomainCarrierExactPenroseFamily d
      (definition57FullBoundedEmbedding N ell)}
    (h515 : Definition57FullBoundedEquation515CarrierExact d N ell penrose)
    (hsource : Definition57IsFullBounded N (definition514MarkedOneLayerMolecule source))
    (htarget : Definition57IsFullBounded N (definition514MarkedOneLayerMolecule target)) :
    iso.Equation515Instance (penrose := definition57FullBoundedPenroseExtend penrose) :=
  definition57FullBoundedPenroseExtend_equation515AtPair h515 hsource htarget _

end

end Boltzmann.HardSphere

module

public import Boltzmann.Molecule.ActualODeletionPrefix
public import Boltzmann.Molecule.ODeletionAtomLineTransport

/-!
# Retained atom and line readers for an actual partial O-deletion prefix

The existing certified prefix determines a backward embedding of all target
atoms into the original source and a forward equivalence of particle lines.
The one-step retained-carrier laws compose to exact atom-line incidence,
atom-kind and physical-layer readback. The prefix may be empty and may
retain O-atoms; no all-O-deletion or supplied reader law is required.

These are readers of the supplied actual surgeries. They do not realize
Definition 12.8's chosen sites, identify its component graph or thin-index
assignment, or transport an Option 1 cut/cleanup run.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletionPrefix

noncomputable section

/-- Read each final atom as its exact retained original atom. Injectivity
comes from the actual one-step inverse atom equivalences, not a cardinality
choice or an all-C identification. -/
def retainedAtomEmbedding :
    {source target : MoleculeData} → ODeletionPrefix source target →
      target.incidence.Atom ↪ source.incidence.Atom
  | _, _, .done _ _ => ⟨fun atom => atom, fun _ _ equal => equal⟩
  | _, _, .step first rest =>
      { toFun := fun atom =>
          (first.atomEquiv.symm (retainedAtomEmbedding rest atom)).val
        inj' := by
          intro a b equal
          apply (retainedAtomEmbedding rest).injective
          exact first.atomEquiv.symm.injective (Subtype.ext equal) }

/-- Compose the supplied surgeries' genuine line equivalences in their
actual order, including every retained empty line. -/
def lineEquiv :
    {source target : MoleculeData} → ODeletionPrefix source target →
      source.incidence.Line ≃ target.incidence.Line
  | _, _, .done _ _ => Equiv.refl _
  | _, _, .step first rest => first.lineEquiv.trans (lineEquiv rest)

/-- A final atom lies on the transported line exactly when its SAME
retained original atom lies on the original line. Both C and O atoms are
covered by the one-step retained-atom incidence theorem. -/
theorem atomOnLine_retainedAtomEmbedding_iff
    {source target : MoleculeData} (trace : ODeletionPrefix source target) :
    ∀ (atom : target.incidence.Atom) (line : source.incidence.Line),
      target.incidence.AtomOnLine atom (trace.lineEquiv line) ↔
        source.incidence.AtomOnLine (trace.retainedAtomEmbedding atom) line := by
  induction trace with
  | done _ _ =>
      intro atom line
      rfl
  | step first rest ih =>
      intro atom line
      have firstRead := first.atomOnLine_atomEquiv_iff
        (first.atomEquiv.symm (rest.retainedAtomEmbedding atom)) line
      exact (ih atom (first.lineEquiv line)).trans (by
        simpa only [retainedAtomEmbedding, Function.Embedding.coeFn_mk,
          Equiv.apply_symm_apply] using firstRead)

/-- The backward reader preserves the actual atom kind without assuming
that the target is a C-molecule. -/
theorem atomKind_retainedAtomEmbedding
    {source target : MoleculeData} (trace : ODeletionPrefix source target) :
    ∀ atom : target.incidence.Atom,
      target.incidence.atomKind atom =
        source.incidence.atomKind (trace.retainedAtomEmbedding atom) := by
  induction trace with
  | done _ _ =>
      intro atom
      rfl
  | step first rest ih =>
      intro atom
      have firstRead := first.atomKind_map
        (first.atomEquiv.symm (rest.retainedAtomEmbedding atom))
      exact (ih atom).trans (by
        simpa only [retainedAtomEmbedding, Function.Embedding.coeFn_mk,
          Equiv.apply_symm_apply] using firstRead)

/-- The actual prefix produces both the bounds identification and exact
typed physical-layer readback for every retained atom. No layer equality
or cast is supplied by the caller, and no thin index is asserted. -/
theorem atomLayer_retainedAtomEmbedding
    {source target : MoleculeData} (trace : ODeletionPrefix source target) :
    ∃ bounds : source.layers.bounds = target.layers.bounds,
      ∀ atom : target.incidence.Atom,
        target.layers.atomLayer atom = AtomLayer.cast bounds
          (source.layers.atomLayer (trace.retainedAtomEmbedding atom)) := by
  induction trace with
  | done _ _ =>
      exact ⟨rfl, fun _ => rfl⟩
  | step first rest ih =>
      obtain ⟨restBounds, restRead⟩ := ih
      refine ⟨first.bounds_eq.trans restBounds, ?_⟩
      intro atom
      apply Subtype.ext
      have later := congrArg Subtype.val (restRead atom)
      have earlier := congrArg Subtype.val (first.atomLayer_map
        (first.atomEquiv.symm (rest.retainedAtomEmbedding atom)))
      simp only [AtomLayer.val_cast] at later
      simp only [Equiv.apply_symm_apply, AtomLayer.val_cast] at earlier
      simpa only [retainedAtomEmbedding, Function.Embedding.coeFn_mk,
        AtomLayer.val_cast] using later.trans earlier

end

end Boltzmann.Molecule.ODeletionPrefix

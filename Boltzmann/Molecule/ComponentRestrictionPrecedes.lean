module

public import Boltzmann.Molecule.ComponentRestrictionDeletedClusters

/-!
# Parent paths under restriction to complete molecule components

The actual atom decoder of any `ComponentRestrictionRealization` preserves
and reflects `Parent` and the paper's strict `Precedes` relation.  The reverse
path construction uses closure of selected complete components under every
parent bond; it does not assume that intermediate atoms were retained.

The convention is unchanged: `Precedes lower upper` is a nonempty parent
path from `upper` to `lower`.  These statements concern incidence only, not
clock comparisons, certified overlap order, or dynamics.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ComponentRestrictionRealization

noncomputable section

variable {source target : MoleculeData}
variable {components : Finset source.incidence.MoleculeComponent}

/-- Existential parent bonds are preserved and reflected by the actual
restriction atom map. -/
theorem parent_iff
    (realization : ComponentRestrictionRealization source target components)
    (parent child : ComponentRestrictionAtom source components) :
    target.incidence.Parent (realization.atomEquiv parent)
        (realization.atomEquiv child) ↔
      source.incidence.Parent parent.1 child.1 := by
  constructor
  · rintro ⟨edge, hparent⟩
    let retainedEdge := realization.edgeEquiv.symm edge
    have hnamed : target.incidence.ParentVia
        (realization.edgeEquiv retainedEdge)
        (realization.atomEquiv parent) (realization.atomEquiv child) := by
      simpa [retainedEdge] using hparent
    exact ⟨retainedEdge.1,
      (realization.parentVia_iff retainedEdge parent child).mp hnamed⟩
  · rintro ⟨edge, hparent⟩
    let retainedEdge : ComponentRestrictionEdge source components :=
      ⟨edge, realization.edge_mem_of_atom_mem parent.2 hparent.2.1⟩
    exact ⟨realization.edgeEquiv retainedEdge,
      (realization.parentVia_iff retainedEdge parent child).mpr hparent⟩

/-- A parent bond has either both atoms retained or neither atom retained.
This is proved using its actual incident edge, not an assumed owner map. -/
theorem atom_mem_iff_of_parent
    (realization : ComponentRestrictionRealization source target components)
    {parent child : source.incidence.Atom}
    (hparent : source.incidence.Parent parent child) :
    parent ∈ source.atomsInMoleculeComponents components ↔
      child ∈ source.atomsInMoleculeComponents components := by
  rcases hparent with ⟨edge, hbond⟩
  constructor
  · intro hselected
    have hedge := realization.edge_mem_of_atom_mem hselected hbond.2.1
    apply (source.mem_atomsInMoleculeComponents_iff components child).mpr
    exact ⟨edge, .top,
      (source.mem_edgesInMoleculeComponents_iff components edge).mp hedge,
      hbond.2.2⟩
  · intro hselected
    have hedge := realization.edge_mem_of_atom_mem hselected hbond.2.2
    apply (source.mem_atomsInMoleculeComponents_iff components parent).mpr
    exact ⟨edge, .bottom,
      (source.mem_edgesInMoleculeComponents_iff components edge).mp hedge,
      hbond.2.1⟩

/-- Retention is constant along every actual nonempty parent path. -/
theorem atom_mem_iff_of_precedes
    (realization : ComponentRestrictionRealization source target components)
    {lower upper : source.incidence.Atom}
    (hprecedes : source.incidence.Precedes lower upper) :
    lower ∈ source.atomsInMoleculeComponents components ↔
      upper ∈ source.atomsInMoleculeComponents components := by
  change Relation.TransGen source.incidence.Parent upper lower at hprecedes
  induction hprecedes with
  | single hparent =>
      exact (realization.atom_mem_iff_of_parent hparent).symm
  | tail _ hparent ih =>
      exact (realization.atom_mem_iff_of_parent hparent).symm.trans ih

private theorem parentPath_map
    (realization : ComponentRestrictionRealization source target components)
    {upper lower : source.incidence.Atom}
    (walk : Relation.TransGen source.incidence.Parent upper lower) :
    ∀ (hupper : upper ∈ source.atomsInMoleculeComponents components)
      (hlower : lower ∈ source.atomsInMoleculeComponents components),
      Relation.TransGen target.incidence.Parent
        (realization.atomEquiv ⟨upper, hupper⟩)
        (realization.atomEquiv ⟨lower, hlower⟩) := by
  induction walk with
  | single hparent =>
      intro hupper hlower
      exact .single
        ((realization.parent_iff ⟨_, hupper⟩ ⟨_, hlower⟩).mpr hparent)
  | tail _ hparent ih =>
      intro hupper hlower
      have hmiddle := (realization.atom_mem_iff_of_parent hparent).mpr hlower
      exact (ih hupper hmiddle).tail
        ((realization.parent_iff ⟨_, hmiddle⟩ ⟨_, hlower⟩).mpr hparent)

/-- Exact strict-order equivalence on the literal retained source atoms.
The source path is allowed to be supplied before any of its intermediate
atoms have been exhibited in the restriction. -/
theorem precedes_iff
    (realization : ComponentRestrictionRealization source target components)
    (lower upper : ComponentRestrictionAtom source components) :
    target.incidence.Precedes (realization.atomEquiv lower)
        (realization.atomEquiv upper) ↔
      source.incidence.Precedes lower.1 upper.1 := by
  constructor
  · intro hprecedes
    change Relation.TransGen target.incidence.Parent
      (realization.atomEquiv upper) (realization.atomEquiv lower) at hprecedes
    have hlift := hprecedes.lift
      (fun atom => (realization.atomEquiv.symm atom).1)
      (by
        intro parent child hparent
        apply (realization.parent_iff
          (realization.atomEquiv.symm parent)
          (realization.atomEquiv.symm child)).mp
        simpa using hparent)
    simpa only [Function.onFun, RawIncidence.Precedes, Equiv.symm_apply_apply] using hlift
  · intro hprecedes
    exact parentPath_map realization hprecedes upper.2 lower.2

/-- Decoder form of strict-order preservation and reflection for arbitrary
actual target atoms, without any chosen representatives. -/
theorem precedes_iff_source
    (realization : ComponentRestrictionRealization source target components)
    (lower upper : target.incidence.Atom) :
    target.incidence.Precedes lower upper ↔
      source.incidence.Precedes (realization.atomEquiv.symm lower).1
        (realization.atomEquiv.symm upper).1 := by
  simpa only [Equiv.apply_symm_apply] using realization.precedes_iff
    (realization.atomEquiv.symm lower) (realization.atomEquiv.symm upper)

end

end Boltzmann.Molecule.ComponentRestrictionRealization

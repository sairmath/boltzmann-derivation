import Boltzmann.Molecule.DisjointUnion
import Boltzmann.Molecule.Definition320
import Boltzmann.Molecule.EmptyLineMolecule

/-!
# Adjoining the atom-free summand

Deciding whether a Definition-3.20 representative can carry an atom-free line
occurring in no layer needs the coproduct with `emptyLineData` to be compared,
clause by clause, with the original molecule.  `DisjointUnion` carries the
well-formedness certificates across but proves nothing about layers, layer
components or layer clusters, so those comparisons have to be built.

This module starts them.  It identifies the atoms of a layer of the coproduct
with those of the original molecule, and lifts that identification to the
subtype the bond components are a quotient of.

It does not yet transport the components themselves, the clusters, the cluster
numbers, or the crossing lines, and it establishes no Definition-3.20 clause.
-/

namespace Boltzmann.Molecule

namespace MoleculeData

open RawIncidence

variable (M : MoleculeData)

/-- The coproduct with the atom-free summand, over the molecule's own layer
interval. -/
abbrev withAtomFreeLine : MoleculeData :=
  disjointUnionData M (emptyLineData M.layers.bounds) rfl

@[simp] theorem withAtomFreeLine_bounds :
    M.withAtomFreeLine.layers.bounds = M.layers.bounds := rfl

/-- **The atoms of a layer are unchanged.**

An atom of the coproduct named by the molecule lies in a layer exactly when it
does in the molecule.  The atom of the coproduct is passed separately with its
naming equation, because the coproduct's atom carrier and the codomain of the
naming embedding are equal only up to unfolding the carrier counts. -/
theorem mem_atomsAt_withAtomFreeLine (layer : AtomLayer M.layers.bounds)
    (atom : M.incidence.Atom)
    (unionAtom : M.withAtomFreeLine.incidence.Atom)
    (naming : unionAtom = inlAtom M.incidence (emptyLineData M.layers.bounds).incidence atom) :
    unionAtom ∈ M.withAtomFreeLine.layers.atomsAt layer ↔
      atom ∈ M.layers.atomsAt layer := by
  rw [LayerData.mem_atomsAt, LayerData.mem_atomsAt, naming]
  exact iff_of_eq (congrArg (fun l => l = layer)
    (disjointUnionLayers_atomLayer_inl M (emptyLineData M.layers.bounds) rfl
      atom))

/-- The summand contributes no atom to any layer of the coproduct, because it
has no atoms at all. -/
theorem atomFreeSummand_atom_isEmpty :
    IsEmpty (emptyLineData M.layers.bounds).incidence.Atom :=
  ⟨fun atom => (Identity.equivFin atom).elim0⟩

/-! ## The atom carrier is unchanged -/

instance atomFreeSummandAtomIsEmpty :
    IsEmpty (emptyLineData M.layers.bounds).incidence.Atom :=
  atomFreeSummand_atom_isEmpty M

/-- **The coproduct has the molecule's atoms**, since the summand has none. -/
noncomputable def atomEquiv :
    M.incidence.Atom ≃ M.withAtomFreeLine.incidence.Atom :=
  (Equiv.sumEmpty M.incidence.Atom
      (emptyLineData M.layers.bounds).incidence.Atom).symm.trans
    (disjointUnionAtomEquiv M.incidence
      (emptyLineData M.layers.bounds).incidence)

@[simp] theorem atomEquiv_apply (atom : M.incidence.Atom) :
    atomEquiv M atom =
      inlAtom M.incidence (emptyLineData M.layers.bounds).incidence atom :=
  rfl

/-- **The atoms of one layer are unchanged**, as a literal equivalence of the
carriers the bond components are a quotient of. -/
noncomputable def atomInLayerEquiv (layer : AtomLayer M.layers.bounds) :
    AtomIn M.incidence (M.layers.atomsAt layer) ≃
      AtomIn M.withAtomFreeLine.incidence
        (M.withAtomFreeLine.layers.atomsAt layer) :=
  (Equiv.subtypeEquiv (atomEquiv M) fun atom =>
    (mem_atomsAt_withAtomFreeLine M layer atom (atomEquiv M atom) rfl).symm)

end MoleculeData

end Boltzmann.Molecule

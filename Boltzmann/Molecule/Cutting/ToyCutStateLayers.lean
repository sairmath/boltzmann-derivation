module

public import Boltzmann.Molecule.Cutting.ToyCutStateFreeMap
public import Boltzmann.Molecule.Cutting.ToyCutOperationCarriers

/-!
# Original atom layers through actual state cuts

The current state correspondence is assumed to read the original atom
layers correctly.  The already constructed actual fixed transition and
free output map preserve that fact, by their original-atom decoders and
the actual output's inherited atom layer.  Only the natural layer value
is compared: no equality of the two molecules' layer-count types, line
lifespans, goodness predicates, or support measures is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section

variable (M : RawIncidence) (S : Finset M.Atom) (layers : LayerData M)
  {data : MoleculeData}
  (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)

/-- The actual next fixed remainder keeps the original layer value of
every surviving atom. The input layer invariant concerns only the current
state map; the corresponding conclusion for the next map is derived. -/
theorem toyCutStateTransition_atomLayer (hC : M.IsCMolecule)
    (hdata : data.WellFormed)
    (hLayer : ∀ a : (M.toyRefinementPiece S S).Atom,
      (data.layers.atomLayer (stateMap.atoms a)).val =
        (layers.atomLayer (M.toyFreeAtomEquiv S a).val).val)
    (A : Finset M.Atom) (a : (M.toyRefinementPiece (S \ A) (S \ A)).Atom) :
    ((data.toyCutOutput hdata (M.toyCutStateSelection S stateMap A) false).layers.atomLayer
      ((M.toyCutStateTransition S stateMap hC hdata A).atoms a)).val =
        (layers.atomLayer (M.toyFreeAtomEquiv (S \ A) a).val).val := by
  rw [data.toyCutOutput_atomLayer]
  have h := hLayer (stateMap.atoms.symm
    (data.toyCutOutputAtoms hdata (M.toyCutStateSelection S stateMap A) false
      ((M.toyCutStateTransition S stateMap hC hdata A).atoms a)).val)
  rw [Equiv.apply_symm_apply] at h
  exact h.trans (congrArg (fun atom => (layers.atomLayer atom).val)
    (M.toyCutStateTransition_atom_decode S stateMap hC hdata A a))

/-- The actual free output keeps the original layer value of every
selected atom. Original path well-formedness and `A ⊆ S` are the inputs
of the existing free map, not additional target layer assumptions. -/
theorem toyCutStateFreeMap_atomLayer (hpath : M.LinePathWellFormed)
    (hC : M.IsCMolecule) (hdata : data.WellFormed)
    (hLayer : ∀ a : (M.toyRefinementPiece S S).Atom,
      (data.layers.atomLayer (stateMap.atoms a)).val =
        (layers.atomLayer (M.toyFreeAtomEquiv S a).val).val)
    (A : Finset M.Atom) (hAS : A ⊆ S) (a : (M.toyRefinementPiece S A).Atom) :
    ((data.toyCutOutput hdata (M.toyCutStateSelection S stateMap A) true).layers.atomLayer
      ((M.toyCutStateFreeMap S stateMap hpath hC hdata A hAS).atoms a)).val =
        (layers.atomLayer (M.toyFreeAtomEquiv A a).val).val := by
  rw [data.toyCutOutput_atomLayer]
  have h := hLayer (stateMap.atoms.symm
    (data.toyCutOutputAtoms hdata (M.toyCutStateSelection S stateMap A) true
      ((M.toyCutStateFreeMap S stateMap hpath hC hdata A hAS).atoms a)).val)
  rw [Equiv.apply_symm_apply] at h
  exact h.trans (congrArg (fun atom => (layers.atomLayer atom).val)
    (M.toyCutStateFreeMap_atom_decode S stateMap hpath hC hdata A hAS a))

end
end Boltzmann.Molecule.RawIncidence

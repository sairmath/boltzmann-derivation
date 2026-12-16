module

public import Boltzmann.Molecule.Cutting.ToyCutInitialFreeMap
public import Boltzmann.Molecule.Cutting.ToyModelIIUpper

/-!
# The saved upper state after Model II's original lower free cut

The lower initial map and this upper map refer to the same original cut D.
The upper state is the actual saved fixed output, with prototype U rather
than a new whole-molecule initial state. Its reader and layers retain the
same original source identities. No lower or upper run is selected here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

private def upperStateMapPackage (data : MoleculeData) (hdata : data.WellFormed)
    (U D : Finset data.incidence.Atom) : Type :=
    { map : (data.incidence.toyRefinementPiece U U).ToyCutIncidenceMap
        (data.toyCutOutput hdata D false).incidence //
      (∀ (d : ℕ) (p : (data.incidence.toyRefinementPiece U U).Port)
        (z : Definition73AllEdgeRealAssociatedVariables d data.incidence),
        (data.toyCutOutputReader hdata D false d z).1
          ((data.toyCutOutput hdata D false).incidence.portEdge (map.ports p)) =
          z.1 (data.incidence.portEdge (data.incidence.toyFreePortEquiv U p).val) ∧
        (data.toyCutOutputReader hdata D false d z).2
          ((data.toyCutOutput hdata D false).incidence.portAtom (map.ports p)) =
          z.2 (data.incidence.portAtom (data.incidence.toyFreePortEquiv U p).val)) ∧
      (∀ a : (data.incidence.toyRefinementPiece U U).Atom,
        ((data.toyCutOutput hdata D false).layers.atomLayer (map.atoms a)).val =
          (data.layers.atomLayer (data.incidence.toyFreeAtomEquiv U a).val).val) }

private def modelIIUpperStateMapData (data : MoleculeData) (hdata : data.WellFormed)
    {orientation : data.incidence.BondOrientationWellFormed}
    {U D : Finset data.incidence.Atom} {rho : ℕ}
    (hmodel : data.incidence.ToyTwoLayerStructure orientation U D rho) :
    upperStateMapPackage data hdata U D := by
  let M := data.incidence
  let B := M.toyCutStateSelection (data := data) Finset.univ M.toyCutInitialStateMap D
  have result : upperStateMapPackage data hdata (Finset.univ \ D) B := by
    refine ⟨M.toyCutStateTransition Finset.univ M.toyCutInitialStateMap
      hmodel.cMolecule hdata D, ?_, ?_⟩
    · intro d p z
      exact M.toyCutStateTransition_reader_port Finset.univ M.toyCutInitialStateMap
        d id (by intro q w; exact ⟨rfl, rfl⟩) hmodel.cMolecule hdata D p z
    · intro a
      exact M.toyCutStateTransition_atomLayer Finset.univ data.layers
        M.toyCutInitialStateMap hmodel.cMolecule hdata (by intro b; rfl) D a
  exact cast (congrArg₂ (upperStateMapPackage data hdata)
    hmodel.upper_complement (data.toyCutInitialStateSelection_eq D)) result

/-- The public fixed-state transition at the original initial map, with
the original two-layer complement identity selecting its upper prototype. -/
def toyCutModelIIUpperStateMap (data : MoleculeData) (hdata : data.WellFormed)
    {orientation : data.incidence.BondOrientationWellFormed}
    {U D : Finset data.incidence.Atom} {rho : ℕ}
    (hmodel : data.incidence.ToyTwoLayerStructure orientation U D rho) :
    (data.incidence.toyRefinementPiece U U).ToyCutIncidenceMap
      (data.toyCutOutput hdata D false).incidence :=
  (modelIIUpperStateMapData data hdata hmodel).val

/-- The saved upper output reads the original phase and event time at
every corresponding upper port, from the same original-source reader. -/
theorem toyCutModelIIUpperStateMap_reader_port (data : MoleculeData)
    (hdata : data.WellFormed)
    {orientation : data.incidence.BondOrientationWellFormed}
    {U D : Finset data.incidence.Atom} {rho : ℕ}
    (hmodel : data.incidence.ToyTwoLayerStructure orientation U D rho) (d : ℕ) :
    ∀ (p : (data.incidence.toyRefinementPiece U U).Port)
      (z : Definition73AllEdgeRealAssociatedVariables d data.incidence),
    (data.toyCutOutputReader hdata D false d z).1
      ((data.toyCutOutput hdata D false).incidence.portEdge
        ((data.toyCutModelIIUpperStateMap hdata hmodel).ports p)) =
      z.1 (data.incidence.portEdge (data.incidence.toyFreePortEquiv U p).val) ∧
    (data.toyCutOutputReader hdata D false d z).2
      ((data.toyCutOutput hdata D false).incidence.portAtom
        ((data.toyCutModelIIUpperStateMap hdata hmodel).ports p)) =
      z.2 (data.incidence.portAtom (data.incidence.toyFreePortEquiv U p).val) :=
  (modelIIUpperStateMapData data hdata hmodel).property.1 d

/-- The saved upper state keeps each surviving atom's original layer value. -/
theorem toyCutModelIIUpperStateMap_atomLayer (data : MoleculeData)
    (hdata : data.WellFormed)
    {orientation : data.incidence.BondOrientationWellFormed}
    {U D : Finset data.incidence.Atom} {rho : ℕ}
    (hmodel : data.incidence.ToyTwoLayerStructure orientation U D rho) :
    ∀ a : (data.incidence.toyRefinementPiece U U).Atom,
    ((data.toyCutOutput hdata D false).layers.atomLayer
      ((data.toyCutModelIIUpperStateMap hdata hmodel).atoms a)).val =
      (data.layers.atomLayer (data.incidence.toyFreeAtomEquiv U a).val).val :=
  (modelIIUpperStateMapData data hdata hmodel).property.2

end
end Boltzmann.Molecule.MoleculeData

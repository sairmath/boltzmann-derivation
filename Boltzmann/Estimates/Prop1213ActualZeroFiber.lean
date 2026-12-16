module

public import Boltzmann.Estimates.ActualGlobalThinAssembly
public import Boltzmann.Molecule.LayerCutAtomComponents
public import Boltzmann.Molecule.Cutting.Prop1213Bounds

/-!
# Actual zero thin fibers retain whole physical-layer components

The zero-index criterion depends only on the actual temporal cut's
complete component. Literal parent naming makes it constant across every
original physical-layer bond. Thus the original zero fiber is bond-closed
and its induced atom components inject into the physical-layer components.
No zero-fiber component-count hypothesis is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.ActualLayerThinFiberTransport

private theorem owner_eq_of_adjacent
    {data : MoleculeData} (wf : data.WellFormed)
    {a b : data.incidence.Atom} (adjacent : data.incidence.BondAdjacent a b) :
    data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts a =
      data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts b := by
  have parent {x y : data.incidence.Atom} (joined : data.incidence.Parent x y) :
      data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts x =
        data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts y := by
    obtain ⟨edge, _, first, second⟩ := joined
    exact (data.incidence.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
      wf.atomsHaveTwoBottomPorts x .bottom edge first).symm.trans
      (data.incidence.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
        wf.atomsHaveTwoBottomPorts y .top edge second)
  exact adjacent.elim parent (fun joined => (parent joined).symm)

/-- A component-based actual-cut zero criterion makes the literal raw
zero thin fiber closed under original physical-layer bonds. -/
theorem q1213_actual_zero_fiber_closed
    (data : MoleculeData) (wf : data.WellFormed)
    (indices : ∀ layer : AtomLayer data.layers.bounds,
      (data.layerCutMoleculeData wf layer).incidence.Atom → ℕ)
    (layer : AtomLayer data.layers.bounds)
    (P : (data.layerCutMoleculeData wf layer).incidence.MoleculeComponent → Prop)
    (criterion : ∀ a, indices layer a = 0 ↔
      P ((data.layerCutMoleculeData wf layer).incidence.moleculeComponentOfAtom
        (data.layerCutMoleculeData_wellFormed wf layer).atomsHaveTwoBottomPorts a)) :
    data.incidence.tr129BondClosedIn (data.layers.atomsAt layer)
      ((actualGlobalThinRefinement data wf indices).atomsAtThin ⟨layer, 0⟩) := by
  intro a aZero b bLayer adjacent
  let R := actualGlobalThinRefinement data wf indices
  have aLayer : a ∈ data.layers.atomsAt layer := data.incidence.tr129atomsAtThinZero_subset_atomsAt R layer aZero
  let aCut := data.layerCutAtomEquivIdentity layer ⟨a, aLayer⟩
  let bCut := data.layerCutAtomEquivIdentity layer ⟨b, bLayer⟩
  have aIndex : indices layer aCut = 0 := by
    apply (mem_namedThinFiber_iff data wf layer (indices layer) 0 ⟨a, aLayer⟩).mp
    rw [← actualGlobalThinRefinement_atomsAtThin_eq data wf indices ⟨layer, 0⟩]
    exact aZero
  have cutAdjacent := (data.layerCutRaw_bondAdjacent_naming_iff wf layer ⟨a, aLayer⟩ ⟨b, bLayer⟩).mpr adjacent
  have same := owner_eq_of_adjacent (data.layerCutMoleculeData_wellFormed wf layer) cutAdjacent
  have bIndex : indices layer bCut = 0 := by
    apply (criterion bCut).mpr
    rw [← same]
    exact (criterion aCut).mp aIndex
  rw [actualGlobalThinRefinement_atomsAtThin_eq data wf indices ⟨layer, 0⟩]
  exact (mem_namedThinFiber_iff data wf layer (indices layer) 0 ⟨b, bLayer⟩).mpr bIndex

/-- The actual zero fiber has at most the number of original physical
layer components, derived from its component-based zero criterion. -/
theorem q1213_actual_zero_fiber_component_bound
    (data : MoleculeData) (wf : data.WellFormed)
    (indices : ∀ layer : AtomLayer data.layers.bounds,
      (data.layerCutMoleculeData wf layer).incidence.Atom → ℕ)
    (layer : AtomLayer data.layers.bounds)
    (P : (data.layerCutMoleculeData wf layer).incidence.MoleculeComponent → Prop)
    (criterion : ∀ a, indices layer a = 0 ↔
      P ((data.layerCutMoleculeData wf layer).incidence.moleculeComponentOfAtom
        (data.layerCutMoleculeData_wellFormed wf layer).atomsHaveTwoBottomPorts a)) :
    data.incidence.bondComponentNumber ((actualGlobalThinRefinement data wf indices).atomsAtThin ⟨layer, 0⟩) ≤
      data.incidence.bondComponentNumber (data.layers.atomsAt layer) := by
  let R := actualGlobalThinRefinement data wf indices
  have subset := data.incidence.tr129atomsAtThinZero_subset_atomsAt R layer
  have closed := q1213_actual_zero_fiber_closed data wf indices layer P criterion
  have injective := data.incidence.b1213InclComponent_injective subset closed
  have bound := Nat.card_le_card_of_injective _ injective
  rw [data.incidence.b1213BondComponentNumber_eq _, data.incidence.b1213BondComponentNumber_eq _]
  exact bound

end Boltzmann.HardSphere

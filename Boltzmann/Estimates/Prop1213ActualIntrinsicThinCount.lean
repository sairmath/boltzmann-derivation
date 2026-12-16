module

public import Boltzmann.Estimates.ActualGlobalThinAssembly

/-!
# The actual canonical thin index retains its intrinsic physical-layer budget

The local Definition 12.8 index first bounds each positive fiber by the
current cut's cyclic-component count. Preserve that intrinsic bound before
charging it to a pre-deletion source. Exact literal cut/fiber transport
then gives the current raw physical layer's recollision number.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Combinatorics
open Boltzmann.Molecule.ActualLayerThinFiberTransport

private theorem whole_atom_rank (data : MoleculeData) (wf : data.WellFormed) :
    (data.incidence.atomBondMultigraph wf.bondOrientation).circuitRank =
      data.incidence.recollisionNumber wf.bondOrientation Finset.univ := by
  let h := wf.bondOrientation
  let comparison : FiniteUndirectedMultigraphIso (data.incidence.atomBondMultigraph h)
      (data.incidence.inducedBondMultigraph h Finset.univ) :=
    { vertexEquiv :=
        { toFun := fun atom => ⟨atom, Finset.mem_univ atom⟩
          invFun := Subtype.val
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      edgeEquiv :=
        { toFun := fun bond => ⟨bond, (data.incidence.mem_bondsWithin h Finset.univ bond).mpr
            ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
          invFun := Subtype.val
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      endpoints_map := fun _ => rfl }
  exact comparison.circuitRank_eq.trans
    (data.incidence.inducedBondMultigraph_circuitRank_eq_recollisionNumber h Finset.univ)

/-- The actual temporal cut's integer rho is exactly the current raw
physical layer's integer rho, including its actual component structure. -/
theorem q1213_actual_layer_cut_recollision_eq
    (data : MoleculeData) (wf : data.WellFormed) (layer : AtomLayer data.layers.bounds) :
    (data.layerCutMoleculeData wf layer).incidence.recollisionNumber
        (data.layerCutMoleculeData_wellFormed wf layer).bondOrientation Finset.univ =
      data.incidence.recollisionNumber wf.bondOrientation (data.layers.atomsAt layer) :=
  (whole_atom_rank (data.layerCutMoleculeData wf layer) (data.layerCutMoleculeData_wellFormed wf layer)).symm.trans
    (ActualLayerRawRecollisionTransport.layerCut_atomBond_circuitRank_eq_original_recollisionNumber data wf layer)

/-- The actual canonical positive thin fiber is bounded by its current
raw physical layer's rho, before any original-source budget comparison. -/
theorem q1213_actual_canonical_positive_fiber_count
    (data : MoleculeData) (wf : data.WellFormed) (layer : AtomLayer data.layers.bounds) (gamma : ℕ)
    (cap : ∀ c : (data.layerCutMoleculeData wf layer).incidence.MoleculeComponent,
      (data.layerCutMoleculeData wf layer).incidence.moleculeComponentRecollisionNumber
        (data.layerCutMoleculeData_wellFormed wf layer).bondOrientation c ≤ (gamma : ℤ)) :
    let cut := data.layerCutMoleculeData wf layer
    let wfCut := data.layerCutMoleculeData_wellFormed wf layer
    let rank := wfCut.def128_componentRank_le_of_componentCap gamma cap
    let index := cut.incidence.def128ThinIndex wfCut.bondOrientation wfCut.parentAcyclic gamma rank
    ∀ k : ℕ, 1 ≤ k → (data.incidence.bondComponentNumber (namedThinFiber data wf layer index k) : ℤ) ≤
      data.incidence.recollisionNumber wf.bondOrientation (data.layers.atomsAt layer) := by
  intro cut wfCut rank index k positive
  rw [layerCutThinFiber_bondComponentNumber_eq data wf layer index k]
  have count := cut.incidence.def128_bondComponentNumber_thinSet_le
    (hacyclic := wfCut.parentAcyclic) (gamma := gamma) (hrank := rank) positive
  have integral : (cut.incidence.bondComponentNumber (Finset.univ.filter fun a => index a = k) : ℤ) ≤
      (cut.incidence.cyclicComponentNumber wfCut.bondOrientation Finset.univ : ℤ) := by exact_mod_cast count
  have bound := integral.trans
    (cut.incidence.proposition129_cyclicComponentNumber_le_recollisionNumber wfCut.bondOrientation Finset.univ)
  exact bound.trans_eq (q1213_actual_layer_cut_recollision_eq data wf layer)

end Boltzmann.HardSphere

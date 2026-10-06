module

public import Boltzmann.Estimates.Prop1217OriginalLayerComponentGeometry
public import Boltzmann.Molecule.Cutting.Prop1215ActualFreeConvexForest
public import Boltzmann.Molecule.Cutting.Prop122Three

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents
open scoped BigOperators

/-- The rank term in the actual component Choice3 equation is charged
to its original physical-layer restricted component. -/
theorem q1217_original_component_native_rank_le
    (data : MoleculeData) (wf : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (component : data.incidence.BondComponent (data.layers.atomsAt layer)) :
    let A := data.incidence.componentOfClass (data.layers.atomsAt layer) component
    let F := generalCutOutputData data wf A true
    (F.incidence.bondCount : ℤ) - ((Finset.univ : Finset F.incidence.Atom).card : ℤ) + 1 ≤
      data.incidence.recollisionNumber wf.bondOrientation A := by
  intro A F
  obtain ⟨_nonempty, convex, _connected⟩ := q1217_original_layer_component_geometry data wf layer component
  let atoms := generalCutOutputAtomEquiv data wf A true
  let native := (generalCutOutputData_wellFormed data wf A true).linePathWellFormed.bondOrientation
  let region := Finset.univ.filter (fun a : F.incidence.Atom => (atoms a).val ∈ A)
  have whole : region = Finset.univ := by
    ext a
    simp only [region, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (of_decide_eq_true (atoms a).property)
  have count := q1215_actual_free_convex_region_bond_count_le data wf wf.bondOrientation A A convex
  change F.incidence.bondNumberWithin native region ≤ data.incidence.bondNumberWithin wf.bondOrientation A at count
  rw [whole, F.incidence.bondNumberWithin_univ] at count
  have atomCount : (Finset.univ : Finset F.incidence.Atom).card = A.card := by
    have card := Fintype.card_congr (q1215_actual_free_region_atom_equiv data wf A A (fun _ h => h))
    change Fintype.card {a : F.incidence.Atom // a ∈ region} = Fintype.card {a : data.incidence.Atom // a ∈ A} at card
    simpa only [Fintype.card_coe, whole] using card
  have components := data.incidence.proposition129_bondComponentNumber_componentOfClass
    (data.layers.atomsAt layer) component
  change data.incidence.bondComponentNumber A = 1 at components
  unfold recollisionNumber
  rw [atomCount, components]
  have integerCount : (F.incidence.bondCount : ℤ) ≤
      (data.incidence.bondNumberWithin wf.bondOrientation A : ℤ) := by exact_mod_cast count
  omega

/-- All selected original components are paid by the same physical
layer rho, through the exact original component decomposition. -/
theorem q1217_original_selected_component_rank_budget
    (data : MoleculeData) (wf : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (selected : Finset (data.incidence.BondComponent (data.layers.atomsAt layer))) :
    (∑ c ∈ selected, data.incidence.recollisionNumber wf.bondOrientation
      (data.incidence.componentOfClass (data.layers.atomsAt layer) c)) ≤
      data.incidence.recollisionNumber wf.bondOrientation (data.layers.atomsAt layer) := by
  rw [data.incidence.def128_recollisionNumber_eq_sum_components]
  exact Finset.sum_le_sum_of_subset_of_nonneg (by intro c _; simp only [Finset.mem_univ])
    (fun c _ _ => data.incidence.recollisionNumber_nonneg wf.bondOrientation _)

end Boltzmann.HardSphere

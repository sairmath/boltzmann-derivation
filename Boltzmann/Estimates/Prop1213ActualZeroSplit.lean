module

public import Boltzmann.Estimates.Prop1213ComponentAtomSelection
public import Boltzmann.Estimates.Prop1213ActualAscentInventory

/-!
# Split the actual zero thin fiber by literal crossing incidence

The rooted part supplies Clause Six directly with its original crossing
witness. The other part consists of whole zero-thin components and costs
at most the already counted zero-root defect. Neither part changes the
refinement, molecule, actual deletion trace, or particle-line identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

/-- Crossing incidence of a literal zero-thin atom component. -/
def q1213ZeroComponentRooted (data : MoleculeData) (R : data.layers.Refinement)
    (layer : AtomLayer data.layers.bounds)
    (component : data.incidence.BondComponent (R.atomsAtThin ⟨layer, 0⟩)) : Prop :=
  ∃ line : data.incidence.Line, data.layers.LineCrossesAt line layer ∧
    data.incidence.tr129ComponentMeetsLine (R.atomsAtThin ⟨layer, 0⟩) component line

noncomputable def q1213RootedZeroAtoms (data : MoleculeData) (R : data.layers.Refinement)
    (layer : AtomLayer data.layers.bounds) : Finset data.incidence.Atom :=
  q1213ComponentAtoms data.incidence (R.atomsAtThin ⟨layer, 0⟩) (q1213ZeroComponentRooted data R layer)

noncomputable def q1213UnrootedZeroAtoms (data : MoleculeData) (R : data.layers.Refinement)
    (layer : AtomLayer data.layers.bounds) : Finset data.incidence.Atom :=
  q1213ComponentAtoms data.incidence (R.atomsAtThin ⟨layer, 0⟩) (fun component =>
    ¬ q1213ZeroComponentRooted data R layer component)

theorem q1213_zero_atoms_split (data : MoleculeData) (R : data.layers.Refinement)
    (layer : AtomLayer data.layers.bounds) :
    q1213RootedZeroAtoms data R layer ∪ q1213UnrootedZeroAtoms data R layer = R.atomsAtThin ⟨layer, 0⟩ :=
  q1213_component_atoms_union_complement data.incidence _ _

theorem q1213_rooted_zero_atoms_subset (data : MoleculeData) (R : data.layers.Refinement)
    (layer : AtomLayer data.layers.bounds) :
    q1213RootedZeroAtoms data R layer ⊆ R.atomsAtThin ⟨layer, 0⟩ :=
  q1213_component_atoms_subset data.incidence _ _

theorem q1213_unrooted_zero_atoms_subset (data : MoleculeData) (R : data.layers.Refinement)
    (layer : AtomLayer data.layers.bounds) :
    q1213UnrootedZeroAtoms data R layer ⊆ R.atomsAtThin ⟨layer, 0⟩ :=
  q1213_component_atoms_subset data.incidence _ _

/-- The rooted part's actual components carry literal Clause Six witnesses. -/
theorem q1213_rooted_zero_clause_six (data : MoleculeData) (R : data.layers.Refinement)
    (layer : AtomLayer data.layers.bounds)
    (component : data.incidence.BondComponent (q1213RootedZeroAtoms data R layer)) :
    ∃ line ∈ data.layers.linesCrossingAt layer,
      data.incidence.LineIntersectsAtomSet
        (data.incidence.componentOfClass (q1213RootedZeroAtoms data R layer) component) line := by
  obtain ⟨line, crossing, meets⟩ := q1213_component_atoms_owner_property data.incidence
    (R.atomsAtThin ⟨layer, 0⟩) (q1213ZeroComponentRooted data R layer) component
  exact ⟨line, (data.layers.mem_linesCrossingAt layer line).mpr crossing,
    q1213_component_atoms_meetsLine data.incidence _ _ component line meets⟩

/-- The unrooted part uses exactly the previously budgeted zero-root
predicate; selecting its atoms cannot increase the component count. -/
theorem q1213_unrooted_zero_count_le (data : MoleculeData) (R : data.layers.Refinement)
    (layer : AtomLayer data.layers.bounds) :
    data.incidence.bondComponentNumber (q1213UnrootedZeroAtoms data R layer) ≤
      q1213ZeroRootDefect data R layer :=
  q1213_component_atoms_count_le data.incidence _ _

end Boltzmann.HardSphere

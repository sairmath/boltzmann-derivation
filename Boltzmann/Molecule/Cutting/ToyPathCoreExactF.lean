module

public import Boltzmann.Molecule.Cutting.ToyPathLayer
public import Boltzmann.Molecule.Cutting.ToyPathForest
public import Boltzmann.Molecule.Cutting.ToyPathExactF

/-!
# Exact single-layer F representatives on the original path

The actual path edge connectivity places every original particle line in
the sole complete component. Any nonempty supplied root-label subset of
the original positive rank labels therefore supplies actual root coverage.
The previously proved original bond forest gives the remaining exact
Definition-5.7 clauses, with the original total-line cap kept explicit.
Neither layer positivity nor that numerical cap is inferred from syntax.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathCore

open Boltzmann.HardSphere

noncomputable section

/-- Every literal particle line belongs to every complete component of the
path, because all original edges are joined by the proved atom path. -/
theorem reroot_component_of_line_eq (m k : ℕ) (R : Finset ℕ)
    (line : (raw m).Line)
    (component : Definition57ExactComponent (reroot m k R)) :
    definition57ExactComponentOfLine (reroot m k R) line = component := by
  unfold definition57ExactComponentOfLine RawIncidence.moleculeComponentOfLine
  refine Quotient.inductionOn component ?_
  intro edge
  exact Quotient.sound (edges_same_component m _ edge)

/-- A nonempty actual rank-label subset gives a root line in each original
edge-based complete component; the selected label is not a component count. -/
theorem reroot_components_contain_root (m k : ℕ) (R : Finset ℕ)
    (hR : R ⊆ Finset.Icc 1 (2 * m + 2)) (hne : R.Nonempty)
    (component : Definition57ExactComponent (reroot m k R)) :
    Definition57ExactComponentContainsRoot (reroot m k R) component := by
  obtain ⟨label, hlabel⟩ := hne
  have hrootLabel : label ∈
      (reroot m k R).labels.rootLabelSet (reroot m k R).data.layers := by
    rw [reroot_rootLabelSet m k R hR]
    exact hlabel
  obtain ⟨line, hroot, _⟩ :=
    ((reroot m k R).labels.mem_rootLabelSet _ label).mp hrootLabel
  exact ⟨line, hroot, reroot_component_of_line_eq m k R line component⟩

/-- The concrete path is an existing exact F representative at every
positive absolute layer and every nonempty original root-label subset,
provided its actual number of lines is within the same supplied Lambda. -/
theorem reroot_exactF (parameters : Definition57Parameters) (m k : ℕ)
    (hk : 1 ≤ k) (R : Finset ℕ)
    (hR : R ⊆ Finset.Icc 1 (2 * m + 2)) (hne : R.Nonempty)
    (hcap : 2 * m + 2 ≤ parameters.Lambda) :
    Definition57ExactIsFRepresentativeAtRoot parameters k R (reroot m k R) := by
  simpa only [reroot_rootLabelSet m k R hR] using
    toy_definition57_exactF_of_singleLayer_forest parameters (reroot m k R)
      hk (reroot_singleLayer m k R) (cmolecule m) (orientation m)
      (bond_forest m) (reroot_components_contain_root m k R hR hne) hcap (by omega)

end

end Boltzmann.Molecule.ToyPathCore

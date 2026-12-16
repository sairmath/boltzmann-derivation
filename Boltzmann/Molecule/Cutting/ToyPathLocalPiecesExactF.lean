module

public import Boltzmann.Molecule.Cutting.ToyPathLocalPieces
public import Boltzmann.Molecule.Cutting.ToyPathDisjointForest

/-!
# Exact F-membership of the native local path pieces

The original path bond forest is transported through the actual union edge
bijections. The added isolated collision and the two empty continuations
have no bonds. Every exact complete component has an original root witness,
transported through the native component equivalence.

The existing generic Definition-5.7 theorem then proves the literal
representative predicate. The same original total-line cap `2*m+4 <= Lambda`
is explicit; no union F-certificate or per-cluster numerical conclusion is
assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathLocal

open Boltzmann.HardSphere

noncomputable section

/-- The native union orientation on the actual lower raw incidence. -/
theorem lower_orientation (m k : ℕ) (R : Finset ℕ) :
    (lower m k R).data.incidence.BondOrientationWellFormed :=
  RawIncidence.disjointUnion_bondOrientationWellFormed _ _
    (ToyPathCore.orientation m) ToyPathIsolated.linePath.bondOrientation

/-- Orientation at the first, literal upper union. -/
theorem upperFirst_orientation (m k : ℕ) (R : Finset ℕ) :
    (upperFirst m k R).data.incidence.BondOrientationWellFormed :=
  RawIncidence.disjointUnion_bondOrientationWellFormed _ _ (ToyPathCore.orientation m)
    RawIncidence.emptyLineIncidence_linePathWellFormed.bondOrientation

/-- The upper orientation follows the same fixed two-step union order. -/
theorem upper_orientation (m k : ℕ) (R : Finset ℕ) :
    (upper m k R).data.incidence.BondOrientationWellFormed :=
  RawIncidence.disjointUnion_bondOrientationWellFormed _ _ (upperFirst_orientation m k R)
    RawIncidence.emptyLineIncidence_linePathWellFormed.bondOrientation

private theorem empty_no_bond (edge : RawIncidence.emptyLineIncidence.BondEdge) : False := by
  have h := edge.2
  rw [RawIncidence.emptyLineIncidence_edgeForm] at h
  contradiction

/-- Every lower bond is the image of one original core bond. -/
theorem lower_forest (m k : ℕ) (R : Finset ℕ) :
    ((lower m k R).data.incidence.inducedBondMultigraph (lower_orientation m k R)
      Finset.univ).IsForest :=
  RawIncidence.toy_disjointUnion_bond_forest_of_no_right_bonds _ _
    (ToyPathCore.orientation m) ToyPathIsolated.linePath.bondOrientation
    ToyPathIsolated.no_bond (ToyPathCore.bond_forest m)

/-- Appending the two actual empty lines creates no upper bond. -/
theorem upper_forest (m k : ℕ) (R : Finset ℕ) :
    ((upper m k R).data.incidence.inducedBondMultigraph (upper_orientation m k R)
      Finset.univ).IsForest :=
  RawIncidence.toy_disjointUnion_bond_forest_of_no_right_bonds _ _
    (upperFirst_orientation m k R)
    RawIncidence.emptyLineIncidence_linePathWellFormed.bondOrientation empty_no_bond
    (RawIncidence.toy_disjointUnion_bond_forest_of_no_right_bonds _ _
      (ToyPathCore.orientation m)
      RawIncidence.emptyLineIncidence_linePathWellFormed.bondOrientation
      empty_no_bond (ToyPathCore.bond_forest m))

/-- Each complete lower component contains a literal original root line. -/
theorem lower_components_contain_root (m k : ℕ) (R : Finset ℕ)
    (hR : R ⊆ Finset.Icc 1 (2 * m + 2)) (hne : R.Nonempty) :
    ∀ component : Definition57ExactComponent (lower m k R),
      Definition57ExactComponentContainsRoot (lower m k R) component :=
  toy_disjointUnion_exactComponentsContainRoots _ _ _ _
    (ToyPathCore.reroot_components_contain_root m k R hR hne)
    (ToyPathIsolated.singleLayer_component_contains_root k (2 * m + 2))

/-- The two atom-free upper components retain their actual root witnesses. -/
theorem upper_components_contain_root (m k : ℕ) (R : Finset ℕ)
    (hR : R ⊆ Finset.Icc 1 (2 * m + 2)) (hne : R.Nonempty) :
    ∀ component : Definition57ExactComponent (upper m k R),
      Definition57ExactComponentContainsRoot (upper m k R) component :=
  toy_disjointUnion_exactComponentsContainRoots _ _ _ _
    (toy_disjointUnion_exactComponentsContainRoots _ _ _ _
      (ToyPathCore.reroot_components_contain_root m k R hR hne)
      (equation588RootedEmptyLineMolecule_componentContainsRoot k (2 * m + 3)))
    (equation588RootedEmptyLineMolecule_componentContainsRoot k (2 * m + 4))

/-- The lower native local piece satisfies the original exact F predicate
under the displayed positive-layer and total-line cap conditions. -/
theorem lower_exactF (parameters : Definition57Parameters) (m k : ℕ)
    (hk : 1 ≤ k) (R : Finset ℕ)
    (hR : R ⊆ Finset.Icc 1 (2 * m + 2)) (hne : R.Nonempty)
    (hcap : 2 * m + 4 ≤ parameters.Lambda) :
    Definition57ExactIsFRepresentativeAtRoot parameters k
      (R ∪ {2 * m + 3, 2 * m + 4}) (lower m k R) := by
  have hF := toy_definition57_exactF_of_singleLayer_forest parameters (lower m k R)
    hk (lower_singleLayer m k R) (lower_C m k R) (lower_orientation m k R)
    (lower_forest m k R) (lower_components_contain_root m k R hR hne)
    (by rwa [(lower_counts m k R).2.2.2.1]) (by omega)
  rwa [lower_rootLabelSet m k R hR] at hF

/-- The upper native local piece satisfies the same original exact F
predicate; its empty lines are included in the same total-line cap. -/
theorem upper_exactF (parameters : Definition57Parameters) (m k : ℕ)
    (hk : 1 ≤ k) (R : Finset ℕ)
    (hR : R ⊆ Finset.Icc 1 (2 * m + 2)) (hne : R.Nonempty)
    (hcap : 2 * m + 4 ≤ parameters.Lambda) :
    Definition57ExactIsFRepresentativeAtRoot parameters k
      (R ∪ {2 * m + 3, 2 * m + 4}) (upper m k R) := by
  have hF := toy_definition57_exactF_of_singleLayer_forest parameters (upper m k R)
    hk (upper_singleLayer m k R) (upper_C m k R) (upper_orientation m k R)
    (upper_forest m k R) (upper_components_contain_root m k R hR hne)
    (by rwa [(upper_counts m k R).2.2.2.1]) (by omega)
  rwa [upper_rootLabelSet m k R hR] at hF

end

end Boltzmann.Molecule.ToyPathLocal

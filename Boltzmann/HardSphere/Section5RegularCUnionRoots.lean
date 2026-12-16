module

public import Boltzmann.HardSphere.Section5FullRegularRealization
public import Boltzmann.HardSphere.Definition514FiniteAssemblyStructuralClosure

/-!
# External-root coverage when adjoining arbitrary C-components

Every O atom remains in the retained summand. Exact endpoint ownership
therefore puts each O-component in a component with an original external
root. No creation image or trace is assumed for the retained input.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule Boltzmann.Combinatorics
noncomputable section

/-- Any C-molecule has an auxiliary forest: its literal O-edge carrier is empty. -/
theorem cMolecule_exactClusterGraphIsForest (M : LabeledMolecule) (onlyC : M.data.IsCMolecule) :
    Definition57ExactClusterGraphIsForest M := by
  let graph := M.data.incidence.deletedClusterGraph M.wellFormed.atomsHaveTwoBottomPorts
  have noO (atom : M.data.incidence.OAtom) : False := by
    have kind := atom.2
    rw [onlyC atom.1] at kind
    cases kind
  apply graph.isForest_of_accountingCertificate
  exact {
    edgeVertex := fun atom => False.elim (noO atom)
    componentRoot := Quotient.out
    edgeVertex_injective := fun atom => False.elim (noO atom)
    componentRoot_component := Quotient.out_eq
    edgeVertex_ne_componentRoot := fun atom => False.elim (noO atom) }

variable {s : ℕ} (left right : LabeledMolecule)
  (bounds : left.data.layers.bounds = right.data.layers.bounds)
  (disjoint : Disjoint left.labels.labelSet right.labels.labelSet)
local notation "Union" => LabeledMolecule.disjointUnion left right bounds disjoint
local notation "LeftComponents" => MoleculeData.disjointUnionDataLeftComponents left.data right.data bounds

/-- An actual left component keeps its original external-root witness line. -/
theorem disjointUnionLeft_has_externalLabel
    (leftRoots : ∀ component : Definition57ExactComponent left,
      ∃ line : left.data.incidence.Line,
        definition57ExactComponentOfLine left line = component ∧ left.labels line ∈ Finset.Icc 1 s)
    (component : Definition57ExactComponent Union) (member : component ∈ LeftComponents) :
    ∃ line : (Union).data.incidence.Line,
      definition57ExactComponentOfLine Union line = component ∧ (Union).labels line ∈ Finset.Icc 1 s := by
  obtain ⟨sourceComponent, componentEq⟩ := (RawIncidence.mem_disjointUnionLeftComponents_iff
    left.data.incidence right.data.incidence component).mp member
  obtain ⟨line, owner, label⟩ := leftRoots sourceComponent
  refine ⟨RawIncidence.inlLine left.data.incidence right.data.incidence line, ?_, ?_⟩
  · change (RawIncidence.disjointUnion left.data.incidence right.data.incidence).moleculeComponentOfLine
      (RawIncidence.disjointUnionLineEndWellFormed left.data.incidence right.data.incidence
        left.wellFormed.lineEndWellFormed right.wellFormed.lineEndWellFormed)
      (RawIncidence.inlLine left.data.incidence right.data.incidence line) = component
    rw [← RawIncidence.disjointUnionComponentEquiv_componentOfLine_inl
      left.data.incidence right.data.incidence left.wellFormed.lineEndWellFormed
      right.wellFormed.lineEndWellFormed line, RawIncidence.disjointUnionComponentEquiv_inl]
    change left.data.incidence.moleculeComponentOfLine left.wellFormed.lineEndWellFormed line = sourceComponent at owner
    rw [owner]
    exact componentEq.symm
  · rw [LabeledMolecule.disjointUnion_label_inl]
    exact label

/-- Every exact endpoint component of an O atom lies in the left summand
when the adjoined right molecule is C-only. -/
theorem disjointUnion_oComponent_in_left (rightC : right.data.IsCMolecule)
    (atom : (Union).data.incidence.OAtom) (cluster : Definition57ExactCluster Union)
    (endpoint : cluster ∈ (Union).data.incidence.deletedClusterEndpoints (Union).wellFormed.atomsHaveTwoBottomPorts atom) :
    definition57ExactComponentOfCluster Union cluster ∈ LeftComponents := by
  have inLeft : (Union).data.AtomInMoleculeComponents LeftComponents atom.1 := by
    refine (RawIncidence.disjointUnion_atom_cases left.data.incidence right.data.incidence
      (fun current => (RawIncidence.disjointUnion left.data.incidence right.data.incidence).atomKind current = .O →
        (Union).data.AtomInMoleculeComponents LeftComponents current) ?_ ?_ atom.1) atom.2
    · intro current _
      exact MoleculeData.atomInDisjointUnionLeftComponents_inl left.data right.data bounds
        left.wellFormed.atomsHaveTwoBottomPorts current
    · intro current kind
      rw [RawIncidence.disjointUnion_atomKind_inr, rightC current] at kind
      cases kind
  obtain ⟨lower, _upper, serial, owner⟩ := ((Union).data.incidence.mem_deletedClusterEndpoints_iff
    (Union).wellFormed.linePathWellFormed (Union).wellFormed.atomsHaveTwoBottomPorts atom cluster).mp endpoint
  rw [← owner]
  exact definition57Exact_edgeInComponents_of_atomIncident inLeft serial.1

/-- All O-components have an original external root after adjoining C-only components. -/
theorem disjointUnion_oComponentsContainExternalRoot
    (rightC : right.data.IsCMolecule)
    (leftRoots : ∀ component : Definition57ExactComponent left,
      ∃ line : left.data.incidence.Line,
        definition57ExactComponentOfLine left line = component ∧ left.labels line ∈ Finset.Icc 1 s) :
    Definition57OComponentsContainExternalRoot s Union := by
  intro atom cluster endpoint
  exact disjointUnionLeft_has_externalLabel left right bounds disjoint leftRoots _
    (disjointUnion_oComponent_in_left left right bounds disjoint rightC atom cluster endpoint)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological

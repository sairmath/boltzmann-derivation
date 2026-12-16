module

public import Boltzmann.Molecule.Section10.ExactStructuralConsequences
public import Boltzmann.Molecule.Section10.IntervalComponentUnions
public import Boltzmann.Molecule.Cutting.ToyLayerRoots

/-!
# Section 11 consumers of the Section 10 interval structure

Locked source: arXiv:2408.07818v3, Remark 10.5 and the component estimates
in Definition 11.23 and Proposition 11.24. These adapters apply the existing
Section 11 exceptional-component theorem to any union of whole components
of a layer interval. Both its root-coverage and same-line uniqueness inputs
are proved here from exact membership, rather than supplied as assumptions.
Regular and error classes are covered, including their top layers, since
only their common clause (1b) is used. No recollision cap is needed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- Each atom in a union of interval components reaches a root at its
closed upper boundary inside the same selected component union. -/
theorem section10_componentUnion_root_path
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (member : ExactIsFRepresentative parameters M ∨
      ExactIsFErrorRepresentative parameters M)
    {I : Set ℕ} (interval : I.OrdConnected)
    (upper : AtomLayer M.data.layers.bounds) (top : upper.1 ∈ I)
    (bounded : ∀ k ∈ I, k ≤ upper.1)
    (components : Finset (M.data.incidence.BondComponent
      (M.data.layers.section10IntervalAtoms I)))
    (atom : M.data.incidence.AtomIn (M.data.incidence.toySelectedComponentAtoms
      (M.data.layers.section10IntervalAtoms I) components)) :
    ∃ root ∈ M.data.layers.linesCrossingAt upper,
      ∃ other : M.data.incidence.AtomIn (M.data.incidence.toySelectedComponentAtoms
        (M.data.layers.section10IntervalAtoms I) components),
        M.data.incidence.AtomOnLine other.1 root ∧
          M.data.incidence.SameBondComponentWithin
            (M.data.incidence.toySelectedComponentAtoms
              (M.data.layers.section10IntervalAtoms I) components) atom other := by
  let A := M.data.layers.section10IntervalAtoms I
  let R := M.data.incidence.toySelectedComponentAtoms A components
  have sub : R ⊆ A := M.data.incidence.toySelectedComponentAtoms_subset A components
  have atomLayer : (M.data.layers.atomLayer atom.1).1 ∈ I :=
    (M.data.layers.mem_section10IntervalAtoms I atom.1).mp (sub atom.2)
  obtain ⟨root, hroot, other, onLine, connected⟩ := M.data.toy_interval_root_path
    M.wellFormed (section10_clauseB_of_exactF_or_error member) A
    (M.data.layers.section10IntervalAtoms_layer_convex interval)
    upper ⟨atom.1, sub atom.2⟩ (bounded _ atomLayer) (by
      intro layer lowerBound upperBound n hn
      apply (M.data.layers.mem_section10IntervalAtoms I n).mpr
      rw [(M.data.layers.mem_atomsAt layer n).mp hn]
      exact interval.out atomLayer top ⟨lowerBound, upperBound⟩)
  have otherMem : other.1 ∈ R := by
    apply (M.data.incidence.mem_toySelectedComponentAtoms A components other).mpr
    have same : M.data.incidence.atomBondComponent A ⟨atom.1, sub atom.2⟩ =
        M.data.incidence.atomBondComponent A other :=
      (M.data.incidence.bondComponentMk_eq_iff A _ _).mpr connected
    rw [← same]
    exact (M.data.incidence.mem_toySelectedComponentAtoms A components
      ⟨atom.1, sub atom.2⟩).mp atom.2
  refine ⟨root, hroot, ⟨other.1, otherMem⟩, onLine, ?_⟩
  exact M.data.incidence.toy_sameBondComponent_restrict_closed
    (fun _ hn _ hm hnm => M.data.incidence.toySelectedComponentAtoms_closed
      A components hn hm hnm) connected atom.2 otherMem

/-- The actual multigraph components of the selected union meet upper
roots. Every component is represented by its original atom and bond path. -/
theorem section10_componentUnion_component_root
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (member : ExactIsFRepresentative parameters M ∨
      ExactIsFErrorRepresentative parameters M)
    {I : Set ℕ} (interval : I.OrdConnected)
    (upper : AtomLayer M.data.layers.bounds) (top : upper.1 ∈ I)
    (bounded : ∀ k ∈ I, k ≤ upper.1)
    (components : Finset (M.data.incidence.BondComponent
      (M.data.layers.section10IntervalAtoms I)))
    (component : (M.data.incidence.inducedBondMultigraph M.wellFormed.bondOrientation
      (M.data.incidence.toySelectedComponentAtoms
        (M.data.layers.section10IntervalAtoms I) components)).Component) :
    ∃ root ∈ M.data.layers.linesCrossingAt upper,
      M.data.layers.LineMeetsToyComponent M.wellFormed.bondOrientation
        (M.data.incidence.toySelectedComponentAtoms
          (M.data.layers.section10IntervalAtoms I) components) component root := by
  let graph := M.data.incidence.inducedBondMultigraph M.wellFormed.bondOrientation
    (M.data.incidence.toySelectedComponentAtoms
      (M.data.layers.section10IntervalAtoms I) components)
  let atom := graph.componentRepresentative component
  obtain ⟨root, hroot, other, onLine, connected⟩ :=
    section10_componentUnion_root_path member interval upper top bounded components atom
  refine ⟨root, hroot, other, ?_, onLine⟩
  have same := (graph.componentOf_eq_iff atom other).mpr
    ((M.data.incidence.inducedBondMultigraph_sameComponent_iff
      M.wellFormed.bondOrientation _ atom other).mpr connected)
  exact same.symm.trans (Quotient.out_eq component)

/-- The existing Section 11 exceptional-component bound, with both
structural premises discharged for unions of interval components. -/
theorem section11_componentUnion_exceptional_card_le_connectedCrossings
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (member : ExactIsFRepresentative parameters M ∨
      ExactIsFErrorRepresentative parameters M)
    {I : Set ℕ} (interval : I.OrdConnected)
    (upper : AtomLayer M.data.layers.bounds) (top : upper.1 ∈ I)
    (bounded : ∀ k ∈ I, k ≤ upper.1)
    (components : Finset (M.data.incidence.BondComponent
      (M.data.layers.section10IntervalAtoms I))) :
    (M.data.layers.toyExceptionalComponents M.wellFormed.bondOrientation
      (M.data.incidence.toySelectedComponentAtoms
        (M.data.layers.section10IntervalAtoms I) components)
      (M.data.layers.linesCrossingAt upper)).card ≤
    (M.data.layers.toyConnectedCrossings M.wellFormed.bondOrientation
      (M.data.incidence.toySelectedComponentAtoms
        (M.data.layers.section10IntervalAtoms I) components)
      (M.data.layers.linesCrossingAt upper)).card := by
  apply M.data.layers.toyExceptionalComponents_card_le_connectedCrossings
  · intro component _
    exact section10_componentUnion_component_root member interval upper top bounded
      components component
  · intro line _ first second hfirst hsecond
    exact M.data.layers.section10IntervalComponentUnion_multigraph_component_unique
      M.wellFormed.layerWellFormed M.wellFormed.linePathWellFormed
      M.wellFormed.bondOrientation interval components line first second hfirst hsecond

end
end Boltzmann.Molecule.MoleculeData

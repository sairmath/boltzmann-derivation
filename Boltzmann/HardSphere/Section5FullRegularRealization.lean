module

public import Boltzmann.HardSphere.Section5RegularTraceSelection

/-!
# Realize full regular forest targets by the original selected construction

The target's own static clauses produce a bounded physical base, its actual
Penrose selection forest, and a genuine original creation trace. Isolated
rootless C-components are allowed. All hypotheses concern the given target.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule
noncomputable section

/-- The O-component root condition preserves every original physical label. -/
theorem oComponentsContainExternalRoot_physical
    {source target : LabeledMolecule} (iso : PhysicalLabeledMoleculeIso source target)
    (s : ℕ) (rooted : Definition57OComponentsContainExternalRoot s source) :
    Definition57OComponentsContainExternalRoot s target := by
  intro targetAtom targetCluster endpoint
  obtain ⟨atom, rfl⟩ := iso.dataIso.incidenceIso.oAtomEquiv.surjective targetAtom
  rw [iso.dataIso.incidenceIso.deletedClusterEndpoints_map source.wellFormed.linePathWellFormed
    source.wellFormed.atomsHaveTwoBottomPorts] at endpoint
  obtain ⟨cluster, member, rfl⟩ := Sym2.mem_map.mp endpoint
  obtain ⟨line, owner, label⟩ := rooted atom cluster member
  refine ⟨iso.dataIso.incidenceIso.lineEquiv line, ?_, ?_⟩
  · change definition57ExactComponentOfLine target (iso.dataIso.incidenceIso.lineEquiv line) =
      definition57ExactComponentOfCluster target (iso.exactClusterEquiv cluster)
    rw [← iso.exactComponentEquiv_componentOfLine, iso.exactComponentOfCluster_map, owner]
  · rw [iso.label_map]
    exact label

/-- Every regular retained molecule satisfies the required O-component root condition. -/
theorem oComponentsContainExternalRoot_of_regular
    {ell s : ℕ} {parameters : Definition57Parameters} {M : LabeledMolecule}
    (regular : Definition57ExactIsFRepresentative parameters ell s M) :
    Definition57OComponentsContainExternalRoot s M := by
  rcases regular.1 with ⟨_, _, roots, contains, _, _⟩
  intro _atom cluster _endpoint
  obtain ⟨line, root, owner⟩ := contains (definition57ExactComponentOfCluster M cluster)
  refine ⟨line, owner, ?_⟩
  rw [← roots]
  exact (M.labels.mem_rootLabelSet M.data.layers _).mpr ⟨line, root, rfl⟩

namespace Section5ActualAE.Topological

/-- The original selected construction realizes every full regular forest
target whose O components have external roots. The selection certificate
and its strict regular capacity are both proved from the input molecule. -/
theorem exists_fullRegular_selected_trace
    {N ell s : ℕ} {parameters : Definition57Parameters} (s_le_N : s ≤ N)
    (M : Definition57OneLayerMolecule ell)
    (full : M.molecule.data.IsFull)
    (noLinks : M.molecule.data.incidence.linkCount = 0)
    (labelsFull : M.molecule.labels.labelSet = Finset.Icc 1 N)
    (forest : Definition57ExactClusterGraphIsForest M.molecule)
    (bounds : Definition57ExactEveryClusterWithinBounds parameters M.molecule)
    (rooted : Definition57OComponentsContainExternalRoot s M.molecule)
    (small : ∀ component, definition57ExactComponentClusterNumber M.molecule component < parameters.Lambda) :
    ∃ (base : Definition510Equation525PhysicalBase N ell parameters)
      (target : LabeledMolecule)
      (_iso : PhysicalLabeledMoleculeIso M.molecule target)
      (F : Definition510SelectionForest (definition510Equation525PhysicalUnderlyingBase base) s_le_N parameters.Lambda)
      (schedule : Definition510OverlapSchedule (definition510Equation525PhysicalUnderlyingBase base) F.1),
      Nonempty (Definition510CreationTrace (definition510Equation525PhysicalUnderlyingBase base) F.1 schedule target) ∧
      (definition510RootedTruncatedPenroseData (definition510Equation525PhysicalUnderlyingBase base) s_le_N
        ).AllRootComponentsSmall parameters.Lambda F.1 := by
  obtain ⟨base, target, iso, G, schedule, ⟨trace⟩⟩ :=
    exists_fullForest_source_trace M full noLinks labelsFull forest bounds
  have targetForest := iso.exactClusterGraphIsForest_iff.mpr forest
  have targetRooted := oComponentsContainExternalRoot_physical iso s rooted
  have targetSmall := (iso.allExactComponentClusterNumber_lt_iff parameters.Lambda).mpr small
  have fixed := trace.selection_eq_of_regular_target s_le_N parameters.Lambda
    targetForest targetRooted targetSmall
  let F : Definition510SelectionForest (definition510Equation525PhysicalUnderlyingBase base) s_le_N parameters.Lambda :=
    ⟨G, Finset.mem_image.mpr ⟨G, Finset.mem_powerset.mpr (Finset.subset_univ G), fixed⟩⟩
  exact ⟨base, target, iso, F, schedule, ⟨trace⟩,
    trace.allRootComponentsSmall_of_target s_le_N parameters.Lambda targetSmall⟩

end Section5ActualAE.Topological
end
end Boltzmann.HardSphere

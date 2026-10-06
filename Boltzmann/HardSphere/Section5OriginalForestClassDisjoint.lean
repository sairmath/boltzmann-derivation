module

public import Boltzmann.HardSphere.Section5OriginalForestClassWeight

/-!
# No duplicate original forest in a physical created class

The proved all-O reconstruction recovers the base and selected forest.
On one literal base, physical labels fix lines and path positions fix edges.
Consequently two forest masks cannot count the same created class.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
noncomputable section

private theorem physicalSelfIso_edge_fixed (M : LabeledMolecule)
    (iso : PhysicalLabeledMoleculeIso M M) (edge : M.data.incidence.Edge) :
    iso.dataIso.incidenceIso.edgeEquiv edge = edge := by
  have lineFixed (line : M.data.incidence.Line) :
      iso.dataIso.incidenceIso.lineEquiv line = line :=
    M.labels.injective (iso.label_map line)
  exact M.wellFormed.linePathWellFormed.edgePosition_injective_of_same_line
    ((iso.dataIso.incidenceIso.lineOfEdge_map edge).trans (lineFixed _))
    (iso.dataIso.incidenceIso.edgePosition_map M.wellFormed.linePathWellFormed
      M.wellFormed.linePathWellFormed edge)

/-- The existing created class determines the literal selected forest
when its original physical base is fixed. No schedule multiplicity remains. -/
theorem originalForestCreatedClassHasTrace_forest_unique
    {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    (base : Definition510Equation525PhysicalBase N ell parameters)
    {first second : Definition510SelectionForest (definition510Equation525PhysicalUnderlyingBase base)
      s_le_N parameters.Lambda}
    {cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N}
    (firstTrace : originalForestCreatedClassHasTrace base first cls)
    (secondTrace : originalForestCreatedClassHasTrace base second cls) : first = second := by
  obtain ⟨firstTarget, firstClass⟩ := firstTrace
  obtain ⟨secondTarget, secondClass⟩ := secondTrace
  have targetIso : Nonempty (PhysicalLabeledMoleculeIso firstTarget.1 secondTarget.1) :=
    Quotient.exact (firstClass.trans secondClass.symm)
  obtain ⟨baseIso, compatible⟩ :=
    definition510Equation525PhysicalExtensionalReconstructionCriterion_proved
      ⟨base, first, firstTarget⟩ ⟨base, second, secondTarget⟩ targetIso
  have overlapFixed (overlap : Definition510PossibleOverlap
      (definition510Equation525PhysicalUnderlyingBase base)) :
      definition510PossibleOverlapEquivOfPhysicalBaseIso baseIso overlap = overlap := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (physicalSelfIso_edge_fixed _ baseIso overlap.firstEdge)
      (physicalSelfIso_edge_fixed _ baseIso overlap.secondEdge)
  apply Subtype.ext
  change Finset.map (definition510PossibleOverlapEquivOfPhysicalBaseIso baseIso).toEmbedding
    first.1 = second.1 at compatible
  have mapped : Finset.map (definition510PossibleOverlapEquivOfPhysicalBaseIso baseIso).toEmbedding
      first.1 = first.1 := by
    ext overlap
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, overlapFixed, exists_eq_right]
  exact mapped.symm.trans compatible

end
end Boltzmann.HardSphere.Section5ActualAE.Topological

module

public import Boltzmann.HardSphere.Section5ActualAETopologicalCaps
public import Boltzmann.HardSphere.Section5PhysicalCreatedCarrierConstruction
public import Boltzmann.Molecule.ODeletionGlobalConfluence
public import Boltzmann.Molecule.CompleteComponentLineGraphCarriers
public import Boltzmann.Molecule.ComponentRecollisionLineGraphRank

/-!
# Original component caps of a physically created source's C target

A physical creation trace starts from the original bounded C base.
The proved all-O normal-form isomorphism identifies any genuine terminal
C target with that base. The caps therefore hold for the canonical target
before any trajectories or support are chosen. Original particle counts,
parallel collision edges and integer recollision ranks are retained.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule Boltzmann.Combinatorics
noncomputable section

private theorem mem_lineEndpoints_iff {data : MoleculeData}
    (wf : data.WellFormed) (atom : data.incidence.Atom) (line : data.incidence.Line) :
    line ∈ data.incidence.lineEndpoints wf.atomsHaveTwoBottomPorts atom ↔
      data.incidence.AtomOnLine atom line := by
  rw [← data.incidence.mem_linesAtAtom atom line,
    data.incidence.linesAtAtom_eq_bottomLinesAtAtom wf.linePathWellFormed
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts atom,
    data.incidence.bottomLinesAtAtom_eq_pair wf.atomsHaveTwoBottomPorts atom,
    Finset.mem_insert, Finset.mem_singleton]
  exact Sym2.mem_iff

/-- The existing full incidence isomorphism also identifies the actual line collision multigraphs. -/
def lineGraphIso {source target : MoleculeData}
    (sourceWF : source.WellFormed) (targetWF : target.WellFormed)
    (iso : MoleculeDataIso source target) :
    FiniteUndirectedMultigraphIso
      (source.incidence.lineCollisionGraph sourceWF.atomsHaveTwoBottomPorts)
      (target.incidence.lineCollisionGraph targetWF.atomsHaveTwoBottomPorts) where
  vertexEquiv := iso.incidenceIso.lineEquiv
  edgeEquiv := iso.incidenceIso.atomEquiv
  endpoints_map := by
    intro atom
    apply Sym2.ext
    intro line
    obtain ⟨original, rfl⟩ := iso.incidenceIso.lineEquiv.surjective line
    change _ ∈ target.incidence.lineEndpoints targetWF.atomsHaveTwoBottomPorts _ ↔ _
    rw [mem_lineEndpoints_iff targetWF, iso.incidenceIso.atomOnLine_iff, Sym2.mem_map]
    simp only [iso.incidenceIso.lineEquiv.injective.eq_iff, exists_eq_right]
    exact (mem_lineEndpoints_iff sourceWF atom original).symm

private theorem caps_of_componentBounds {data : MoleculeData}
    (wf : data.WellFormed) {Lambda Gamma : ℕ}
    (bounds : ∀ component : data.incidence.MoleculeComponent,
      data.incidence.moleculeComponentParticleLineNumber wf.lineEndWellFormed component ≤ Lambda ∧
      data.incidence.moleculeComponentRecollisionNumber wf.bondOrientation component ≤ (Gamma : ℤ)) :
    (data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts).Section4ComponentCaps Lambda Gamma := by
  intro line
  let component := data.incidence.moleculeComponentOfLine wf.lineEndWellFormed line
  obtain ⟨size, rank⟩ := bounds component
  have owner := (data.incidence.componentOf_eq_lineCollisionComponent_iff wf.linePathWellFormed
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts component line).mpr rfl
  rw [wf.moleculeComponentParticleLineNumber_eq_lineGraphComponentVertex_card, ← owner] at size
  rw [wf.moleculeComponentRecollisionNumber_componentOfLine_eq_lineGraphRank] at rank
  exact ⟨size, rank⟩

/-- Every genuine all-O C target of the SAME physical created representative
has the original Lambda particle and Gamma recollision caps. They come from
its actual bounded creation base and proved terminal molecule isomorphism. -/
theorem physicalCreated_deleted_componentCaps
    {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    (target : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N)
    (deleted : AllODeletedCMolecule target.1.data) :
    (deleted.target.incidence.lineCollisionGraph deleted.wellFormed.atomsHaveTwoBottomPorts).Section4ComponentCaps parameters.Lambda parameters.Gamma := by
  obtain ⟨base, forest, schedule, ⟨trace⟩⟩ := target.2
  let comparison := Classical.choice (allODeletionIsoNormalFormCriterion_proved
    (MoleculeDataIso.refl target.1.data) deleted.deletion trace.allODeletion)
  let graph := lineGraphIso deleted.wellFormed
    (definition510Equation525PhysicalUnderlyingBase base).1.wellFormed comparison.targetIso
  have caps := caps_of_componentBounds
    (definition510Equation525PhysicalUnderlyingBase base).1.wellFormed base.allComponentsBounded
  intro line
  have bound := caps (graph.vertexEquiv line)
  have size := Fintype.card_congr
    (graph.componentSubgraphVertexEquiv
      ((deleted.target.incidence.lineCollisionGraph deleted.wellFormed.atomsHaveTwoBottomPorts).componentOf line))
  have rank := graph.componentSubgraph_circuitRank_eq
    ((deleted.target.incidence.lineCollisionGraph deleted.wellFormed.atomsHaveTwoBottomPorts).componentOf line)
  rw [graph.componentEquiv_componentOf] at size rank
  exact ⟨size ▸ bound.1, rank ▸ bound.2⟩
end
end Boltzmann.HardSphere.Section5ActualAE.Topological

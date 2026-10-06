module

public import Boltzmann.Estimates.Prop1217ActualDeletedLineExceptions
public import Boltzmann.Molecule.ComponentRestrictionLineGraph
public import Boltzmann.Combinatorics.FiniteMultigraphIso

/-!
# Actual O-prefixes are literal edge deletions on the line-collision graph

The line/collision graph has particle lines as vertices and actual atoms
as edge identities. Certified O surgery preserves every line, including
empty ones, and removes its actual atom edge. Use the SAME retained-atom
embedding to identify a target region with the original region minus the
actual deleted atoms, preserving unordered endpoints exactly. This graph
model retains the real serial splicing through atom-line incidence; it is
not the old induced bond graph with an O vertex merely erased.

This supplies the carrier transport for the actual Proposition 12.9(8)
argument. No single-line exception count or cycle alternative is assumed
or concluded here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Combinatorics

/-- The SAME trace maps both unordered line endpoints of every retained
atom, without choosing new line or collision identities. -/
theorem q129_actual_prefix_line_endpoints {source target : MoleculeData}
    (trace : ODeletionPrefix source target) (atom : target.incidence.Atom) :
    target.incidence.lineEndpoints trace.target_wellFormed.atomsHaveTwoBottomPorts atom =
      Sym2.map trace.lineEquiv
        (source.incidence.lineEndpoints trace.source_wellFormed.atomsHaveTwoBottomPorts
          (trace.retainedAtomEmbedding atom)) := by
  apply Sym2.ext
  intro line
  rw [target.incidence.mem_lineEndpoints_iff_atomOnLine trace.target_wellFormed.linePathWellFormed
    trace.target_wellFormed.atomsHaveTwoTopPorts trace.target_wellFormed.atomsHaveTwoBottomPorts]
  constructor
  · intro onLine
    refine Sym2.mem_map.mpr ⟨trace.lineEquiv.symm line, ?_, trace.lineEquiv.apply_symm_apply line⟩
    apply (source.incidence.mem_lineEndpoints_iff_atomOnLine trace.source_wellFormed.linePathWellFormed
      trace.source_wellFormed.atomsHaveTwoTopPorts trace.source_wellFormed.atomsHaveTwoBottomPorts _ _).mpr
    apply (trace.atomOnLine_retainedAtomEmbedding_iff atom (trace.lineEquiv.symm line)).mp
    simpa only [Equiv.apply_symm_apply] using onLine
  · rintro member
    obtain ⟨original, incident, same⟩ := Sym2.mem_map.mp member
    have onOriginal := (source.incidence.mem_lineEndpoints_iff_atomOnLine
      trace.source_wellFormed.linePathWellFormed trace.source_wellFormed.atomsHaveTwoTopPorts
      trace.source_wellFormed.atomsHaveTwoBottomPorts _ _).mp incident
    exact same ▸ (trace.atomOnLine_retainedAtomEmbedding_iff atom original).mpr onOriginal

private noncomputable def retained_region_equiv {source target : MoleculeData}
    (trace : ODeletionPrefix source target) (A : Finset source.incidence.Atom) :
    {atom // atom ∈ Finset.univ.filter (fun atom : target.incidence.Atom => trace.retainedAtomEmbedding atom ∈ A)} ≃
      {atom // atom ∈ A \ q1217ActualPrefixDeletedAtoms trace} := by
  let read := fun atom : {atom // atom ∈ Finset.univ.filter
      (fun atom : target.incidence.Atom => trace.retainedAtomEmbedding atom ∈ A)} =>
    (⟨trace.retainedAtomEmbedding atom.val, Finset.mem_sdiff.mpr
      ⟨(Finset.mem_filter.mp atom.property).2, fun missing =>
        (Finset.mem_sdiff.mp missing).2 (Finset.mem_map.mpr ⟨atom.val, Finset.mem_univ _, rfl⟩)⟩⟩ :
      {atom // atom ∈ A \ q1217ActualPrefixDeletedAtoms trace})
  apply Equiv.ofBijective read
  constructor
  · intro first second same
    apply Subtype.ext
    exact trace.retainedAtomEmbedding.injective (congrArg Subtype.val same)
  · intro original
    have retained : original.val ∈ Finset.univ.map trace.retainedAtomEmbedding := by
      by_contra missing
      exact (Finset.mem_sdiff.mp original.property).2
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, missing⟩)
    obtain ⟨atom, _, same⟩ := Finset.mem_map.mp retained
    refine ⟨⟨atom, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, ?_⟩
    · exact same.symm ▸ (Finset.mem_sdiff.mp original.property).1
    · exact Subtype.ext same

/-- A carrier-exact graph isomorphism from the actual target region to
the original collision graph with precisely its deleted atom edges removed.
Every original particle-line vertex, including empty lines, is retained. -/
noncomputable def q129ActualPrefixLineGraphIso {source target : MoleculeData}
    (trace : ODeletionPrefix source target) (A : Finset source.incidence.Atom) :
    FiniteUndirectedMultigraphIso
      ((target.incidence.lineCollisionGraph trace.target_wellFormed.atomsHaveTwoBottomPorts).edgeSubgraph
        (Finset.univ.filter fun atom => trace.retainedAtomEmbedding atom ∈ A))
      ((source.incidence.lineCollisionGraph trace.source_wellFormed.atomsHaveTwoBottomPorts).edgeSubgraph
        (A \ q1217ActualPrefixDeletedAtoms trace)) where
  vertexEquiv := trace.lineEquiv.symm
  edgeEquiv := retained_region_equiv trace A
  endpoints_map := by
    intro atom
    change source.incidence.lineEndpoints trace.source_wellFormed.atomsHaveTwoBottomPorts
      (trace.retainedAtomEmbedding atom.val) =
        Sym2.map trace.lineEquiv.symm
          (target.incidence.lineEndpoints trace.target_wellFormed.atomsHaveTwoBottomPorts atom.val)
    have mapped := congrArg (Sym2.map trace.lineEquiv.symm) (q129_actual_prefix_line_endpoints trace atom.val)
    simpa [Sym2.map_map] using mapped.symm

/-- Actual target connectivity is exactly edge-deleted original collision
connectivity on the SAME line map and retained region. -/
theorem q129_actual_prefix_line_graph_connected {source target : MoleculeData}
    (trace : ODeletionPrefix source target) (A : Finset source.incidence.Atom)
    (first second : source.incidence.Line) :
    ((target.incidence.lineCollisionGraph trace.target_wellFormed.atomsHaveTwoBottomPorts).edgeSubgraph
      (Finset.univ.filter fun atom => trace.retainedAtomEmbedding atom ∈ A)).SameComponent
      (trace.lineEquiv first) (trace.lineEquiv second) ↔
    ((source.incidence.lineCollisionGraph trace.source_wellFormed.atomsHaveTwoBottomPorts).edgeSubgraph
      (A \ q1217ActualPrefixDeletedAtoms trace)).SameComponent first second := by
  have same := (q129ActualPrefixLineGraphIso trace A).sameComponent_iff
    (trace.lineEquiv first) (trace.lineEquiv second)
  simpa only [q129ActualPrefixLineGraphIso, Equiv.symm_apply_apply] using same.symm

end Boltzmann.HardSphere

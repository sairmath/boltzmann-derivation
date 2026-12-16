module

public import Boltzmann.Molecule.Definition73AssembledStrictCollisionOccurrences
public import Boltzmann.HardSphere.StrictHistoryCollisionEventGraph

/-!
# The literal original C-atom graph of a strict assembled history

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 3.15--3.17,
including Footnote 6, Definition 7.3 and Remark 7.4(1), printed pages
27--30 and 64--67. The finite multigraph below keeps every physical
particle as a vertex, including every isolated line. Its edges are the
original C-atoms with literal real times in `[0,query)`; endpoints are
the same normalized bottom-owner particle pair.

The actual strict collision-occurrence carrier is made finite by the
already proved event-to-original-atom equivalence. The graph isomorphism
uses that SAME equivalence on edges and the identity on physical vertices.
Its endpoint equation follows from the intrinsic actual-event pair reader,
not from cardinalities, a selected event enumeration, or an alignment
premise. Parallel events retain their distinct original identities.

Negative event times are excluded rather than clamped, zero-time events
are retained at positive query, and query-time events are excluded. All
original particles remain even when the strict edge carrier is empty.
Both atom kinds remain in the geometric state; only C-atoms are edges.
No prescribed certificate, governing-oracle compatibility, terminal
collision exclusion, closed/strict graph identification, measurable
selection, or source-gate conclusion is assumed or asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Boltzmann.HardSphere Boltzmann.Combinatorics
open scoped NNReal

noncomputable section

attribute [local instance] Fintype.ofFinite

variable {M : RawIncidence}

/-- A physical multigraph with original strict-past C-atom edge identities
and ALL original normalized physical particle vertices. -/
def definition73StrictCollisionAtomPhysicalGraph
    (labels : NormalizedLineLabeling M)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (times : Definition73RealAtomTimes M) (query : ℝ≥0) :
    FiniteUndirectedMultigraph (Fin M.lineCount)
      {atom : M.CollisionAtom // 0 ≤ times atom.1 ∧ times atom.1 < (query : ℝ)} where
  endpoints atom := Sym2.mk
    (labels (M.lineOfEdge (M.portEdge (presentations atom.1.1).bottomFirst)))
    (labels (M.lineOfEdge (M.portEdge (presentations atom.1.1).bottomSecond)))

/-- The graph reads each original edge's actual normalized bottom owners. -/
theorem definition73StrictCollisionAtomPhysicalGraph_endpoints
    (labels : NormalizedLineLabeling M)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (times : Definition73RealAtomTimes M) (query : ℝ≥0)
    (atom : {atom : M.CollisionAtom // 0 ≤ times atom.1 ∧ times atom.1 < (query : ℝ)}) :
    (definition73StrictCollisionAtomPhysicalGraph labels presentations times query).endpoints atom =
      Sym2.mk
        (labels (M.lineOfEdge (M.portEdge (presentations atom.1.1).bottomFirst)))
        (labels (M.lineOfEdge (M.portEdge (presentations atom.1.1).bottomSecond))) := rfl

namespace LinePathWellFormed

variable {d : ℕ}
variable (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
variable (presentations : M.Definition73AtomBranchPresentationFamily)
variable {epsilon : ℝ} (hepsilon : 0 < epsilon)
variable (state : Definition73AllEdgeRealAssociatedVariables d M)
variable (hregular : ∀ atom,
  state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
variable (horder : ∀ parent child, M.Parent parent child → state.2 child < state.2 parent)
variable (hinjective : Function.Injective state.2) (query : ℝ≥0)

/-- Finiteness of the ACTUAL strict occurrence carrier is transported from
the literal finite original C-atom subtype through the proved equivalence. -/
@[reducible] def definition73AssembledStrictCollisionOccurrenceFintype :
    Fintype {event : CollisionOccurrenceOn epsilon
      (hpath.definition73AssembledTrajectory labels state.1 state.2) query //
        event.time < query} :=
  Fintype.ofEquiv
    {atom : M.CollisionAtom // 0 ≤ state.2 atom.1 ∧ state.2 atom.1 < (query : ℝ)}
    (hpath.definition73AssembledStrictCollisionOccurrenceEquiv labels presentations
      hepsilon state hregular horder hinjective query).symm

/-- The actual strict physical event graph is isomorphic to the original
filtered C-atom graph, fixing every particle and retaining literal events. -/
def definition73AssembledStrictCollisionEventGraphIso :
    @FiniteUndirectedMultigraphIso
      (Fin M.lineCount)
      {event : CollisionOccurrenceOn epsilon
        (hpath.definition73AssembledTrajectory labels state.1 state.2) query //
          event.time < query}
      (Fin M.lineCount)
      {atom : M.CollisionAtom // 0 ≤ state.2 atom.1 ∧ state.2 atom.1 < (query : ℝ)}
      (inferInstance)
      (hpath.definition73AssembledStrictCollisionOccurrenceFintype labels presentations
        hepsilon state hregular horder hinjective query)
      (inferInstance) (inferInstance)
      (@strictCollisionEventGraph d M.lineCount epsilon
        (hpath.definition73AssembledTrajectory labels state.1 state.2) query
        (hpath.definition73AssembledStrictCollisionOccurrenceFintype labels presentations
          hepsilon state hregular horder hinjective query))
      (definition73StrictCollisionAtomPhysicalGraph labels presentations state.2 query) := by
  letI := hpath.definition73AssembledStrictCollisionOccurrenceFintype labels presentations
    hepsilon state hregular horder hinjective query
  refine {
    vertexEquiv := Equiv.refl (Fin M.lineCount)
    edgeEquiv := hpath.definition73AssembledStrictCollisionOccurrenceEquiv labels presentations
      hepsilon state hregular horder hinjective query
    endpoints_map := ?_ }
  intro event
  have pairEq := hpath.definition73AssembledStrictCollisionOccurrenceEquiv_particlePair
    labels presentations hepsilon state hregular horder hinjective query event
  exact pairEq.symm.trans (congrFun Sym2.map_id event.1.particlePair).symm

/-- Every original physical vertex is fixed, including isolated particles. -/
theorem definition73AssembledStrictCollisionEventGraphIso_vertexEquiv :
    letI := hpath.definition73AssembledStrictCollisionOccurrenceFintype labels presentations
      hepsilon state hregular horder hinjective query
    (hpath.definition73AssembledStrictCollisionEventGraphIso labels presentations
      hepsilon state hregular horder hinjective query).vertexEquiv =
        Equiv.refl (Fin M.lineCount) := rfl

/-- The edge map is exactly the actual time-preserving C-atom equivalence. -/
theorem definition73AssembledStrictCollisionEventGraphIso_edgeEquiv :
    letI := hpath.definition73AssembledStrictCollisionOccurrenceFintype labels presentations
      hepsilon state hregular horder hinjective query
    (hpath.definition73AssembledStrictCollisionEventGraphIso labels presentations
      hepsilon state hregular horder hinjective query).edgeEquiv =
        hpath.definition73AssembledStrictCollisionOccurrenceEquiv labels presentations
          hepsilon state hregular horder hinjective query := rfl

/-- The graph edge map reads the SAME original real event time. -/
theorem definition73AssembledStrictCollisionEventGraphIso_edge_time
    (event : {event : CollisionOccurrenceOn epsilon
      (hpath.definition73AssembledTrajectory labels state.1 state.2) query //
        event.time < query}) :
    letI := hpath.definition73AssembledStrictCollisionOccurrenceFintype labels presentations
      hepsilon state hregular horder hinjective query
    state.2 ((hpath.definition73AssembledStrictCollisionEventGraphIso labels presentations
      hepsilon state hregular horder hinjective query).edgeEquiv event).1.1 =
        (event.1.time : ℝ) := by
  exact hpath.definition73AssembledStrictCollisionOccurrenceEquiv_time
    labels presentations hepsilon state hregular horder hinjective query event

/-- Intrinsic physical event endpoints agree with those of its original
C-atom edge, without supplying a particle-pair alignment. -/
theorem definition73AssembledStrictCollisionEventGraphIso_edge_particlePair
    (event : {event : CollisionOccurrenceOn epsilon
      (hpath.definition73AssembledTrajectory labels state.1 state.2) query //
        event.time < query}) :
    letI := hpath.definition73AssembledStrictCollisionOccurrenceFintype labels presentations
      hepsilon state hregular horder hinjective query
    event.1.particlePair =
      (definition73StrictCollisionAtomPhysicalGraph labels presentations state.2 query).endpoints
        ((hpath.definition73AssembledStrictCollisionEventGraphIso labels presentations
          hepsilon state hregular horder hinjective query).edgeEquiv event) := by
  exact hpath.definition73AssembledStrictCollisionOccurrenceEquiv_particlePair
    labels presentations hepsilon state hregular horder hinjective query event

end LinePathWellFormed

end

end Boltzmann.Molecule.RawIncidence

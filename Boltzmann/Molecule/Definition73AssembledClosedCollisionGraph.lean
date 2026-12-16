module

public import Boltzmann.Molecule.Definition73AssembledClosedCollisionOccurrences

/-!
# Literal original C-atom graph of a closed assembled history

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and
3.15--3.17, Footnote 6, Definition 7.3 and Remark 7.4(1),
printed pages 27--30 and 64--67.

The physical graph below retains ALL original normalized particles,
including isolated lines, and original C-atoms whose literal real
times belong to [0,query]. Its actual closed event graph is isomorphic
through the proved event-to-C-atom equivalence, with fixed vertices
and the SAME intrinsic physical endpoints. No counts-only bijection
or particle-pair alignment is assumed.

Both zero-time and terminal collisions are retained, even at query zero.
This is NOT the strict chronological word graph, and no terminal event
is removed. The complete regular state contains both C and O atoms;
only C-atoms are collision edges. No governing certificate, oracle,
layer-window assumption, reduction existence, gate estimate or
measurability conclusion is introduced.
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

/-- The original closed-window C-atom physical multigraph, with all
physical vertices retained and literal atom identities as edges. -/
def definition73ClosedCollisionAtomPhysicalGraph
    (labels : NormalizedLineLabeling M)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (times : Definition73RealAtomTimes M) (query : ℝ≥0) :
    FiniteUndirectedMultigraph (Fin M.lineCount)
      {atom : M.CollisionAtom // 0 ≤ times atom.1 ∧ times atom.1 ≤ (query : ℝ)} where
  endpoints atom := Sym2.mk
    (labels (M.lineOfEdge (M.portEdge (presentations atom.1.1).bottomFirst)))
    (labels (M.lineOfEdge (M.portEdge (presentations atom.1.1).bottomSecond)))

/-- Endpoints are exactly the original atom's normalized bottom owners. -/
theorem definition73ClosedCollisionAtomPhysicalGraph_endpoints
    (labels : NormalizedLineLabeling M)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (times : Definition73RealAtomTimes M) (query : ℝ≥0)
    (atom : {atom : M.CollisionAtom // 0 ≤ times atom.1 ∧ times atom.1 ≤ (query : ℝ)}) :
    (definition73ClosedCollisionAtomPhysicalGraph labels presentations times query).endpoints atom =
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

/-- Finiteness is transported from the original filtered C-atoms,
not imposed as a new actual-event hypothesis. -/
@[reducible] def definition73AssembledClosedCollisionOccurrenceFintype :
    Fintype (CollisionOccurrenceOn epsilon
      (hpath.definition73AssembledTrajectory labels state.1 state.2) query) :=
  Fintype.ofEquiv
    {atom : M.CollisionAtom // 0 ≤ state.2 atom.1 ∧ state.2 atom.1 ≤ (query : ℝ)}
    (hpath.definition73AssembledClosedCollisionOccurrenceEquiv labels presentations
      hepsilon state hregular horder hinjective query).symm

/-- The literal closed physical event graph and original C-atom graph
are isomorphic by the actual event equivalence and identity on particles. -/
def definition73AssembledClosedCollisionEventGraphIso :
    @FiniteUndirectedMultigraphIso
      (Fin M.lineCount)
      (CollisionOccurrenceOn epsilon
        (hpath.definition73AssembledTrajectory labels state.1 state.2) query)
      (Fin M.lineCount)
      {atom : M.CollisionAtom // 0 ≤ state.2 atom.1 ∧ state.2 atom.1 ≤ (query : ℝ)}
      (inferInstance)
      (hpath.definition73AssembledClosedCollisionOccurrenceFintype labels presentations
        hepsilon state hregular horder hinjective query)
      (inferInstance) (inferInstance)
      (@closedCollisionEventGraph d M.lineCount epsilon
        (hpath.definition73AssembledTrajectory labels state.1 state.2) query
        (hpath.definition73AssembledClosedCollisionOccurrenceFintype labels presentations
          hepsilon state hregular horder hinjective query))
      (definition73ClosedCollisionAtomPhysicalGraph labels presentations state.2 query) := by
  letI := hpath.definition73AssembledClosedCollisionOccurrenceFintype labels presentations
    hepsilon state hregular horder hinjective query
  refine {
    vertexEquiv := Equiv.refl (Fin M.lineCount)
    edgeEquiv := hpath.definition73AssembledClosedCollisionOccurrenceEquiv labels presentations
      hepsilon state hregular horder hinjective query
    endpoints_map := ?_ }
  intro event
  have pairEq := hpath.definition73AssembledClosedCollisionOccurrenceEquiv_particlePair
    labels presentations hepsilon state hregular horder hinjective query event
  exact pairEq.symm.trans (congrFun Sym2.map_id event.particlePair).symm

/-- Every actual physical particle, including each isolated line, is fixed. -/
theorem definition73AssembledClosedCollisionEventGraphIso_vertexEquiv :
    letI := hpath.definition73AssembledClosedCollisionOccurrenceFintype labels presentations
      hepsilon state hregular horder hinjective query
    (hpath.definition73AssembledClosedCollisionEventGraphIso labels presentations
      hepsilon state hregular horder hinjective query).vertexEquiv =
        Equiv.refl (Fin M.lineCount) := rfl

/-- The edge map is the SAME literal closed occurrence equivalence. -/
theorem definition73AssembledClosedCollisionEventGraphIso_edgeEquiv :
    letI := hpath.definition73AssembledClosedCollisionOccurrenceFintype labels presentations
      hepsilon state hregular horder hinjective query
    (hpath.definition73AssembledClosedCollisionEventGraphIso labels presentations
      hepsilon state hregular horder hinjective query).edgeEquiv =
        hpath.definition73AssembledClosedCollisionOccurrenceEquiv labels presentations
          hepsilon state hregular horder hinjective query := rfl

/-- The graph isomorphism preserves the literal real time of each edge. -/
theorem definition73AssembledClosedCollisionEventGraphIso_edge_time
    (event : CollisionOccurrenceOn epsilon
      (hpath.definition73AssembledTrajectory labels state.1 state.2) query) :
    letI := hpath.definition73AssembledClosedCollisionOccurrenceFintype labels presentations
      hepsilon state hregular horder hinjective query
    state.2 ((hpath.definition73AssembledClosedCollisionEventGraphIso labels presentations
      hepsilon state hregular horder hinjective query).edgeEquiv event).1.1 =
        (event.time : ℝ) := by
  exact hpath.definition73AssembledClosedCollisionOccurrenceEquiv_time
    labels presentations hepsilon state hregular horder hinjective query event

/-- Physical endpoints agree without a supplied pair-alignment premise. -/
theorem definition73AssembledClosedCollisionEventGraphIso_edge_particlePair
    (event : CollisionOccurrenceOn epsilon
      (hpath.definition73AssembledTrajectory labels state.1 state.2) query) :
    letI := hpath.definition73AssembledClosedCollisionOccurrenceFintype labels presentations
      hepsilon state hregular horder hinjective query
    event.particlePair =
      (definition73ClosedCollisionAtomPhysicalGraph labels presentations state.2 query).endpoints
        ((hpath.definition73AssembledClosedCollisionEventGraphIso labels presentations
          hepsilon state hregular horder hinjective query).edgeEquiv event) := by
  exact hpath.definition73AssembledClosedCollisionOccurrenceEquiv_particlePair
    labels presentations hepsilon state hregular horder hinjective query event

end LinePathWellFormed

end

end Boltzmann.Molecule.RawIncidence

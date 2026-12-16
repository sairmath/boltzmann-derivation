module

public import Boltzmann.Molecule.Cutting.Section15Select2MacroDegree
public import Boltzmann.Molecule.Cutting.SegmentCount
public import Boltzmann.Molecule.RecollisionMultigraph

/-!
# Section 15: literal bond transport through the actual cut-state map

Locked source: arXiv:2408.07818v3, Definition 15.9 Option 2(2), page 184.
The existing actual cut-state map is not an edge equivalence: its target
may contain additional empty edges. Nevertheless it is an equivalence on
literal bonds, since every target bond has a port and the port map is
surjective. This proved fact, rather than an assumed source/target graph
identification, supplies the actual macro graph transport needed by SELECT2.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.ToyCutIncidenceMap
open Boltzmann.Combinatorics

noncomputable section
attribute [local instance] Classical.propDecidable
variable {M N : RawIncidence}

/-- The existing edge embedding retains every original literal bond. -/
def section15BondEmbedding (map : M.ToyCutIncidenceMap N) : M.BondEdge ↪ N.BondEdge where
  toFun e := ⟨map.edges e.val, (map.edgeForm e.val).trans e.property⟩
  inj' := by
    intro e f same
    exact Subtype.ext (map.edges.injective (congrArg Subtype.val same))

/-- A target bond has an actual incident port. Pulling back that port
recovers a source edge and then its bond form through the existing map. -/
theorem section15BondEmbedding_surjective (map : M.ToyCutIncidenceMap N)
    (targetOrientation : N.BondOrientationWellFormed) :
    Function.Surjective map.section15BondEmbedding := by
  intro e
  obtain ⟨p, port⟩ := map.ports.surjective (targetOrientation.portOnSide e .bottom)
  have edge : map.edges (M.portEdge p) = e.val := by
    rw [← map.portEdge, port, targetOrientation.portEdge_portOnSide]
  have form : M.edgeForm (M.portEdge p) = .bond := by
    rw [← map.edgeForm, edge]
    exact e.property
  exact ⟨⟨M.portEdge p, form⟩, Subtype.ext edge⟩

/-- Bond equivalence proved from the actual cut-state map. Extra target
empty edges are irrelevant, but no parallel bond identities are discarded. -/
def section15BondEquiv (map : M.ToyCutIncidenceMap N)
    (targetOrientation : N.BondOrientationWellFormed) : M.BondEdge ≃ N.BondEdge :=
  Equiv.ofBijective map.section15BondEmbedding
    ⟨map.section15BondEmbedding.injective,
      map.section15BondEmbedding_surjective targetOrientation⟩

@[simp] theorem section15BondEquiv_val (map : M.ToyCutIncidenceMap N)
    (targetOrientation : N.BondOrientationWellFormed) (e : M.BondEdge) :
    (map.section15BondEquiv targetOrientation e).val = map.edges e.val := rfl

/-- The orientation-selected port is transported on its original side,
proved by the target's singleton side fiber. -/
theorem section15BondEquiv_port (map : M.ToyCutIncidenceMap N)
    (sourceOrientation : M.BondOrientationWellFormed)
    (targetOrientation : N.BondOrientationWellFormed) (e : M.BondEdge) (side : Side) :
    map.ports (sourceOrientation.portOnSide e side) =
      targetOrientation.portOnSide (map.section15BondEquiv targetOrientation e) side := by
  apply targetOrientation.eq_portOnSide
  · rw [map.portEdge, sourceOrientation.portEdge_portOnSide]
    rfl
  · rw [map.portSide]
    exact sourceOrientation.portSide_portOnSide e side

/-- Parent and child atoms both commute with the same actual bond map. -/
theorem section15BondEquiv_endpoints (map : M.ToyCutIncidenceMap N)
    (sourceOrientation : M.BondOrientationWellFormed)
    (targetOrientation : N.BondOrientationWellFormed) (e : M.BondEdge) :
    targetOrientation.parentAtom (map.section15BondEquiv targetOrientation e) =
        map.atoms (sourceOrientation.parentAtom e) ∧
      targetOrientation.childAtom (map.section15BondEquiv targetOrientation e) =
        map.atoms (sourceOrientation.childAtom e) := by
  constructor
  · change N.portAtom (targetOrientation.portOnSide _ .bottom) = _
    rw [← map.section15BondEquiv_port sourceOrientation targetOrientation, map.portAtom]
    rfl
  · change N.portAtom (targetOrientation.portOnSide _ .top) = _
    rw [← map.section15BondEquiv_port sourceOrientation targetOrientation, map.portAtom]
    rfl

/-- Actual cut-state maps induce an exact literal atom/bond multigraph
isomorphism, despite permitting additional target empty edges. -/
def section15BondGraphIso (map : M.ToyCutIncidenceMap N)
    (sourceOrientation : M.BondOrientationWellFormed)
    (targetOrientation : N.BondOrientationWellFormed) :
    FiniteUndirectedMultigraphIso (M.atomBondMultigraph sourceOrientation)
      (N.atomBondMultigraph targetOrientation) where
  vertexEquiv := map.atoms
  edgeEquiv := map.section15BondEquiv targetOrientation
  endpoints_map e := by
    have endpoints := map.section15BondEquiv_endpoints sourceOrientation targetOrientation e
    change Sym2.mk _ _ = Sym2.mk _ _
    exact congrArg₂ Sym2.mk endpoints.1 endpoints.2

end

end Boltzmann.Molecule.RawIncidence.ToyCutIncidenceMap

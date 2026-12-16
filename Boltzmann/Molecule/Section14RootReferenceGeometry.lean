module

public import Boltzmann.Molecule.Section14RootFreeReference

/-!
# The first root free reference lies on a singleton output segment

The original root fixed port is retained. Its serial free reference is on
that same output segment, which meets only the root atom by regularity.
Consequently it cannot be serial with a reference seeing a later atom.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14RootSegment
open Classical RetainedFixedTopDisintegration
noncomputable section

/-- Strengthen the already constructed actual root free reference with
its singleton-segment geometry, for the common-root creator near case. -/
theorem incidence_root_free_reference_local {M : RawIncidence}
    (root : FixedTopEdge M) (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (uniqueFixed : ∀ edge : M.Edge, M.edgeForm edge = .nonemptyEnd .fixed → edge = root.1.1)
    (rootPort : M.Port) (atRoot : M.portEdge rootPort = root.1.1) (rootTop : M.portSide rootPort = .top)
    (isO : M.atomKind (M.portAtom rootPort) = .O) :
    ∃ freePort : M.Port, M.portAtom freePort = M.portAtom rootPort ∧
      ((RawIncidence.CutComponent.remainderOf (incidence root) Finset.univ).piece
        {M.portAtom rootPort}).IsFreePort freePort ∧
      M.SameMaximalOvSegment root.1.1 (M.portEdge freePort) ∧
      (incidence root).segmentAtoms ((incidence root).portEdge freePort) ⊆ {M.portAtom rootPort} := by
  obtain ⟨freePort, owner, side, _, same, free⟩ :=
    incidence_root_free_reference root path uniqueFixed rootPort atRoot rootTop acyclic isO
  refine ⟨freePort, owner, free, same, ?_⟩
  have rootForm := (M.mem_fixedEndEdges _).mp root.2
  have retained : (incidence root).edgeForm ((incidence root).portEdge rootPort) =
      .nonemptyEnd .fixed := by
    change edgeForm root ((edgeNaming root).symm (edgeNaming root (portTarget root rootPort))) = _
    rw [Equiv.symm_apply_apply]
    have notSplit : ¬ SplitAt root (M.portEdge rootPort) := by
      intro split
      have bond := split.1
      rw [atRoot, rootForm] at bond
      cases bond
    unfold portTarget
    rw [dite_eq_right notSplit]
    change M.edgeForm (M.portEdge rootPort) = .nonemptyEnd .fixed
    rw [atRoot, rootForm]
  have serial : (incidence root).SerialAt (M.portAtom rootPort)
      ((incidence root).portEdge freePort) ((incidence root).portEdge rootPort) := by
    apply ((raw root).toyCutReline_serialAt _ _ _).mpr
    refine ⟨((raw root).edgeAtAtomOnSide_iff _ _ _).mpr ⟨freePort, owner, side, rfl⟩,
      ((raw root).edgeAtAtomOnSide_iff _ _ _).mpr ⟨rootPort, rfl, rootTop, rfl⟩, ?_⟩
    rw [raw_lineOfPort, raw_lineOfPort, atRoot]
    exact (M.lineOfEdge_eq_of_sameMaximalOvSegment same).symm
  have sameOutput := (incidence root).sameMaximalOvSegment_of_oSerialNext
    ⟨M.portAtom rootPort, isO, serial⟩
  rw [(incidence root).segmentAtoms_congr sameOutput]
  exact (incidence root).segmentAtoms_subset_singleton_of_fixed
    (incidence_linePathWellFormed root path acyclic) (incidence_isRegular root path uniqueFixed)
    retained (p₀ := rootPort) rfl

end
end Boltzmann.Molecule.Section14RootSegment

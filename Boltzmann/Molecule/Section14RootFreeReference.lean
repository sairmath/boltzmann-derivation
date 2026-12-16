module

public import Boltzmann.Molecule.Section14RootSegmentRegular
public import Boltzmann.Molecule.Section14RootSegmentPhases
public import Boltzmann.Molecule.LineCollisionGraph
public import Boltzmann.Molecule.Definition73RegularOvSegmentPhases
public import Boltzmann.Molecule.Cutting.Definition94

/-!
# An initial root fixed end has a free reference at the first cut

If a fixed end remains at another original atom after cutting the root,
the root must be O. Its original serial bottom port is a literal free end
after regularization, and reads the original root-segment phase. This is
the missing reference for the one-initial-fixed-end case of Point 5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14RootSegment
open Classical RetainedFixedTopDisintegration
noncomputable section

variable {M : RawIncidence} (root : FixedTopEdge M) (path : M.LinePathWellFormed)
  (uniqueFixed : ∀ edge : M.Edge, M.edgeForm edge = .nonemptyEnd .fixed → edge = root.1.1)
  (rootPort : M.Port) (atRoot : M.portEdge rootPort = root.1.1) (rootTop : M.portSide rootPort = .top)

include path uniqueFixed atRoot rootTop

/-- If another atom carries an initial fixed end, the root atom is O.
A nontrivial original serial chain into the top end has its final O-step
at the root atom; the reverse direction cannot leave a top end. -/
theorem incidence_root_isO_of_other_initial_fixed (port : M.Port)
    (fixed : (incidence root).edgeForm ((incidence root).portEdge port) = .nonemptyEnd .fixed)
    (different : M.portAtom port ≠ M.portAtom rootPort) : M.atomKind (M.portAtom rootPort) = .O := by
  obtain ⟨portTop, same⟩ := incidence_fixed_port_on_original_root_segment root path uniqueFixed port fixed
  have rootInc : M.EdgeAtAtomOnSide (M.portAtom rootPort) .top root.1.1 :=
    (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨rootPort, rfl, rootTop, atRoot⟩
  have portInc : M.EdgeAtAtomOnSide (M.portAtom port) .top (M.portEdge port) :=
    (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, portTop, rfl⟩
  have differentEdges : M.portEdge port ≠ root.1.1 := by
    intro equal
    exact different (path.eq_atom_of_edgeAtAtomOnSide (equal ▸ portInc) rootInc)
  have rootNonempty : M.edgeForm root.1.1 ≠ .emptyEnd := by
    rw [(M.mem_fixedEndEdges _).mp root.2]
    intro impossible; cases impossible
  have chain : Relation.ReflTransGen M.OSerialNext (M.portEdge port) root.1.1 := by
    rcases M.reflTransGen_oSerialNext_total path same with forward | backward
    · rcases forward.cases_head with equal | ⟨next, step, _⟩
      · exact False.elim (differentEdges equal.symm)
      · exact False.elim (M.not_oSerialNext_of_topEnd path root.1.2 rootNonempty next step)
    · exact backward
  rcases chain.cases_tail with equal | ⟨edge, _, atom, kind, serial⟩
  · exact False.elim (differentEdges equal.symm)
  · have atomEqual := path.eq_atom_of_edgeAtAtomOnSide serial.2.1 rootInc
    exact atomEqual ▸ kind

/-- At an O-root, the original serial bottom port is an actual free end.
It remains on the original root segment even though that segment was split. -/
theorem incidence_root_free_reference (acyclic : M.ParentAcyclic) (isO : M.atomKind (M.portAtom rootPort) = .O) :
    ∃ freePort : M.Port, M.portAtom freePort = M.portAtom rootPort ∧
      M.portSide freePort = .bottom ∧
      (incidence root).edgeForm ((incidence root).portEdge freePort) = .nonemptyEnd .free ∧
      M.SameMaximalOvSegment root.1.1 (M.portEdge freePort) ∧
      ((RawIncidence.CutComponent.remainderOf (incidence root) Finset.univ).piece
        {M.portAtom rootPort}).IsFreePort freePort := by
  obtain ⟨edge, serial⟩ := path.exists_serialAt_of_top_incidence
    ((M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨rootPort, rfl, rootTop, atRoot⟩)
  obtain ⟨freePort, owner, side, attached⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp serial.1
  have same : M.SameMaximalOvSegment root.1.1 (M.portEdge freePort) := by
    rw [attached]
    exact M.sameMaximalOvSegment_symm (M.sameMaximalOvSegment_of_oSerialNext
      ⟨M.portAtom rootPort, isO, serial⟩)
  have free := incidence_bottom_port_on_original_root_segment_free root path uniqueFixed freePort side same
  refine ⟨freePort, owner, side, free, same, ?_⟩
  let output := incidence root
  have member : output.portAtom freePort ∈ ({M.portAtom rootPort} : Finset output.Atom) :=
    Finset.mem_singleton.mpr owner
  refine ⟨member, ?_⟩
  rw [RawIncidence.CutComponent.piece_remainderOf_portForm output
    (incidence_linePathWellFormed root path acyclic) (incidence_parentAcyclic root acyclic)
    (incidence_isRegular root path uniqueFixed) _ _ member]
  by_cases inside : output.SegmentIntact {M.portAtom rootPort} (output.portEdge freePort)
  · rw [output.piecePortForm_of_inside (output.segmentIntact_univ _) inside]
    exact free
  · apply output.piecePortForm_eq_free (output.segmentIntact_univ _) inside
    rintro ⟨atom, atRootAtom, different, _⟩
    exact different ((Finset.mem_singleton.mp atRootAtom).trans owner.symm)

omit atRoot rootTop in
/-- The actual copied phase at that free reference equals every initial
fixed port's copied phase under original regular contact geometry. -/
theorem incidence_root_free_reference_phase {d : ℕ} {epsilon : ℝ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (contacts : ∀ atom : M.Atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (freePort : M.Port) (same : M.SameMaximalOvSegment root.1.1 (M.portEdge freePort))
    (port : M.Port)
    (fixed : (incidence root).edgeForm ((incidence root).portEdge port) = .nonemptyEnd .fixed) :
    phaseCopy root state.1 ((incidence root).portEdge freePort) =
      phaseCopy root state.1 ((incidence root).portEdge port) := by
  rw [phaseCopy_port, phaseCopy_port]
  have other := (incidence_fixed_port_on_original_root_segment root path uniqueFixed port fixed).2
  exact path.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment presentations epsilon state contacts
    (M.sameMaximalOvSegment_trans (M.sameMaximalOvSegment_symm same) other)

end
end Boltzmann.Molecule.Section14RootSegment

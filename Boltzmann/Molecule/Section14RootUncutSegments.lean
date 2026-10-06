module

public import Boltzmann.Molecule.Section14RootSegmentNoTwo

/-!
# Segments outside the root segment are unchanged

The actual regularization copies every nonsplit edge once. Original
O-serial steps lift to the actual output, so ports on one segment outside
the root segment remain connected there, with exactly the same atom set.
This transports the earlier-cluster removed witness for the joining O-atom.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14RootSegment
open Classical RetainedFixedTopDisintegration
noncomputable section

variable {M : RawIncidence} (root : FixedTopEdge M)

private theorem unchanged_port_edge_eq {p q : M.Port}
    (same : M.portEdge p = M.portEdge q) (notSplit : ¬ SplitAt root (M.portEdge p)) :
    (incidence root).portEdge p = (incidence root).portEdge q := by
  change edgeNaming root (portTarget root p) = edgeNaming root (portTarget root q)
  apply congrArg (edgeNaming root)
  have other : ¬ SplitAt root (M.portEdge q) := same ▸ notSplit
  unfold portTarget
  rw [dite_eq_right notSplit, dite_eq_right other]
  exact congrArg Sum.inl (Subtype.ext same)

private theorem serial_ports_lift {atom : M.Atom} {lower upper : M.Edge}
    (kind : M.atomKind atom = .O) (serial : M.SerialAt atom lower upper) :
    ∃ p q : M.Port, M.portEdge p = lower ∧ M.portEdge q = upper ∧
      (incidence root).SameMaximalOvSegment ((incidence root).portEdge p) ((incidence root).portEdge q) := by
  obtain ⟨p, ownerP, bottom, edgeP⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp serial.1
  obtain ⟨q, ownerQ, top, edgeQ⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp serial.2.1
  refine ⟨p, q, edgeP, edgeQ, (incidence root).sameMaximalOvSegment_of_oSerialNext ⟨atom, kind, ?_⟩⟩
  apply ((raw root).toyCutReline_serialAt _ _ _).mpr
  refine ⟨((raw root).edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, ownerP, bottom, rfl⟩,
    ((raw root).edgeAtAtomOnSide_iff _ _ _).mpr ⟨q, ownerQ, top, rfl⟩, ?_⟩
  rw [raw_lineOfPort, raw_lineOfPort, edgeP, edgeQ]
  exact serial.2.2

/-- Original ports on a segment outside the root segment stay on one
actual output segment, with their literal port identities unchanged. -/
theorem incidence_ports_same_of_not_root (first second : M.Port)
    (outside : ¬ M.SameMaximalOvSegment root.1.1 (M.portEdge first))
    (same : M.SameMaximalOvSegment (M.portEdge first) (M.portEdge second)) :
    (incidence root).SameMaximalOvSegment ((incidence root).portEdge first) ((incidence root).portEdge second) := by
  have notSplit (edge : M.Edge) (fromFirst : M.SameMaximalOvSegment (M.portEdge first) edge) :
      ¬ SplitAt root edge := fun split =>
    outside (split.2.trans (M.sameMaximalOvSegment_symm fromFirst))
  have transport : ∀ (edge : M.Edge), M.SameMaximalOvSegment (M.portEdge first) edge →
      ∀ q : M.Port, M.portEdge q = edge →
        (incidence root).SameMaximalOvSegment ((incidence root).portEdge first) ((incidence root).portEdge q) := by
    intro edge connected
    induction connected with
    | refl =>
        intro q attached
        have equal := unchanged_port_edge_eq root attached.symm
          (notSplit _ (M.sameMaximalOvSegment_refl _))
        rw [equal]; exact (incidence root).sameMaximalOvSegment_refl _
    | @tail middle last before adjacent ih =>
        intro q attached
        have witnesses : ∃ p r : M.Port, M.portEdge p = middle ∧ M.portEdge r = last ∧
            (incidence root).SameMaximalOvSegment ((incidence root).portEdge p) ((incidence root).portEdge r) := by
          rcases adjacent with ⟨atom, kind, serial⟩ | ⟨atom, kind, serial⟩
          · exact serial_ports_lift root kind serial
          · obtain ⟨p, r, atLast, atMiddle, relation⟩ := serial_ports_lift root kind serial
            exact ⟨r, p, atMiddle, atLast, (incidence root).sameMaximalOvSegment_symm relation⟩
        obtain ⟨p, r, atMiddle, atLast, relation⟩ := witnesses
        have untouched : ¬ SplitAt root (M.portEdge r) := by
          rw [atLast]
          exact notSplit last (before.tail adjacent)
        have equal := unchanged_port_edge_eq root (atLast.trans attached.symm) untouched
        rw [← equal]
        exact (ih p atMiddle).trans relation
  exact transport _ same second rfl

/-- Away from the original root segment, an actual output port segment
has exactly its original atoms, so removed original witnesses remain
valid witnesses that the actual output segment is broken. -/
theorem incidence_port_segmentAtoms_eq_of_not_root (port : M.Port)
    (outside : ¬ M.SameMaximalOvSegment root.1.1 (M.portEdge port)) :
    (incidence root).segmentAtoms ((incidence root).portEdge port) = M.segmentAtoms (M.portEdge port) := by
  ext atom
  constructor
  · intro member
    obtain ⟨q, owner, same⟩ := ((incidence root).mem_segmentAtoms _ atom).mp member
    exact (M.mem_segmentAtoms _ atom).mpr
      ⟨q, owner, incidence_port_same_segment_original root port q same⟩
  · intro member
    obtain ⟨q, owner, same⟩ := (M.mem_segmentAtoms _ atom).mp member
    exact ((incidence root).mem_segmentAtoms _ atom).mpr
      ⟨q, owner, incidence_ports_same_of_not_root root port q outside same⟩

/-- Away from the root segment, actual and original intactness agree at
the same atom state. This reads the proved equality of segment atom sets. -/
theorem incidence_port_segmentIntact_iff_of_not_root {S : Finset M.Atom} (port : M.Port)
    (outside : ¬ M.SameMaximalOvSegment root.1.1 (M.portEdge port)) :
    (incidence root).SegmentIntact S ((incidence root).portEdge port) ↔
      M.SegmentIntact S (M.portEdge port) := by
  change ((incidence root).segmentAtoms ((incidence root).portEdge port) ⊆ S) ↔
    (M.segmentAtoms (M.portEdge port) ⊆ S)
  rw [incidence_port_segmentAtoms_eq_of_not_root root port outside]
  rfl

end
end Boltzmann.Molecule.Section14RootSegment

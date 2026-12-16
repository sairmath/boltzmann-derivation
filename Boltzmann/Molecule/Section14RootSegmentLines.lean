module

public import Boltzmann.Molecule.Section14RootSegmentArity
public import Boltzmann.Molecule.Cutting.SegmentLinear
public import Boltzmann.Molecule.DeletedClusterGraphComponents

/-!
# Complete lines of the Section 14 root-segment regularization

New parent steps are unchanged original bonds. Serial partners use the
same original ports and old owners. The existing serial-component backend
then constructs actual complete lines, including retained empty lines.
This supplies the incidence used by Section 14.3, Point 4.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14RootSegment
open Classical RetainedFixedTopDisintegration
noncomputable section

variable {M : RawIncidence} (root : FixedTopEdge M)

/-- Splitting removes parent steps and introduces no new parent step. -/
theorem raw_parent_original (parent child : M.Atom)
    (step : (raw root).Parent parent child) : M.Parent parent child := by
  obtain ⟨edge, form, bottom, top⟩ := step
  obtain ⟨original | ⟨original, side⟩, rfl⟩ := (edgeNaming root).surjective edge
  · rw [raw_edgeForm_named] at form
    have originalInc (atom : M.Atom) (side : Side)
        (inc : (raw root).EdgeAtAtomOnSide atom side (edgeNaming root (.inl original))) :
        M.EdgeAtAtomOnSide atom side original.val := by
      obtain ⟨port, pa, ps, pe⟩ := ((raw root).edgeAtAtomOnSide_iff _ _ _).mp inc
      rw [raw_portEdge_named_iff, portTarget_unchanged_iff] at pe
      exact (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, pa, ps, pe⟩
    exact ⟨original.val, form, originalInc parent .bottom bottom,
      originalInc child .top top⟩
  · rw [raw_edgeForm_named] at form
    cases side <;> cases form

theorem raw_parentAcyclic (acyclic : M.ParentAcyclic) : (raw root).ParentAcyclic := by
  intro atom cycle
  exact acyclic atom (Relation.TransGen.mono (raw_parent_original root) _ _ cycle)

theorem raw_bottomSerial (path : M.LinePathWellFormed) (atom : M.Atom)
    (edge : (raw root).Edge) (incident : (raw root).EdgeAtAtomOnSide atom .bottom edge) :
    ∃ upper, (raw root).SerialAt atom edge upper := by
  obtain ⟨p, pa, ps, pe⟩ := ((raw root).edgeAtAtomOnSide_iff _ _ _).mp incident
  obtain ⟨oldUpper, serial⟩ := path.exists_serialAt_portEdge
    ((M.mem_bottomPortsAt atom p).mpr ⟨pa, ps⟩)
  obtain ⟨q, qa, qs, qe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp serial.2.1
  refine ⟨(raw root).portEdge q, incident, ?_, ?_⟩
  · exact ((raw root).edgeAtAtomOnSide_iff _ _ _).mpr ⟨q, qa, qs, rfl⟩
  · rw [← pe, raw_lineOfPort, raw_lineOfPort, qe]
    exact serial.2.2

theorem raw_topSerial (path : M.LinePathWellFormed) (atom : M.Atom)
    (edge : (raw root).Edge) (incident : (raw root).EdgeAtAtomOnSide atom .top edge) :
    ∃ lower, (raw root).SerialAt atom lower edge := by
  obtain ⟨q, qa, qs, qe⟩ := ((raw root).edgeAtAtomOnSide_iff _ _ _).mp incident
  obtain ⟨oldLower, serial⟩ := path.exists_serialAt_of_top_incidence
    ((M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨q, qa, qs, rfl⟩)
  obtain ⟨p, pa, ps, pe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp serial.1
  refine ⟨(raw root).portEdge p, ?_, incident, ?_⟩
  · exact ((raw root).edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, pa, ps, rfl⟩
  · rw [← qe, raw_lineOfPort, raw_lineOfPort, pe]
    exact serial.2.2

private theorem raw_edge_unique (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (atom : M.Atom) (side : Side) (first second : (raw root).Edge)
    (firstInc : (raw root).EdgeAtAtomOnSide atom side first)
    (secondInc : (raw root).EdgeAtAtomOnSide atom side second)
    (owner : (raw root).lineOfEdge first = (raw root).lineOfEdge second) : first = second := by
  obtain ⟨p, pa, ps, pe⟩ := ((raw root).edgeAtAtomOnSide_iff _ _ _).mp firstInc
  obtain ⟨q, qa, qs, qe⟩ := ((raw root).edgeAtAtomOnSide_iff _ _ _).mp secondInc
  have oldOwner : M.lineOfEdge (M.portEdge p) = M.lineOfEdge (M.portEdge q) := by
    rw [← raw_lineOfPort root p, ← raw_lineOfPort root q, pe, qe]
    exact owner
  have same := M.port_eq_of_same_atom_side_line path acyclic
    (pa.trans qa.symm) (ps.trans qs.symm) oldOwner
  exact pe.symm.trans ((congrArg (raw root).portEdge same).trans qe)

theorem raw_serialUnique (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (atom : M.Atom) (lower upper lower' upper' : (raw root).Edge)
    (first : (raw root).SerialAt atom lower upper)
    (second : (raw root).SerialAt atom lower' upper')
    (owner : (raw root).lineOfEdge lower = (raw root).lineOfEdge lower') :
    lower = lower' ∧ upper = upper' := by
  refine ⟨raw_edge_unique root path acyclic atom .bottom lower lower' first.1 second.1 owner, ?_⟩
  exact raw_edge_unique root path acyclic atom .top upper upper' first.2.1 second.2.1
    (first.2.2.symm.trans (owner.trans second.2.2))

/-- Actual connected serial-component ownership after the specified bond split. -/
abbrev incidence : RawIncidence := (raw root).toyCutReline

/-- Complete output paths are constructed from original certificates. -/
theorem incidence_linePathWellFormed (path : M.LinePathWellFormed)
    (acyclic : M.ParentAcyclic) : (incidence root).LinePathWellFormed :=
  (raw root).toyCutReline_linePathWellFormed
    (raw_bondOrientation root path) (raw_nonemptyEndArity root path)
    (raw_emptyEndArity root path) (raw_parentAcyclic root acyclic)
    (raw_bottomSerial root path) (raw_topSerial root path)
    (raw_serialUnique root path acyclic)

theorem incidence_parentAcyclic (acyclic : M.ParentAcyclic) :
    (incidence root).ParentAcyclic := raw_parentAcyclic root acyclic

theorem incidence_atomsHaveTwoTopPorts (valence : M.AtomsHaveTwoTopPorts) :
    (incidence root).AtomsHaveTwoTopPorts := valence

theorem incidence_atomsHaveTwoBottomPorts (valence : M.AtomsHaveTwoBottomPorts) :
    (incidence root).AtomsHaveTwoBottomPorts := valence

end
end Boltzmann.Molecule.Section14RootSegment

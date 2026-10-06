module

public import Boltzmann.HardSphere.Section5TracePaperEdgeReadback

/-!
# Original incidence readback along a creation trace

Complete deletion sends every edge of one O-serial segment to its original
C edge. Retained C incidence and the two original edges of each O tag are
therefore available on either side of every atom in the created target.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Definition510CreationTrace
open Classical Boltzmann.Molecule
noncomputable section

variable {N ell : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
  {G : Finset (Definition510PossibleOverlap base)} {schedule : Definition510OverlapSchedule base G}
  {target : LabeledMolecule} (trace : Definition510CreationTrace base G schedule target)

/-- The original edge map is constant on every maximal O-serial segment. -/
theorem edgeToBase_eq_of_sameMaximalOvSegment
    {first second : target.data.incidence.Edge}
    (same : target.data.incidence.SameMaximalOvSegment first second) :
    trace.edgeToBase first = trace.edgeToBase second := by
  have mapEq : definition57AllODeletionEdgeMap trace.allODeletion = trace.edgeToBase :=
    trace.chain.allODeletionEdgeMap_eq_edgeToStart base.1.isCMolecule
  rw [← mapEq]
  apply (base.1.isCMolecule.sameMaximalOvSegment_iff_eq _ _).mp
  apply base.1.data.incidence.sameMaximalOvSegment_of_mem_maximalOvSegment
    (trace.allODeletion.cSkeletonEdgeEquiv (target.data.incidence.maximalOvSegmentOf first))
  · exact definition57AllODeletion_mem_cSkeletonEdgeEquiv trace.allODeletion _
      (target.data.incidence.mem_maximalOvSegmentOf first)
  · exact definition57AllODeletion_mem_cSkeletonEdgeEquiv trace.allODeletion _
      ((target.data.incidence.mem_maximalOvSegmentEdges first second).mpr same)

/-- Complete deletion preserves the original side of every retained C incidence. -/
theorem edgeToBase_cIncidence (atom : target.data.incidence.CAtom)
    (side : Side) (edge : target.data.incidence.Edge)
    (incident : target.data.incidence.EdgeAtAtomOnSide atom.1 side edge) :
    base.1.data.incidence.EdgeAtAtomOnSide (trace.allODeletion.cAtomEquiv atom).1
      side (trace.edgeToBase edge) := by
  have member := definition57AllODeletion_mem_cSkeletonEdgeEquiv trace.allODeletion
    (target.data.incidence.maximalOvSegmentOf edge)
    (target.data.incidence.mem_maximalOvSegmentOf edge)
  have segment := base.1.data.incidence.eq_maximalOvSegmentOf_of_mem
    (trace.allODeletion.cSkeletonEdgeEquiv (target.data.incidence.maximalOvSegmentOf edge)) member
  have mapped := (trace.allODeletion.cSkeletonEdgeIncidentAtOnSide_map_iff
    (target.data.incidence.maximalOvSegmentOf edge) atom side).mpr
      ⟨edge, target.data.incidence.mem_maximalOvSegmentOf edge, incident⟩
  rw [segment] at mapped
  have raw := (base.1.isCMolecule.cSkeletonEdgeIncidentAtOnSide_maximalOvSegmentOf_iff
    _ _ side).mp mapped
  have mapEq : definition57AllODeletionEdgeMap trace.allODeletion = trace.edgeToBase :=
    trace.chain.allODeletionEdgeMap_eq_edgeToStart base.1.isCMolecule
  rwa [mapEq] at raw

/-- Either side of an O-atom reads one of the two literal edges in its original tag. -/
theorem edgeToBase_oIncidence (atom : target.data.incidence.OAtom)
    (side : Side) (edge : target.data.incidence.Edge)
    (incident : target.data.incidence.EdgeAtAtomOnSide atom.1 side edge) :
    trace.edgeToBase edge = (trace.canonicalTargetOAtomEquivSet atom).1.firstEdge ∨
      trace.edgeToBase edge = (trace.canonicalTargetOAtomEquivSet atom).1.secondEdge := by
  have lower : ∃ bottom : target.data.incidence.Edge,
      target.data.incidence.EdgeAtAtomOnSide atom.1 .bottom bottom ∧
        trace.edgeToBase bottom = trace.edgeToBase edge := by
    cases side with
    | bottom => exact ⟨edge, incident, rfl⟩
    | top =>
        obtain ⟨bottom, serial⟩ :=
          target.wellFormed.linePathWellFormed.exists_serialAt_of_top_incidence incident
        exact ⟨bottom, serial.1, trace.edgeToBase_eq_of_sameMaximalOvSegment
          (target.data.incidence.sameMaximalOvSegment_of_oSerialNext ⟨atom.1, atom.2, serial⟩)⟩
  obtain ⟨bottom, bottomIncident, same⟩ := lower
  have member : bottom ∈ definition510OAtomBottomEdgePair target.data.incidence
      target.wellFormed.atomsHaveTwoBottomPorts atom := by
    obtain ⟨port, owner, portSide, portEdge⟩ :=
      (target.data.incidence.edgeAtAtomOnSide_iff atom.1 .bottom bottom).mp bottomIncident
    have portMember := (target.data.incidence.mem_bottomPortsAt atom.1 port).mpr ⟨owner, portSide⟩
    let pair := target.data.incidence.bottomPortPair target.wellFormed.atomsHaveTwoBottomPorts atom.1
    rw [pair.exact_ports, Finset.mem_insert, Finset.mem_singleton] at portMember
    rcases portMember with first | second
    · simp only [definition510OAtomBottomEdgePair, Sym2.mem_iff]
      exact Or.inl (portEdge.symm.trans (congrArg target.data.incidence.portEdge first))
    · simp only [definition510OAtomBottomEdgePair, Sym2.mem_iff]
      exact Or.inr (portEdge.symm.trans (congrArg target.data.incidence.portEdge second))
  have mapped := Sym2.mem_map.mpr ⟨bottom, member, same⟩
  rw [trace.canonicalTargetOAtomEquivSet_bottomEdgePair_map atom] at mapped
  exact (Sym2.mem_iff).mp mapped

end
end Boltzmann.HardSphere.Definition510CreationTrace

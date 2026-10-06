module

public import Boltzmann.Molecule.Section14RootSegmentRaw

/-!
# Actual edge arities for the root-segment regularization

The fibers are the literal old ports, restricted to one side exactly for
the bonds split in Section 14.3, Point 4. These are the local certificates
used to construct the output's complete serial-component lines.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14RootSegment
open Classical RetainedFixedTopDisintegration
noncomputable section

variable {M : RawIncidence} (root : FixedTopEdge M)

theorem raw_edgeForm_named (edge : EdgeCarrier root) :
    (raw root).edgeForm (edgeNaming root edge) = edgeForm root edge := by
  change edgeForm root ((edgeNaming root).symm (edgeNaming root edge)) = _
  rw [Equiv.symm_apply_apply]

theorem raw_portEdge_named_iff (port : M.Port) (edge : EdgeCarrier root) :
    (raw root).portEdge port = edgeNaming root edge ↔ portTarget root port = edge :=
  (edgeNaming root).injective.eq_iff

theorem raw_ports_unchanged (edge : UnchangedEdge root) :
    (raw root).portsOfEdge (edgeNaming root (.inl edge)) = M.portsOfEdge edge.val := by
  ext port
  rw [(raw root).mem_portsOfEdge, raw_portEdge_named_iff, portTarget_unchanged_iff]
  exact (M.mem_portsOfEdge edge.val port).symm

theorem raw_ports_split (edge : SplitBond root) (side : Side) :
    (raw root).portsOfEdge (edgeNaming root (.inr (edge, side))) =
      M.portsOfEdgeOnSide edge.val side := by
  ext port
  rw [(raw root).mem_portsOfEdge, raw_portEdge_named_iff, portTarget_split_iff]
  exact (M.mem_portsOfEdgeOnSide edge.val side port).symm

theorem raw_portsOnSide_unchanged (edge : UnchangedEdge root) (side : Side) :
    (raw root).portsOfEdgeOnSide (edgeNaming root (.inl edge)) side =
      M.portsOfEdgeOnSide edge.val side := by
  unfold RawIncidence.portsOfEdgeOnSide
  rw [raw_ports_unchanged]
  rfl

/-- A new bond is an unchanged original bond, with its original orientation. -/
theorem raw_bondOrientation (path : M.LinePathWellFormed) :
    (raw root).BondOrientationWellFormed := by
  have sideCard (edge : (raw root).Edge) (bond : (raw root).edgeForm edge = .bond)
      (side : Side) : ((raw root).portsOfEdgeOnSide edge side).card = 1 := by
    obtain ⟨original | ⟨original, copySide⟩, rfl⟩ := (edgeNaming root).surjective edge
    · rw [raw_portsOnSide_unchanged]
      rw [raw_edgeForm_named] at bond
      cases side with
      | bottom => exact path.bondOrientation.bottomPort_card original.val bond
      | top => exact path.bondOrientation.topPort_card original.val bond
    · rw [raw_edgeForm_named] at bond
      cases copySide <;> cases bond
  exact ⟨fun edge bond => sideCard edge bond .bottom,
    fun edge bond => sideCard edge bond .top⟩

/-- Each split end has exactly the one original port on its specified side. -/
theorem raw_nonemptyEndArity (path : M.LinePathWellFormed) :
    (raw root).NonemptyEndsHaveOnePort := by
  intro edge status form
  obtain ⟨original | ⟨original, side⟩, rfl⟩ := (edgeNaming root).surjective edge
  · rw [raw_ports_unchanged]
    rw [raw_edgeForm_named] at form
    exact path.nonemptyEndArity original.val status form
  · rw [raw_ports_split]
    cases side with
    | bottom => exact path.bondOrientation.bottomPort_card original.val original.property.1
    | top => exact path.bondOrientation.topPort_card original.val original.property.1

/-- Empty edges are unchanged and still have no ports. -/
theorem raw_emptyEndArity (path : M.LinePathWellFormed) :
    (raw root).EmptyEndsHaveNoPorts := by
  intro edge form
  obtain ⟨original | ⟨original, side⟩, rfl⟩ := (edgeNaming root).surjective edge
  · rw [raw_ports_unchanged]
    rw [raw_edgeForm_named] at form
    exact path.emptyEndArity original.val form
  · rw [raw_edgeForm_named] at form
    cases side <;> cases form

end
end Boltzmann.Molecule.Section14RootSegment

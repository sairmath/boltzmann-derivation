module

public import Boltzmann.Molecule.Section14RootSegmentLines

/-!
# Literal top boundaries of the root-segment regularization

Every original top end survives. A split bond contributes one new fixed
top end and one free bottom end. In particular there is no new free top
integration variable. These boundary facts feed the native complementary
top-volume comparison for Section 14.3, Point 4.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14RootSegment
open Classical RetainedFixedTopDisintegration
noncomputable section

variable {M : RawIncidence} (root : FixedTopEdge M)

theorem unchanged_isTopEnd_iff (edge : UnchangedEdge root) :
    (incidence root).IsTopEnd (edgeNaming root (.inl edge)) ↔ M.IsTopEnd edge.val := by
  apply Iff.trans ((incidence root).isTopEnd_iff (edgeNaming root (.inl edge)))
  apply Iff.trans ?_ (M.isTopEnd_iff edge.val).symm
  have ends : edgeNaming root (.inl edge) ∈ (incidence root).endEdges ↔ edge.val ∈ M.endEdges := by
    apply Iff.trans ((incidence root).mem_endEdges (edgeNaming root (.inl edge)))
    apply Iff.trans ?_ (M.mem_endEdges edge.val).symm
    change (raw root).edgeForm (edgeNaming root (.inl edge)) = .nonemptyEnd .free ∨
      (raw root).edgeForm (edgeNaming root (.inl edge)) = .nonemptyEnd .fixed ∨
      (raw root).edgeForm (edgeNaming root (.inl edge)) = .emptyEnd ↔ _
    rw [raw_edgeForm_named]
    rfl
  apply Iff.and ends
  change (raw root).edgeForm (edgeNaming root (.inl edge)) = .emptyEnd ∨
    (∃ p ∈ (raw root).portsOfEdge (edgeNaming root (.inl edge)), M.portSide p = .top) ↔ _
  rw [raw_edgeForm_named, raw_ports_unchanged]
  rfl

private theorem top_not_split (edge : M.TopEnd) : ¬ SplitAt root edge.val := by
  intro split
  have endForm := (M.mem_endEdges edge.val).mp ((M.isTopEnd_iff edge.val).mp edge.property).1
  rw [split.1] at endForm
  rcases endForm with impossible | impossible | impossible <;> cases impossible

/-- Every literal original top end is retained, including empty ends. -/
def topEndCopy (edge : M.TopEnd) : (incidence root).TopEnd :=
  ⟨edgeNaming root (.inl ⟨edge.val, top_not_split root edge⟩),
    (unchanged_isTopEnd_iff root ⟨edge.val, top_not_split root edge⟩).mpr edge.property⟩

theorem topEndCopy_injective : Function.Injective (topEndCopy root) := by
  intro first second equal
  have named := (edgeNaming root).injective (congrArg Subtype.val equal)
  have original := congrArg Subtype.val (Sum.inl.inj named)
  exact Subtype.ext original

theorem topEndCopy_form (edge : M.TopEnd) :
    (incidence root).edgeForm (topEndCopy root edge).val = M.edgeForm edge.val :=
  raw_edgeForm_named root (.inl ⟨edge.val, top_not_split root edge⟩)

/-- The new top copy is fixed and has its actual original top-side port. -/
theorem split_top_isTopEnd (path : M.LinePathWellFormed) (edge : SplitBond root) :
    (incidence root).IsTopEnd (edgeNaming root (.inr (edge, .top))) := by
  apply ((incidence root).isTopEnd_iff _).mpr
  have form : (incidence root).edgeForm (edgeNaming root (.inr (edge, .top))) =
      .nonemptyEnd .fixed := raw_edgeForm_named root _
  refine ⟨((incidence root).mem_endEdges _).mpr (Or.inr (Or.inl form)), Or.inr ?_⟩
  obtain ⟨port, member⟩ := Finset.card_pos.mp (by
    rw [path.bondOrientation.topPort_card edge.val edge.property.1]; omega)
  have original := (M.mem_portsOfEdgeOnSide edge.val .top port).mp member
  refine ⟨port, ?_, original.2⟩
  apply ((incidence root).mem_portsOfEdge _ port).mpr
  exact (raw_portEdge_named_iff root port _).mpr
    ((portTarget_split_iff root port edge .top).mpr original)

theorem split_bottom_not_isTopEnd (edge : SplitBond root) :
    ¬ (incidence root).IsTopEnd (edgeNaming root (.inr (edge, .bottom))) := by
  intro top
  rcases ((incidence root).isTopEnd_iff _).mp top with ⟨_, empty | ⟨port, member, side⟩⟩
  · have form := raw_edgeForm_named root (.inr (edge, .bottom))
    have impossible := form.symm.trans empty
    cases impossible
  · have named := ((incidence root).mem_portsOfEdge _ port).mp member
    have original := (portTarget_split_iff root port edge .bottom).mp
      ((raw_portEdge_named_iff root port _).mp named)
    have impossible := original.2.symm.trans side
    cases impossible

/-- All top ends are original or are the actual fixed top copy of a split bond. -/
theorem topEnd_classification (edge : (incidence root).TopEnd) :
    (∃ original : M.TopEnd, topEndCopy root original = edge) ∨
      ∃ original : SplitBond root, edge.val = edgeNaming root (.inr (original, .top)) := by
  rcases edge with ⟨edge, top⟩
  obtain ⟨original | ⟨original, side⟩, rfl⟩ := (edgeNaming root).surjective edge
  · left
    refine ⟨⟨original.val, (unchanged_isTopEnd_iff root original).mp top⟩, ?_⟩
    rfl
  · cases side with
    | bottom => exact False.elim (split_bottom_not_isTopEnd root original top)
    | top => exact Or.inr ⟨original, rfl⟩

end
end Boltzmann.Molecule.Section14RootSegment

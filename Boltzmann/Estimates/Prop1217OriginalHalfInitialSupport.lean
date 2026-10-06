module

public import Boltzmann.Estimates.Prop1217OriginalHalfNoneLines
public import Boltzmann.Estimates.Prop1217EffectiveLinkEndpointDegree

/-!
# Initial-link-within alternatives on retained lines lie in literal Y

The original Definition 3.19 alternative need not link the selected line
itself: it may reach another line through its Y component. Prove that
the original strict-lower connection is already a connection within Y,
then apply the replacement's exact support and distinct-partner theorem.
The incoming initial-link alternative remains a local premise; proving
its exceptional-set bound from actual Proposition 12.9 is still separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10

variable {M : LabeledMolecule} {R : M.data.layers.Refinement} {gamma : ℕ} {K : LayerSelectionConstants}

/-- For a retained selected line, the actual initial-link-within
alternative restricts to the unchanged original Y component union. -/
theorem q1217_half_none_initial_link_within_Y (lowest : M.data.layers.bounds.ellLo = 1)
    (sel : q1213OriginalHalfUpper M R gamma K) (p : M.data.incidence.Line)
    (retained : p ∈ q1217HalfNoneRetained sel)
    (initial : M.data.FormsInitialLinkWithin M.wellFormed (R.atomsThinIio sel.zetaU) p) :
    M.data.FormsInitialLinkWithin M.wellFormed
      (proposition1213Y R M.wellFormed.bondOrientation (q1213BoundaryLines M sel.boundary)
        sel.lineSet none sel.zetaU) p := by
  obtain ⟨other, same | joined, linked⟩ := initial
  · exact ⟨other, Or.inl same, linked⟩
  · obtain ⟨a, b, aMiddle, bMiddle, aLine, bLine, connected⟩ := joined
    have aY := q1217_half_none_retained_captured lowest sel p retained a aMiddle aLine
    have closed := q1213_actual_Y_component_closed R M.wellFormed.bondOrientation
      (q1213BoundaryLines M sel.boundary) sel.lineSet none sel.zetaU
    have bY := (M.data.incidence.opt1_mem_of_sameBondComponent closed connected).mp aY
    have within := M.data.incidence.opt1_sameBondComponent_restrict closed connected aY bY
    exact ⟨other, Or.inr ⟨a, b, aY, bY, aLine, bLine, within⟩, linked⟩

private theorem original_bottom_nonempty (line : M.data.incidence.Line)
    (hasAtom : ∃ atom, M.data.incidence.AtomOnLine atom line) :
    M.data.incidence.edgeForm (M.wellFormed.lineEndWellFormed.bottomEndOf line).val ≠ .emptyEnd := by
  intro empty
  obtain ⟨atom, onLine⟩ := hasAtom
  have member := (M.data.incidence.mem_atomsOnLine line atom).mpr onLine
  rw [M.data.incidence.atomsOnLine_eq_empty_of_bottom_emptyEnd M.wellFormed.linePathWellFormed line empty] at member
  exact Finset.notMem_empty atom member

/-- The supported nonempty original end is either on p or on a line
connected to p within its actual Y. Its effective partner is a distinct
original bottom end with an OWN pair identity, not an old raw Link. -/
theorem q1217_half_none_effective_link_within_Y (lowest : M.data.layers.bounds.ellLo = 1)
    (sel : q1213OriginalHalfUpper M R gamma K)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    (p : M.data.incidence.Line) (retained : p ∈ q1217HalfNoneRetained sel)
    (initial : M.data.FormsInitialLinkWithin M.wellFormed (R.atomsThinIio sel.zetaU) p) :
    let Y := proposition1213Y R M.wellFormed.bondOrientation (q1213BoundaryLines M sel.boundary)
      sel.lineSet none sel.zetaU
    ∃ first second : M.data.incidence.BottomEnd,
      M.data.incidence.edgeForm first.val ≠ .emptyEnd ∧ second ≠ first ∧
      Sym2.mk first second ∈ initialLinkReplacementBottomPairs M lowest candidate ∧
      (M.data.incidence.lineOfEdge first.val = p ∨
        M.data.incidence.LinesConnectedVia Y p (M.data.incidence.lineOfEdge first.val)) := by
  intro Y
  obtain ⟨line, whereLine, supported⟩ := q1217_half_none_initial_link_within_Y lowest sel p retained initial
  have hasAtom : ∃ atom, M.data.incidence.AtomOnLine atom line := by
    rcases whereLine with same | joined
    · have selected : p ∈ sel.lineSet := by
        unfold q1217HalfNoneRetained at retained
        split_ifs at retained
        · exact retained
        · exact (Finset.mem_sdiff.mp retained).1
      obtain ⟨atom, _, onLine⟩ := (Finset.mem_filter.mp selected).2
      exact ⟨atom, same.symm ▸ onLine⟩
    · obtain ⟨_, atom, _, _, _, onLine, _⟩ := joined
      exact ⟨atom, onLine⟩
  let first := M.wellFormed.lineEndWellFormed.bottomEndOf line
  have firstLine : M.data.incidence.lineOfEdge first.val = line :=
    M.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf line
  obtain ⟨second, distinct, pair⟩ := q1217_effective_original_bottom_partner M lowest candidate first
    (firstLine.symm ▸ supported)
  refine ⟨first, second, original_bottom_nonempty line hasAtom, distinct, pair, ?_⟩
  rw [firstLine]
  exact whereLine

end Boltzmann.HardSphere

module

public import Boltzmann.Molecule.Section14RootSegmentDownBoundary

/-!
# The root ov-segment produces actual degree-three atoms

Every original port on the root segment has, at its own atom, a top port
on that same segment. A bottom port reaches it by the first O-serial step
towards the actual root top. Every such top port becomes fixed in Point 4.
The proved three-or-four degree classification therefore gives degree
three. This is used to rule out full components in Point 5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14RootSegment
open Classical RetainedFixedTopDisintegration
noncomputable section

variable {M : RawIncidence} (root : FixedTopEdge M) (path : M.LinePathWellFormed)

include path

private theorem top_port_fixed (port : M.Port) (top : M.portSide port = .top)
    (same : M.SameMaximalOvSegment root.1.1 (M.portEdge port)) :
    (incidence root).edgeForm ((incidence root).portEdge port) = .nonemptyEnd .fixed := by
  change edgeForm root ((edgeNaming root).symm (edgeNaming root (portTarget root port))) = _
  rw [Equiv.symm_apply_apply]
  unfold portTarget
  split_ifs with split
  · simp only [edgeForm, top]
  · change M.edgeForm (M.portEdge port) = .nonemptyEnd .fixed
    have sameRoot : M.portEdge port = root.1.1 := by
      have isTop : M.IsTopEnd (M.portEdge port) := by
        apply (M.isTopEnd_iff _).mpr
        refine ⟨?_, Or.inr ⟨port, (M.mem_portsOfEdge _ _).mpr rfl, top⟩⟩
        apply (M.mem_endEdges _).mpr
        cases form : M.edgeForm (M.portEdge port) with
        | bond => exact False.elim (split ⟨form, same⟩)
        | emptyEnd => exact Or.inr (Or.inr rfl)
        | nonemptyEnd status => cases status with
          | free => exact Or.inl rfl
          | fixed => exact Or.inr (Or.inl rfl)
      exact (path.lineEnds.existsUnique_topEnd (M.lineOfEdge root.1.1)).unique
        ⟨isTop, (M.lineOfEdge_eq_of_sameMaximalOvSegment same).symm⟩ ⟨root.1.2, rfl⟩
    rw [sameRoot]
    exact (M.mem_fixedEndEdges _).mp root.2

private theorem exists_top_port_on_segment (port : M.Port)
    (same : M.SameMaximalOvSegment root.1.1 (M.portEdge port)) :
    ∃ upper : M.Port, M.portAtom upper = M.portAtom port ∧ M.portSide upper = .top ∧
      M.SameMaximalOvSegment root.1.1 (M.portEdge upper) := by
  cases side : M.portSide port with
  | top => exact ⟨port, rfl, side, same⟩
  | bottom =>
      have nonempty : M.edgeForm root.1.1 ≠ .emptyEnd := by
        rw [(M.mem_fixedEndEdges _).mp root.2]
        intro impossible
        cases impossible
      have different : root.1.1 ≠ M.portEdge port := by
        intro equal
        exact path.not_edgeAtAtomOnSide_bottom_of_topEnd root.1.2 nonempty
          (M.portAtom port) ((M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, side, equal.symm⟩)
      have successor : ∃ upper : M.Edge, M.OSerialNext (M.portEdge port) upper := by
        rcases M.reflTransGen_oSerialNext_total path same with forward | backward
        · rcases forward.cases_head with equal | ⟨next, ⟨atom, _, serial⟩, _⟩
          · exact False.elim (different equal)
          · exact False.elim (path.not_edgeAtAtomOnSide_bottom_of_topEnd root.1.2 nonempty atom serial.1)
        · rcases backward.cases_head with equal | ⟨next, step, _⟩
          · exact False.elim (different equal.symm)
          · exact ⟨next, step⟩
      obtain ⟨edge, atom, kind, serial⟩ := successor
      have atAtom : atom = M.portAtom port := path.eq_atom_of_edgeAtAtomOnSide serial.1
        ((M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, side, rfl⟩)
      obtain ⟨upper, ua, us, ue⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp serial.2.1
      refine ⟨upper, ua.trans atAtom, us, ?_⟩
      rw [ue]
      exact M.sameMaximalOvSegment_trans same
        (M.sameMaximalOvSegment_of_oSerialNext ⟨atom, kind, serial⟩)

/-- Every actual atom touched by the original root ov-segment has degree
three after the specified regularization. This covers both sides of each
split bond and the original root atom. -/
theorem incidence_degree_three_of_port_on_original_root_segment
    (uniqueFixed : ∀ edge : M.Edge, M.edgeForm edge = .nonemptyEnd .fixed → edge = root.1.1)
    (acyclic : M.ParentAcyclic) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (port : M.Port) (same : M.SameMaximalOvSegment root.1.1 (M.portEdge port)) :
    (incidence root).degree (M.portAtom port) = 3 := by
  obtain ⟨upper, ua, us, sameUpper⟩ := exists_top_port_on_segment root path port same
  have fixed := top_port_fixed root path upper us sameUpper
  have member : (incidence root).portEdge upper ∈ (incidence root).fixedEdgesAtAtom (M.portAtom port) :=
    ((incidence root).mem_fixedEdgesAtAtom _ _).mpr
      ⟨((incidence root).mem_edgesAtAtom _ _).mpr ⟨upper, ua, rfl⟩, fixed⟩
  have positive := Finset.card_pos.mpr ⟨_, member⟩
  have partition := (incidence root).degree_add_card_fixedEdgesAtAtom (M.portAtom port)
  have four := (incidence root).card_edgesAtAtom (incidence_linePathWellFormed root path acyclic)
    (incidence_parentAcyclic root acyclic) top bottom (M.portAtom port)
  have alternatives := incidence_degree_three_or_four root path uniqueFixed acyclic top bottom (M.portAtom port)
  omega

end
end Boltzmann.Molecule.Section14RootSegment

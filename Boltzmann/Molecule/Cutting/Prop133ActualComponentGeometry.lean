module

public import Boltzmann.Molecule.Cutting.Prop133ConnectionFreeComponentCount
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoTwoMarks

/-!
# Exact geometry on one actual post-cut component

Restricting a displayed state to one of its actual bond components does
not change a surviving segment or port at any atom of that component.
Consequently degrees, lower MONO, and actual connected paths are retained.
These are the geometric inputs to the component-wise original DOWN run.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Every intact segment through an actual component is contained in it;
restricting the state to that component preserves exactly its intactness. -/
theorem p133_actual_component_segmentIntact
    (path : M.LinePathWellFormed) {S : Finset M.Atom} {a n : M.Atom} {e : M.Edge}
    (member : n ∈ M.proposition1218StageTwoLowerComponent S S a)
    (onSegment : n ∈ M.segmentAtoms e) :
    M.SegmentIntact (M.proposition1218StageTwoLowerComponent S S a) e ↔ M.SegmentIntact S e := by
  classical
  let U : M.proposition1217UD := ⟨S, ∅, S, Finset.empty_union S, by simp⟩
  constructor
  · exact fun intact => intact.mono (p1218_lowerComponent_subset S S a)
  · intro intact k segment
    exact p1218_component_same_intact_segment path (U := U)
      (fun _ _ _ upper => False.elim (Finset.notMem_empty _ upper)) intact member onSegment
      (intact segment) segment

/-- The actual component keeps every port form of the displayed state,
including serial O fixed/free ports. -/
theorem p133_actual_component_portForm
    (path : M.LinePathWellFormed) {S : Finset M.Atom} {a : M.Atom} {p : M.Port}
    (member : M.portAtom p ∈ M.proposition1218StageTwoLowerComponent S S a) :
    M.portForm (M.proposition1218StageTwoLowerComponent S S a) p = M.portForm S p := by
  unfold portForm
  rw [p133_actual_component_segmentIntact path member (M.portAtom_mem_segmentAtoms p)]

/-- Degree is unchanged when an actual component is taken on its own. -/
theorem p133_actual_component_degree
    (path : M.LinePathWellFormed) {S : Finset M.Atom} {a n : M.Atom}
    (member : n ∈ M.proposition1218StageTwoLowerComponent S S a) :
    M.degreeIn (M.proposition1218StageTwoLowerComponent S S a) n = M.degreeIn S n := by
  classical
  have ports : M.nonFixedPortsIn (M.proposition1218StageTwoLowerComponent S S a) n =
      M.nonFixedPortsIn S n := by
    ext p
    rw [M.mem_nonFixedPortsIn, M.mem_nonFixedPortsIn]
    by_cases owner : M.portAtom p = n
    · rw [p133_actual_component_portForm path (owner.symm ▸ member)]
    · simp only [owner, false_and]
  exact congrArg Finset.card ports

/-- Every actual component is connected using bonds still intact after
restricting to the component itself, with all intermediate vertices kept. -/
theorem p133_actual_component_postCut_connected
    (path : M.LinePathWellFormed) {S : Finset M.Atom} {a : M.Atom} (alive : a ∈ S) :
    let C := M.proposition1218StageTwoLowerComponent S S a
    ∀ x y : M.AtomIn C, M.PostCutSameComponentWithin C C x y := by
  intro C x y
  have connected := p1218_lowerComponent_preconnected (S := S) alive x y
  induction connected with
  | rel x y adjacent =>
      obtain ⟨e, intact, via⟩ := adjacent
      have onSegment := (p1218_endpoints_mem_segmentAtoms via).1
      have retained := (p133_actual_component_segmentIntact path x.property onSegment).mpr intact
      exact M.postCutSameComponentWithin_rel _ _ ⟨e, retained, via⟩
  | refl x => exact M.postCutSameComponentWithin_refl _
  | symm _ _ _ ih => exact M.postCutSameComponentWithin_symm ih
  | trans _ _ _ _ _ first last => exact M.postCutSameComponentWithin_trans first last

/-- Lower MONO passes to each actual component through exact port forms. -/
theorem p133_actual_component_noBottom
    (path : M.LinePathWellFormed) {S : Finset M.Atom} (noBottom : M.NoCBottomFixedEndIn S S)
    (a : M.Atom) :
    M.NoCBottomFixedEndIn (M.proposition1218StageTwoLowerComponent S S a)
      (M.proposition1218StageTwoLowerComponent S S a) := by
  intro p member kind side fixed
  rw [p133_actual_component_portForm path member] at fixed
  exact noBottom p (p1218_lowerComponent_subset S S a member) kind side fixed

end Boltzmann.Molecule.RawIncidence

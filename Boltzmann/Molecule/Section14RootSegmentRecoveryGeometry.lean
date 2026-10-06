module

public import Boltzmann.Molecule.Section14RootSegmentTopInput
public import Boltzmann.Molecule.Cutting.SegmentLinear

/-!
# The free copy of every split root bond reaches its actual top

A split bond lies strictly below the original nonempty root in its linear
ov-segment. Its first O successor therefore survives as a serial step from
the new free copy to an actual target top end. That top has the original
root-line projection. This supplies the reverse contact reconstruction in
Section 14.3 Point 4; no arbitrary line or source correspondence is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14RootSegment
open Classical RetainedFixedTopDisintegration
noncomputable section
variable {M : RawIncidence} (root : FixedTopEdge M) (path : M.LinePathWellFormed)

include path

private theorem split_has_oSerial_successor (edge : SplitBond root) :
    ∃ upper : M.Edge, M.OSerialNext edge.val upper := by
  have different : root.1.1 ≠ edge.val := by
    intro equal
    have form := (M.mem_fixedEndEdges root.1.1).mp root.2
    rw [equal, edge.property.1] at form
    cases form
  have rootNonempty : M.edgeForm root.1.1 ≠ .emptyEnd := by
    rw [(M.mem_fixedEndEdges root.1.1).mp root.2]
    intro impossible
    cases impossible
  rcases M.reflTransGen_oSerialNext_total path edge.property.2 with forward | backward
  · rcases forward.cases_head with equal | ⟨next, ⟨atom, _, serial⟩, _⟩
    · exact False.elim (different equal)
    · exact False.elim (path.not_edgeAtAtomOnSide_bottom_of_topEnd
        root.1.2 rootNonempty atom serial.1)
  · rcases backward.cases_head with equal | ⟨next, step, _⟩
    · exact False.elim (different equal.symm)
    · exact ⟨next, step⟩

/-- Each new free bottom copy is O-serial to an actual top end whose old
line is the original root line. This is the concrete geometry needed to
recover equality of the two copies under the actual target contact law. -/
theorem split_bottom_oSerial_top (edge : SplitBond root) :
    ∃ upper : (incidence root).TopEnd,
      (incidence root).OSerialNext (edgeNaming root (.inr (edge, .bottom))) upper.val ∧
        lineOriginal root ((incidence root).lineOfEdge upper.val) = M.lineOfEdge root.1.1 := by
  obtain ⟨upper, atom, kind, serial⟩ := split_has_oSerial_successor root path edge
  obtain ⟨p, pa, ps, pe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp serial.1
  obtain ⟨q, qa, qs, qe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp serial.2.1
  have sameUpper := M.sameMaximalOvSegment_trans edge.property.2
    (M.sameMaximalOvSegment_of_oSerialNext ⟨atom, kind, serial⟩)
  have bottomCopy : (raw root).portEdge p = edgeNaming root (.inr (edge, .bottom)) :=
    (raw_portEdge_named_iff root p _).mpr ((portTarget_split_iff root p edge .bottom).mpr ⟨pe, ps⟩)
  have upperTop : (incidence root).IsTopEnd ((raw root).portEdge q) := by
    by_cases split : SplitAt root upper
    · have copied : (raw root).portEdge q = edgeNaming root (.inr (⟨upper, split⟩, .top)) :=
        (raw_portEdge_named_iff root q _).mpr
          ((portTarget_split_iff root q ⟨upper, split⟩ .top).mpr ⟨qe, qs⟩)
      rw [copied]
      exact split_top_isTopEnd root path ⟨upper, split⟩
    · have unchanged : (raw root).portEdge q = edgeNaming root (.inl ⟨upper, split⟩) :=
        (raw_portEdge_named_iff root q _).mpr
          ((portTarget_unchanged_iff root q ⟨upper, split⟩).mpr qe)
      rw [unchanged]
      apply (unchanged_isTopEnd_iff root ⟨upper, split⟩).mpr
      apply (M.isTopEnd_iff upper).mpr
      refine ⟨?_, Or.inr ⟨q, (M.mem_portsOfEdge upper q).mpr qe, qs⟩⟩
      apply (M.mem_endEdges upper).mpr
      cases form : M.edgeForm upper with
      | bond => exact False.elim (split ⟨form, sameUpper⟩)
      | emptyEnd => exact Or.inr (Or.inr rfl)
      | nonemptyEnd status => cases status with
        | free => exact Or.inl rfl
        | fixed => exact Or.inr (Or.inl rfl)
  refine ⟨⟨(raw root).portEdge q, upperTop⟩, ⟨atom, kind, ?_⟩, ?_⟩
  · rw [← bottomCopy]
    apply ((raw root).toyCutReline_serialAt atom _ _).mpr
    refine ⟨((raw root).edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, pa, ps, rfl⟩,
      ((raw root).edgeAtAtomOnSide_iff _ _ _).mpr ⟨q, qa, qs, rfl⟩, ?_⟩
    rw [raw_lineOfPort, raw_lineOfPort, pe, qe]
    exact serial.2.2
  · change lineOriginal root ((incidence root).lineOfEdge
      (edgeNaming root (portTarget root q))) = _
    rw [lineOriginal_named, originalEdge_portTarget, qe]
    exact (M.lineOfEdge_eq_of_sameMaximalOvSegment sameUpper).symm

end
end Boltzmann.Molecule.Section14RootSegment

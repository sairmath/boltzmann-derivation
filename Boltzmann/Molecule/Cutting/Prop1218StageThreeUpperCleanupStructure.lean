module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoRegionRestoration
public import Boltzmann.Molecule.Cutting.Prop1218StageThreeSelectProper

/-!
# Lower structure from agreement of current segment intactness

If two current states have the same intactness tests on every original
maximal ov-segment meeting a fixed carrier, their port forms and degrees
agree there. The same directed witness ports also identify their current
ov-adjacencies. Consequently ov-properness on that carrier transfers from
the first state to the second.

This is a structural consumer of intactness agreement. The upper cleanup
producer supplies that agreement for its actual final state; no execution,
geometry, canonical partition or fixed-end condition is an input here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- The same intactness tests preserve all carrier port forms, whole-state
degrees and current ov-adjacencies, and transport its previous ov-properness.
The forest carrier is unchanged and each edge of a short path is preserved. -/
theorem p1218_lower_structure_of_intact_iff
    {S T L : Finset M.Atom}
    (agree : ∀ (e : M.Edge) (q : M.Atom), q ∈ L → q ∈ M.segmentAtoms e →
      (M.SegmentIntact T e ↔ M.SegmentIntact S e)) :
    (∀ p : M.Port, M.portAtom p ∈ L → M.portForm T p = M.portForm S p) ∧
    (∀ q ∈ L, M.degreeIn T q = M.degreeIn S q) ∧
    (∀ q ∈ L, ∀ r ∈ L,
      M.proposition1218OvAdjacentIn T q r ↔ M.proposition1218OvAdjacentIn S q r) ∧
    (∀ hbond : M.BondOrientationWellFormed,
      M.proposition1218StageThreeOvProper hbond S L →
      M.proposition1218StageThreeOvProper hbond T L) := by
  have regionAgree : ∀ e, (∃ q ∈ L, q ∈ M.segmentAtoms e) →
      (M.SegmentIntact T e ↔ M.SegmentIntact S e) := by
    intro e meets
    obtain ⟨q, hq, onSegment⟩ := meets
    exact agree e q hq onSegment
  have forms : ∀ p : M.Port, M.portAtom p ∈ L →
      M.portForm T p = M.portForm S p := by
    intro p hp
    exact p1218_region_portForm_eq_of_intact_iff regionAgree hp
  have degrees : ∀ q ∈ L, M.degreeIn T q = M.degreeIn S q := by
    intro q hq
    exact p1218_region_degree_eq_of_intact_iff regionAgree hq
  have parents : ∀ q ∈ L, ∀ r : M.Atom,
      M.OvParentIn T q r ↔ M.OvParentIn S q r := by
    intro q hq r
    constructor
    · rintro ⟨p, atom, side, intact, ne, sees⟩
      exact ⟨p, atom, side,
        (agree (M.portEdge p) (M.portAtom p) (atom.symm ▸ hq)
          (M.portAtom_mem_segmentAtoms p)).mp intact, ne, sees⟩
    · rintro ⟨p, atom, side, intact, ne, sees⟩
      exact ⟨p, atom, side,
        (agree (M.portEdge p) (M.portAtom p) (atom.symm ▸ hq)
          (M.portAtom_mem_segmentAtoms p)).mpr intact, ne, sees⟩
  have adjacent : ∀ q ∈ L, ∀ r ∈ L,
      M.proposition1218OvAdjacentIn T q r ↔ M.proposition1218OvAdjacentIn S q r := by
    intro q hq r hr
    exact or_congr (parents q hq r) (parents r hr q)
  refine ⟨forms, degrees, adjacent, ?_⟩
  intro hbond proper
  refine ⟨proper.1, ?_, ?_⟩
  · intro q hq
    rw [degrees q hq]
    exact proper.2.1 q hq
  · intro q hq r hr qThree rThree near
    have oldNear : M.proposition1218StageThreeSelectNear S L q r := by
      rcases near with equal | edge | ⟨m, hm, first, second⟩
      · exact Or.inl equal
      · exact Or.inr (Or.inl ((adjacent q hq r hr).mp edge))
      · exact Or.inr (Or.inr ⟨m, hm, (adjacent q hq m hm).mp first,
          (adjacent m hm r hr).mp second⟩)
    exact proper.2.2 q hq r hr ((degrees q hq).symm.trans qThree)
      ((degrees r hr).symm.trans rThree) oldNear

end Boltzmann.Molecule.RawIncidence

module

public import Boltzmann.Molecule.Cutting.Prop132CrowdedSegmentLabels

/-!
# Proposition 13.2: L1 is exactly the broken original crossing family

The crossing labels touched by a lower cut are precisely the previously
intact upper-crossing labels which are non-intact in the actual remainder.
This identifies the L1 used for the previous two-per-cut bound with the
paper's broken family, without an assumed label/operation correspondence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

/-- For an original upper-crossing segment, a cut touches its canonical
label exactly when the segment is broken in the literal retained state. -/
theorem p132_crossing_segment_broken_iff
    (U : M.proposition1217UD) (B : Finset M.Atom) (e : M.Edge)
    (intact : M.SegmentIntact U.state e)
    (upper : ∃ u ∈ U.upper, u ∈ M.segmentAtoms e) :
    M.maximalOvSegmentOf e ∈ M.proposition1218StageThreeUpperCrossingSegments U B ↔
      ¬ M.SegmentIntact (U.state \ B) e := by
  classical
  constructor
  · intro member after
    obtain ⟨f, hf, label⟩ := Finset.mem_image.mp member
    obtain ⟨_, _, b, cut, bSegment, _⟩ := Finset.mem_filter.mp hf
    have same := (p1218_boundary_segmentOf_eq f e).mp label
    have onE : b ∈ M.segmentAtoms e := M.segmentAtoms_congr same ▸ bSegment
    exact (Finset.mem_sdiff.mp (after onE)).2 cut
  · intro broken
    by_contra absent
    apply broken
    intro b onE
    refine Finset.mem_sdiff.mpr ⟨intact onE, ?_⟩
    intro cut
    exact absent (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, intact, b, cut, onE, upper⟩, rfl⟩)

/-- The touched crossing labels are exactly the broken labels of any
original crossing family containing the cut atoms. M1 may therefore be
included in that family without changing the broken-label identification. -/
theorem p132_broken_crossing_family_eq
    (U : M.proposition1217UD) (original B : Finset M.Atom) (inside : B ⊆ original) :
    M.proposition1218StageThreeUpperCrossingSegments U B =
      (M.proposition1218StageThreeUpperCrossingSegments U original).filter
        (fun segment => ¬ ∃ e : M.Edge, M.maximalOvSegmentOf e = segment ∧
          M.SegmentIntact (U.state \ B) e) := by
  classical
  ext segment
  constructor
  · intro member
    obtain ⟨e, he, label⟩ := Finset.mem_image.mp member
    obtain ⟨_, intact, b, cut, bSegment, upper⟩ := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, intact, b, inside cut, bSegment, upper⟩, label⟩, ?_⟩
    rintro ⟨f, fLabel, after⟩
    have same := (p1218_boundary_segmentOf_eq e f).mp (label.trans fLabel.symm)
    have onF : b ∈ M.segmentAtoms f := M.segmentAtoms_congr same ▸ bSegment
    exact (Finset.mem_sdiff.mp (after onF)).2 cut
  · intro member
    obtain ⟨originalMember, broken⟩ := Finset.mem_filter.mp member
    obtain ⟨e, he, label⟩ := Finset.mem_image.mp originalMember
    obtain ⟨_, intact, _, _, _, upper⟩ := Finset.mem_filter.mp he
    have notIntact : ¬ M.SegmentIntact (U.state \ B) e := fun after => broken ⟨e, label, after⟩
    exact label ▸ (p132_crossing_segment_broken_iff U B e intact upper).mpr notIntact

/-- The actual crowded trace produces precisely this broken family in
its own terminal state, keeping all original maximal-segment identities. -/
theorem proposition132CrowdedTrace.broken_crossing_family
    {U : M.proposition1217UD} {T : Finset M.Atom} {A : ℝ}
    {actions : List (M.Edge × M.Atom)}
    (trace : M.proposition132CrowdedTrace (M.proposition132LowerTwoConnections U) A U.state actions T) :
    M.proposition1218StageThreeUpperCrossingSegments U (actions.map Prod.snd).toFinset =
      (M.proposition1218StageThreeUpperCrossingSegments U (M.proposition132LowerTwoConnections U)).filter
        (fun segment => ¬ ∃ e : M.Edge, M.maximalOvSegmentOf e = segment ∧ M.SegmentIntact T e) := by
  rw [trace.remaining_eq]
  exact p132_broken_crossing_family_eq U _ _ trace.cuts_subset.1

end Boltzmann.Molecule.RawIncidence

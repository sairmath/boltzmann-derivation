module

public import Boltzmann.Molecule.Cutting.Prop132ActualCrossingDegree
public import Boltzmann.Molecule.Cutting.Prop132LowerPairTrigger

/-!
# The original 2CONNUP pair charge on the same actual phase

A crossing containing an original M1 atom, or an original M2 atom whose
other segment is already broken, forces 33A at its actual upper cutting
step unless that step produces Four. Both selected degrees and all local
geometry are derived from the same canonical input and literal trace.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The pair trigger in Proposition 13.2, Part 1, for every recorded step
of the actual original phase. A qualifying intact segment at its selected
upper atom produces either the counted Four exception or an actual 33A
piece; no chosen-degree, pair-output or charging certificate is assumed. -/
theorem p132_actual_phase_pair_charge
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {source base : M.proposition1217UD}
    (canonical : M.proposition1217IsCanonicalUD hbond base)
    (sourceState : base.state ⊆ source.state)
    (sourceUpper : base.upper ⊆ source.upper)
    (sourceLower : base.lower = source.lower ∩ base.state)
    {n : M.Atom} (anchor : n ∈ base.upper)
    (choice : if (M.proposition132UpperCandidates base).Nonempty
      then M.IsLowestIn (M.proposition132UpperCandidates base) n else M.IsLowestIn base.upper n)
    {T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition132UpperFocusTrace source (M.proposition132UpperFocus base n) base.state steps T) :
    ∀ sa ∈ steps, ∃ (V : M.proposition1217UD) (m : M.Atom),
      V.state = sa.1 ∧ V.state ⊆ base.state ∧
      V.upper = base.upper ∩ V.state ∧ V.lower = source.lower ∩ V.state ∧
      m ∈ V.upper ∧ M.proposition132UpperCut source V.state m sa.2 ∧
      ∀ e : M.Edge, M.SegmentIntact V.state e → m ∈ M.segmentAtoms e →
        ((∃ k ∈ M.proposition132LowerOneConnections source, k ∈ M.segmentAtoms e) ∨
          (∃ k ∈ M.proposition132LowerTwoConnections source, k ∈ M.segmentAtoms e ∧
            ∃ f : M.Edge, k ∈ M.segmentAtoms f ∧ ¬ M.SegmentIntact V.state f)) →
        M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2 := by
  classical
  intro sa member
  obtain ⟨V, m, state, subset, upper, lower, mUpper, cut, noReverse, noBottom, degrees⟩ :=
    p132_actual_phase_crossing_degree path acyclic regular noTwo top bottom
      canonical sourceUpper sourceLower anchor choice trace sa member
  have vLower : V.lower = source.lower ∩ V.state := by
    rw [lower, sourceLower, Finset.inter_assoc, Finset.inter_eq_right.mpr subset]
  refine ⟨V, m, state, subset, upper, vLower, mUpper, cut, ?_⟩
  intro e intact mSegment qualifying
  have candidate : ∃ k ∈ M.proposition132Connections source,
      k ∈ M.segmentAtoms e ∧ M.degreeIn V.state k = 3 := by
    rcases qualifying with one | two
    · obtain ⟨k, original, onSegment⟩ := one
      exact ⟨k, Finset.mem_union_left _ original, onSegment,
        p132_lower_one_crossing_degree_three path acyclic regular top bottom
          (subset.trans sourceState) vLower noReverse noBottom original mUpper intact onSegment mSegment⟩
    · obtain ⟨k, original, onSegment, f, onBroken, broken⟩ := two
      have connection : k ∈ M.proposition132Connections source := Finset.mem_union_right _ original
      have kLower := p132_connection_lower_of_retained vLower
        (Finset.mem_inter.mpr ⟨connection, intact onSegment⟩)
      exact ⟨k, connection, onSegment,
        p132_lower_broken_crossing_degree_three path acyclic regular top bottom
          noReverse noBottom kLower mUpper broken onBroken intact onSegment mSegment⟩
  obtain ⟨k, connection, kSegment, kThree⟩ := candidate
  have kLower := p132_connection_lower_of_retained vLower
    (Finset.mem_inter.mpr ⟨connection, intact kSegment⟩)
  have mLower := degrees k kLower e intact mSegment kSegment
  by_cases four : M.degreeIn V.state m = 4
  · left
    rw [← state]
    generalize pieceEq : sa.2 = piece at cut ⊢
    cases cut with
    | single _ =>
        refine ⟨m, rfl, ?_⟩
        rw [M.pieceDegree_eq_degreeIn path regular (Finset.mem_singleton_self m)]
        exact four
    | pair three _ _ _ => omega
  · right
    rw [← state]
    have total := M.degreeIn_add_card_fixedPortsIn top bottom V.state m
    have mThree : M.degreeIn V.state m = 3 := by omega
    exact p132_upper_cut_pair_of_lower_three_crossing path acyclic regular noTwo
      vLower noReverse noBottom mUpper mThree connection kThree intact mSegment kSegment cut

end Boltzmann.Molecule.RawIncidence

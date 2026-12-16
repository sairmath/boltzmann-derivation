module

public import Boltzmann.Molecule.Cutting.Prop132CrowdedSegments
public import Boltzmann.Molecule.Cutting.Prop1218StageThreeSelectCharge

/-!
# Proposition 13.2: actual selected and broken maximal-segment labels

Each segment selected by crowded preprocessing is selected only once,
because its chosen atom is absent from every later state. A segment with
two original lower M2 atoms necessarily meets upper, even in the presence
of O-atoms. Thus the actual L0 lies in the actual L1 of broken upper-crossing
segments, and the proved top-port charge gives |L1| <= 2*|L0|.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Every recorded choice keeps its selecting data in the starting state. -/
theorem proposition132CrowdedTrace.action_data
    {seeds S T : Finset M.Atom} {A : ℝ} {actions : List (M.Edge × M.Atom)}
    (trace : M.proposition132CrowdedTrace seeds A S actions T) :
    ∀ action ∈ actions, M.SegmentIntact S action.1 ∧
      A ≤ ((seeds ∩ M.segmentAtoms action.1).card : ℝ) ∧
      action.2 ∈ seeds ∧ action.2 ∈ M.segmentAtoms action.1 := by
  induction trace with
  | nil => simp
  | @cut S T tail e n intact crowded selected onSegment rest ih =>
      intro action member
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨intact, crowded, selected, onSegment⟩
      · have data := ih action member
        exact ⟨data.1.mono Finset.sdiff_subset, data.2⟩

/-- The list L0 records each original maximal-segment identity at most once. -/
theorem proposition132CrowdedTrace.segment_labels_nodup
    {seeds S T : Finset M.Atom} {A : ℝ} {actions : List (M.Edge × M.Atom)}
    (trace : M.proposition132CrowdedTrace seeds A S actions T) :
    (actions.map (fun action => M.maximalOvSegmentOf action.1)).Nodup := by
  classical
  induction trace with
  | nil => simp
  | @cut S T tail e n intact crowded selected onSegment rest ih =>
      refine List.nodup_cons.mpr ⟨?_, ih⟩
      intro member
      obtain ⟨action, inTail, equal⟩ := List.mem_map.mp member
      have same := (p1218_boundary_segmentOf_eq action.1 e).mp equal
      have onLater : n ∈ M.segmentAtoms action.1 := (M.segmentAtoms_congr same).symm ▸ onSegment
      have survived := (rest.action_data action inTail).1 onLater
      exact (Finset.mem_sdiff.mp survived).2 (Finset.mem_singleton_self n)

private theorem segment_crosses_upper_of_parent
    (path : M.LinePathWellFormed) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {e : M.Edge} {n m : M.Atom}
    (seed : M.proposition132LowerTwoConnection U m)
    (nSegment : n ∈ M.segmentAtoms e) (mSegment : m ∈ M.segmentAtoms e)
    (different : n ≠ m) (parent : M.OvParentIn U.state n m) :
    ∃ u ∈ U.upper, u ∈ M.segmentAtoms e := by
  obtain ⟨p, owner, side, _, _, sees⟩ := parent
  obtain ⟨q, qOwner, qSide, pq, _⟩ := M.exists_top_port_of_seesAtom_bottom side sees
  have ep := noTwo n m different e (M.portEdge p) nSegment mSegment
    (owner ▸ M.portAtom_mem_segmentAtoms p) (M.mem_segmentAtoms_of_seesAtom sees)
  obtain ⟨_, u, upper, uSeen⟩ := p132_lowerTwoConnection_every_top path noTwo top noReverse seed
    ((M.mem_topPortsAt m q).mpr ⟨qOwner, qSide⟩)
  exact ⟨u, upper, (M.segmentAtoms_congr (ep.trans pq)).symm ▸ M.mem_segmentAtoms_of_seesAtom uSeen⟩

/-- A maximal segment containing two original lower two-connections belongs
to the upper-crossing family used in the proof of Proposition13.2. -/
theorem p132_crowded_segment_crosses_upper
    (path : M.LinePathWellFormed) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {e : M.Edge} (intact : M.SegmentIntact U.state e)
    (crowded : 2 ≤ ((M.proposition132LowerTwoConnections U ∩ M.segmentAtoms e).card : ℝ)) :
    ∃ u ∈ U.upper, u ∈ M.segmentAtoms e := by
  classical
  have count : 1 < (M.proposition132LowerTwoConnections U ∩ M.segmentAtoms e).card := by
    have two : 2 ≤ (M.proposition132LowerTwoConnections U ∩ M.segmentAtoms e).card := by exact_mod_cast crowded
    omega
  obtain ⟨n, hn, m, hm, different⟩ := Finset.one_lt_card.mp count
  obtain ⟨nSeed, nSegment⟩ := Finset.mem_inter.mp hn
  obtain ⟨mSeed, mSegment⟩ := Finset.mem_inter.mp hm
  rcases M.ovParentIn_or_of_common_segment path intact nSegment mSegment different with parent | parent
  · exact segment_crosses_upper_of_parent path noTwo top noReverse
      ((p132_mem_lowerTwoConnections U m).mp mSeed) nSegment mSegment different parent
  · exact segment_crosses_upper_of_parent path noTwo top noReverse
      ((p132_mem_lowerTwoConnections U n).mp nSeed) mSegment nSegment different.symm parent

/-- L0 and L1 are taken from the same actual choices. L0 has exactly one
class per cut and is included in L1; the latter has at most two classes per
cut. These are literal original maximal-segment counts, not edge counts. -/
theorem p132_crowded_selected_broken_labels
    (path : M.LinePathWellFormed) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {T : Finset M.Atom} {A : ℝ} (threshold : 2 ≤ A) {actions : List (M.Edge × M.Atom)}
    (trace : M.proposition132CrowdedTrace (M.proposition132LowerTwoConnections U) A U.state actions T) :
    let L0 := (actions.map (fun action => M.maximalOvSegmentOf action.1)).toFinset
    let L1 := M.proposition1218StageThreeUpperCrossingSegments U (actions.map Prod.snd).toFinset
    L0.card = actions.length ∧ L0 ⊆ L1 ∧ L1.card ≤ 2 * L0.card := by
  classical
  intro L0 L1
  have count : L0.card = actions.length := by
    rw [List.toFinset_card_of_nodup trace.segment_labels_nodup, List.length_map]
  refine ⟨count, ?_, ?_⟩
  · intro label member
    obtain ⟨action, inActions, equal⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
    obtain ⟨intact, crowded, selected, onSegment⟩ := trace.action_data action inActions
    obtain ⟨u, upper, uSegment⟩ :=
      p132_crowded_segment_crosses_upper path noTwo top noReverse intact (threshold.trans crowded)
    exact Finset.mem_image.mpr ⟨action.1, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, intact, action.2,
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨action, inActions, rfl⟩), onSegment,
        u, upper, uSegment⟩, equal⟩
  · have bound := p1218_upperCrossingSegments_card_le path noTwo top noReverse
      (trace.cuts_subset.1.trans (p132_lowerTwoConnections_subset U))
    rw [List.toFinset_card_of_nodup trace.nodup, List.length_map] at bound
    simpa only [count] using bound

end Boltzmann.Molecule.RawIncidence

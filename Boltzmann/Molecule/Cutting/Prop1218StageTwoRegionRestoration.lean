module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoRegionFirstTouch

/-!
# Restoring atoms outside the original region

The restored state retains the original exterior and the actual surviving
part of A. It is an auxiliary atom set, not another execution or a claim of
canonicality. At every literal prefix of the original region Run, a segment
meeting A is intact in this set exactly when it is intact in the actual
whole state. Indeed, its first actual touch also removes an A atom on that
segment, which restoration cannot bring back.

The resulting port and degree identities also hold after deleting the same
additional set from both states. This permits reading an actual pair's
single-atom refinement without constructing a replacement piece or Run.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Restore the original exterior while retaining precisely the actual
survivors in the fixed original region. -/
noncomputable def proposition1218StageTwoRestoredState (M : RawIncidence)
    (S A T : Finset M.Atom) : Finset M.Atom :=
  (S \ A) ∪ (A ∩ T)

/-- At entry, restoring the exterior changes no atom. -/
theorem p1218_restoredState_start (S A : Finset M.Atom) :
    M.proposition1218StageTwoRestoredState S A S = S := by
  ext a
  simp only [proposition1218StageTwoRestoredState, Finset.mem_union,
    Finset.mem_sdiff, Finset.mem_inter]
  tauto

/-- Restoration stays inside the original state when the actual state does. -/
theorem p1218_restoredState_subset (S A T : Finset M.Atom) (subset : T ⊆ S) :
    M.proposition1218StageTwoRestoredState S A T ⊆ S := by
  intro a member
  rcases Finset.mem_union.mp member with outside | inside
  · exact (Finset.mem_sdiff.mp outside).1
  · exact subset (Finset.mem_inter.mp inside).2

/-- Every actual survivor is present in the restored state. -/
theorem p1218_subset_restoredState (S A T : Finset M.Atom) (subset : T ⊆ S) :
    T ⊆ M.proposition1218StageTwoRestoredState S A T := by
  intro a member
  by_cases selected : a ∈ A
  · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨selected, member⟩)
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨subset member, selected⟩)

/-- An A atom is restored exactly when it actually survives. -/
theorem p1218_mem_restoredState_of_mem_region (S A T : Finset M.Atom)
    {a : M.Atom} (ha : a ∈ A) :
    a ∈ M.proposition1218StageTwoRestoredState S A T ↔ a ∈ T := by
  simp only [proposition1218StageTwoRestoredState, Finset.mem_union,
    Finset.mem_sdiff, Finset.mem_inter, ha, not_true_eq_false, and_false,
    true_and, false_or]

/-- Only the part of an actual cut lying in A is removed from the restored
state. Atoms cut outside A are retained by its definition. -/
theorem p1218_restoredState_sdiff (S A T B : Finset M.Atom) :
    M.proposition1218StageTwoRestoredState S A (T \ B) =
      M.proposition1218StageTwoRestoredState S A T \ (B ∩ A) := by
  ext a
  simp only [proposition1218StageTwoRestoredState, Finset.mem_union,
    Finset.mem_sdiff, Finset.mem_inter]
  tauto

/-- Once A is exhausted, its restored state is the original exterior. -/
theorem p1218_restoredState_terminal (S A T : Finset M.Atom)
    (empty : A ∩ T = ∅) :
    M.proposition1218StageTwoRestoredState S A T = S \ A := by
  simp only [proposition1218StageTwoRestoredState, empty, Finset.union_empty]

/-- Port decorations agree wherever the corresponding segment intactness
tests agree. The states need not carry any common execution invariant. -/
theorem p1218_region_portForm_eq_of_intact_iff
    {A T V : Finset M.Atom}
    (agree : ∀ e, (∃ a ∈ A, a ∈ M.segmentAtoms e) →
      (M.SegmentIntact T e ↔ M.SegmentIntact V e))
    {p : M.Port} (member : M.portAtom p ∈ A) :
    M.portForm T p = M.portForm V p := by
  have same := agree (M.portEdge p) ⟨M.portAtom p, member, M.portAtom_mem_segmentAtoms p⟩
  by_cases intact : M.SegmentIntact T (M.portEdge p)
  · exact (M.portForm_of_intact intact).trans (M.portForm_of_intact (same.mp intact)).symm
  · exact M.portForm_eq_of_both_broken intact (fun kept => intact (same.mpr kept))

/-- Deleting the same set from both states preserves their segment
intactness agreement on every segment meeting A. -/
theorem p1218_region_intact_iff_sdiff {A T V : Finset M.Atom}
    (agree : ∀ e, (∃ a ∈ A, a ∈ M.segmentAtoms e) →
      (M.SegmentIntact T e ↔ M.SegmentIntact V e)) (B : Finset M.Atom)
    {e : M.Edge} (meets : ∃ a ∈ A, a ∈ M.segmentAtoms e) :
    M.SegmentIntact (T \ B) e ↔ M.SegmentIntact (V \ B) e := by
  constructor
  · intro intact a member
    exact Finset.mem_sdiff.mpr
      ⟨(agree e meets).mp (intact.mono Finset.sdiff_subset) member,
        (Finset.mem_sdiff.mp (intact member)).2⟩
  · intro intact a member
    exact Finset.mem_sdiff.mpr
      ⟨(agree e meets).mpr (intact.mono Finset.sdiff_subset) member,
        (Finset.mem_sdiff.mp (intact member)).2⟩

/-- The same intactness tests give the same whole-state degree at each A atom. -/
theorem p1218_region_degree_eq_of_intact_iff {A T V : Finset M.Atom}
    (agree : ∀ e, (∃ a ∈ A, a ∈ M.segmentAtoms e) →
      (M.SegmentIntact T e ↔ M.SegmentIntact V e))
    {a : M.Atom} (ha : a ∈ A) : M.degreeIn T a = M.degreeIn V a := by
  classical
  unfold degreeIn nonFixedPortsIn
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro p member
  have atom := (M.mem_portsAtAtom a p).mp member
  have selected : M.portAtom p ∈ A := by rw [atom]; exact ha
  rw [p1218_region_portForm_eq_of_intact_iff agree selected]

/-- Actual and restored whole-state degrees agree on A. -/
theorem p1218_region_restored_degree (S A T : Finset M.Atom)
    (agree : ∀ e, (∃ a ∈ A, a ∈ M.segmentAtoms e) →
      (M.SegmentIntact T e ↔
        M.SegmentIntact (M.proposition1218StageTwoRestoredState S A T) e))
    {a : M.Atom} (ha : a ∈ A) :
    M.degreeIn T a = M.degreeIn (M.proposition1218StageTwoRestoredState S A T) a :=
  p1218_region_degree_eq_of_intact_iff agree ha

/-- A virtual additional deletion is made on both sides before comparing
degrees. No legality or shape of a restored cutting is assumed. -/
theorem p1218_region_restored_sdiff_degree (S A T : Finset M.Atom)
    (agree : ∀ e, (∃ a ∈ A, a ∈ M.segmentAtoms e) →
      (M.SegmentIntact T e ↔
        M.SegmentIntact (M.proposition1218StageTwoRestoredState S A T) e))
    (B : Finset M.Atom) {a : M.Atom} (ha : a ∈ A) :
    M.degreeIn (T \ B) a =
      M.degreeIn (M.proposition1218StageTwoRestoredState S A T \ B) a :=
  p1218_region_degree_eq_of_intact_iff
    (fun _ meets => p1218_region_intact_iff_sdiff agree B meets) ha

/-- The pre-state of a displayed record is exactly what its preceding
literal chain leaves. This identity constructs no new Run. -/
theorem p1218_chain_record_state
    (before after : List (Finset M.Atom × Finset M.Atom))
    (sa : Finset M.Atom × Finset M.Atom) (start : Finset M.Atom)
    (chain : (before ++ sa :: after).IsChain fun s t => t.1 = s.1 \ s.2)
    (head : ∀ sb ∈ (before ++ sa :: after).head?, sb.1 = start) :
    sa.1 = M.proposition1217Remaining start before := by
  induction before generalizing start with
  | nil => exact head sa (by simp)
  | cons sb rest ih =>
      have state : sb.1 = start := head sb (by simp)
      obtain ⟨link, tailChain⟩ := List.isChain_cons.mp chain
      have tailHead : ∀ sc ∈ (rest ++ sa :: after).head?, sc.1 = start \ sb.2 := by
        intro sc member
        exact (link sc member).trans (congrArg (fun X => X \ sb.2) state)
      exact ih (start \ sb.2) tailChain tailHead

/-- A literal record of an original Run has its own actual prefix state. -/
theorem p1218_run_record_state (R : M.proposition1217Run)
    {before after : List (Finset M.Atom × Finset M.Atom)}
    {sa : Finset M.Atom × Finset M.Atom}
    (pieces : R.steps = before ++ sa :: after) :
    sa.1 = M.proposition1217Remaining R.start before :=
  p1218_chain_record_state before after sa R.start (pieces ▸ R.chain) (pieces ▸ R.head)

/-- Restoring the original exterior changes no intactness test of a segment
meeting A at any literal prefix of the supplied region Run. -/
theorem p1218_region_prefix_restored_intact
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (hnoTwo : M.NoTwoOvSegments) (hbond : M.BondOrientationWellFormed)
    {U : M.proposition1217UD} {A : Finset M.Atom}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (hA : A ⊆ U.lower)
    (connected : ∀ x y : M.AtomIn A,
      M.proposition1218SameOvComponentWithin U.state A x y)
    (ready : ∀ a ∈ U.lower, M.degreeIn U.state a ≠ 2)
    (R : M.proposition1217Run) (start : R.start = U.state)
    (actions : ∀ sa ∈ R.steps,
      M.proposition1218StageTwoRegionAction U.lower A sa.1 sa.2)
    {before after : List (Finset M.Atom × Finset M.Atom)}
    (pieces : R.steps = before ++ after) {e : M.Edge}
    (meets : ∃ a ∈ A, a ∈ M.segmentAtoms e) :
    M.SegmentIntact (M.proposition1217Remaining R.start before) e ↔
      M.SegmentIntact (M.proposition1218StageTwoRestoredState U.state A
        (M.proposition1217Remaining R.start before)) e := by
  have subset : M.proposition1217Remaining R.start before ⊆ U.state := by
    rw [start]
    exact p1218_remaining_subset _ _
  constructor
  · intro intact
    exact intact.mono (p1218_subset_restoredState _ _ _ subset)
  · intro restored
    by_contra broken
    have oldIntact : M.SegmentIntact U.state e :=
      restored.mono (p1218_restoredState_subset _ _ _ subset)
    obtain ⟨b, onSegment, missing⟩ := M.exists_removed_atom_of_not_segmentIntact broken
    have hit : (M.segmentAtoms e ∩
        (R.start \ M.proposition1217Remaining R.start before)).Nonempty := by
      exact ⟨b, Finset.mem_inter.mpr ⟨onSegment,
        Finset.mem_sdiff.mpr ⟨start.symm ▸ oldIntact onSegment, missing⟩⟩⟩
    have beforeChain := (pieces ▸ R.chain).left_of_append
    have beforeHead : ∀ sb ∈ before.head?, sb.1 = R.start := by
      intro sb member
      apply R.head sb
      rw [pieces]
      cases before with
      | nil => simp at member
      | cons x xs => simpa only [List.cons_append, List.head?_cons] using member
    obtain ⟨prior, sa, later, split, touch, untouched, state, keep⟩ :=
      p1218_firstTouch_of_chain (M.segmentAtoms e) before R.start beforeChain beforeHead hit
    have intact : M.SegmentIntact sa.1 e := by
      intro a member
      exact keep (Finset.mem_inter.mpr ⟨member, start.symm ▸ oldIntact member⟩)
    have fullPieces : R.steps = prior ++ sa :: (later ++ after) := by
      rw [pieces, split]
      simp only [List.append_assoc, List.cons_append]
    obtain ⟨a, touched⟩ := p1218_region_firstTouch_meets_region
      hpath hreg hnoTwo hbond forest hno hA connected ready oldIntact meets
      R start actions fullPieces untouched state intact touch
    obtain ⟨cutAndRegion, segment⟩ := Finset.mem_inter.mp touched
    obtain ⟨cut, selected⟩ := Finset.mem_inter.mp cutAndRegion
    have alive : a ∈ M.proposition1217Remaining R.start before :=
      (p1218_mem_restoredState_of_mem_region _ _ _ selected).mp (restored segment)
    have afterCut : M.proposition1217Remaining R.start before ⊆ sa.1 \ sa.2 := by
      rw [split, proposition1217_remaining_append]
      change M.proposition1217Remaining
        (M.proposition1217Remaining R.start prior \ sa.2) later ⊆ _
      rw [← state]
      exact p1218_remaining_subset _ _
    exact (Finset.mem_sdiff.mp (afterCut alive)).2 cut

/-- Each recorded actual whole state has the same intactness tests on A
as its restored state. The pre-state is identified through the original
Run's literal prefix, not reconstructed by another execution. -/
theorem p1218_region_record_restored_intact
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (hnoTwo : M.NoTwoOvSegments) (hbond : M.BondOrientationWellFormed)
    {U : M.proposition1217UD} {A : Finset M.Atom}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (hA : A ⊆ U.lower)
    (connected : ∀ x y : M.AtomIn A,
      M.proposition1218SameOvComponentWithin U.state A x y)
    (ready : ∀ a ∈ U.lower, M.degreeIn U.state a ≠ 2)
    (R : M.proposition1217Run) (start : R.start = U.state)
    (actions : ∀ sa ∈ R.steps,
      M.proposition1218StageTwoRegionAction U.lower A sa.1 sa.2)
    {sa : Finset M.Atom × Finset M.Atom} (member : sa ∈ R.steps)
    {e : M.Edge} (meets : ∃ a ∈ A, a ∈ M.segmentAtoms e) :
    M.SegmentIntact sa.1 e ↔
      M.SegmentIntact (M.proposition1218StageTwoRestoredState U.state A sa.1) e := by
  obtain ⟨before, after, pieces⟩ := List.mem_iff_append.mp member
  have state := p1218_run_record_state R pieces
  rw [state]
  exact p1218_region_prefix_restored_intact hpath hreg hnoTwo hbond forest hno hA
    connected ready R start actions pieces meets

end Boltzmann.Molecule.RawIncidence

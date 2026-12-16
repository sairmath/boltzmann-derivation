module

public import Boltzmann.Molecule.Cutting.Prop132TwoConnections

/-!
# Definition 13.1(1): actual finite crowded-segment preprocessing

The original lower M2 selection stays fixed. At each step an intact maximal
ov-segment with at least A selected atoms supplies a selected singleton to
cut. The relation records that segment, that atom and the actual successive
states. Cardinal descent constructs a terminal trace; no terminal bound is
an input. The real threshold permits the paper's exact A = 32*upsilon^(-2).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Literal crowded-segment singleton steps with the initial M2 fixed. -/
inductive proposition132CrowdedTrace (M : RawIncidence) (seeds : Finset M.Atom) (A : ℝ) :
    Finset M.Atom → List (M.Edge × M.Atom) → Finset M.Atom → Prop
  | nil (S : Finset M.Atom) : proposition132CrowdedTrace M seeds A S [] S
  | cut {S T : Finset M.Atom} {tail : List (M.Edge × M.Atom)}
      (e : M.Edge) (n : M.Atom)
      (intact : M.SegmentIntact S e)
      (crowded : A ≤ ((seeds ∩ M.segmentAtoms e).card : ℝ))
      (selected : n ∈ seeds) (onSegment : n ∈ M.segmentAtoms e)
      (rest : proposition132CrowdedTrace M seeds A (S \ {n}) tail T) :
      proposition132CrowdedTrace M seeds A S ((e, n) :: tail) T

/-- Every recorded cut belongs to the original selection and its initial
current state; membership is derived from the intact segment at that cut. -/
theorem proposition132CrowdedTrace.cuts_subset
    {seeds S T : Finset M.Atom} {A : ℝ} {actions : List (M.Edge × M.Atom)}
    (trace : M.proposition132CrowdedTrace seeds A S actions T) :
    (actions.map Prod.snd).toFinset ⊆ seeds ∧ (actions.map Prod.snd).toFinset ⊆ S := by
  classical
  induction trace with
  | nil => simp
  | @cut S T tail e n intact _ selected onSegment rest ih =>
      simp only [List.map_cons, List.toFinset_cons]
      exact ⟨Finset.insert_subset_iff.mpr ⟨selected, ih.1⟩,
        Finset.insert_subset_iff.mpr ⟨intact onSegment,
          fun a ha => (Finset.mem_sdiff.mp (ih.2 ha)).1⟩⟩

/-- The endpoint is exactly the start minus the recorded atom identities. -/
theorem proposition132CrowdedTrace.remaining_eq
    {seeds S T : Finset M.Atom} {A : ℝ} {actions : List (M.Edge × M.Atom)}
    (trace : M.proposition132CrowdedTrace seeds A S actions T) :
    T = S \ (actions.map Prod.snd).toFinset := by
  classical
  induction trace with
  | nil => simp
  | @cut S T tail e n _ _ _ _ rest ih =>
      rw [ih]
      ext a
      simp only [Finset.mem_sdiff, List.map_cons, List.toFinset_cons,
        Finset.mem_insert, Finset.mem_singleton]
      tauto

/-- A cut atom never occurs again in the same actual trace. -/
theorem proposition132CrowdedTrace.nodup
    {seeds S T : Finset M.Atom} {A : ℝ} {actions : List (M.Edge × M.Atom)}
    (trace : M.proposition132CrowdedTrace seeds A S actions T) :
    (actions.map Prod.snd).Nodup := by
  classical
  induction trace with
  | nil => simp
  | @cut S T tail e n _ _ _ _ rest ih =>
      refine List.nodup_cons.mpr ⟨?_, ih⟩
      intro member
      have survived := rest.cuts_subset.2 (List.mem_toFinset.mpr member)
      exact (Finset.mem_sdiff.mp survived).2 (Finset.mem_singleton_self n)

/-- The number of actual singleton operations cannot exceed the initial
selection size. The sharper forest charge is a separate obligation. -/
theorem proposition132CrowdedTrace.length_le
    {seeds S T : Finset M.Atom} {A : ℝ} {actions : List (M.Edge × M.Atom)}
    (trace : M.proposition132CrowdedTrace seeds A S actions T) :
    actions.length ≤ seeds.card := by
  have bound := Finset.card_le_card trace.cuts_subset.1
  rwa [List.toFinset_card_of_nodup trace.nodup, List.length_map] at bound

/-- Repeatedly perform exactly the source crowded-segment operation.
Positive A guarantees a selectable atom; deleting it strictly decreases
the current state, so the actual execution reaches its terminal condition. -/
theorem p132_crowded_segments_exists_terminal
    (seeds : Finset M.Atom) (A : ℝ) (positive : 0 < A) (S : Finset M.Atom) :
    ∃ (actions : List (M.Edge × M.Atom)) (T : Finset M.Atom),
      M.proposition132CrowdedTrace seeds A S actions T ∧
      (∀ e : M.Edge, M.SegmentIntact T e → ((seeds ∩ M.segmentAtoms e).card : ℝ) < A) := by
  classical
  induction fuel : S.card using Nat.strong_induction_on generalizing S with
  | h bound ih =>
      by_cases more : ∃ e : M.Edge, M.SegmentIntact S e ∧
          A ≤ ((seeds ∩ M.segmentAtoms e).card : ℝ)
      · obtain ⟨e, intact, crowded⟩ := more
        have cardPositive : 0 < (seeds ∩ M.segmentAtoms e).card := by
          exact_mod_cast positive.trans_le crowded
        obtain ⟨n, onBoth⟩ := Finset.card_pos.mp cardPositive
        obtain ⟨selected, onSegment⟩ := Finset.mem_inter.mp onBoth
        have member : n ∈ S := intact onSegment
        have smaller : (S \ {n}).card < bound := by
          simpa only [Finset.sdiff_singleton_eq_erase, fuel] using Finset.card_erase_lt_of_mem member
        obtain ⟨tail, T, trace, terminal⟩ := ih (S \ {n}).card smaller (S \ {n}) rfl
        exact ⟨(e, n) :: tail, T, .cut e n intact crowded selected onSegment trace, terminal⟩
      · exact ⟨[], S, .nil S, fun e intact => lt_of_not_ge (fun crowded => more ⟨e, intact, crowded⟩)⟩

end Boltzmann.Molecule.RawIncidence

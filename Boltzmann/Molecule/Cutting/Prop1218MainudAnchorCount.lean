module

public import Boltzmann.Molecule.Cutting.Prop1218MainudAnchorChronology

/-!
# Actual degree-four MAINUD anchors satisfy the original component budget

Read the recorded outer execution once. A degree-four anchor with preferred
candidates is a childless atom of the fixed original X1. Otherwise its full
upper component is literally an original full component. Strict chronology
prevents reuse of either charge. The X1 childless injection then gives exactly
the original full-upper plus X1 ov-component budget of Proposition 13.13.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

private theorem ordered_pair {α : Type*} {R : α → α → Prop} {l : List α}
    (ordered : l.Pairwise R) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (distinct : a ≠ b) :
    R a b ∨ R b a := by
  induction l with
  | nil => simp at ha
  | cons n rest ih =>
      obtain ⟨first, tail⟩ := List.pairwise_cons.mp ordered
      rcases List.mem_cons.mp ha with rfl | haTail
      · exact Or.inl (first b ((List.mem_cons.mp hb).resolve_left (Ne.symm distinct)))
      · rcases List.mem_cons.mp hb with rfl | hbTail
        · exact Or.inr (first a haTail)
        · exact ih tail haTail hbTail

private theorem chronological_nodup {anchors : List (Finset M.Atom × M.Atom)}
    (ordered : anchors.Pairwise (fun a b => a.2 ∉ b.1))
    (alive : ∀ sa ∈ anchors, sa.2 ∈ sa.1) : anchors.Nodup := by
  induction anchors with
  | nil => exact List.nodup_nil
  | cons n rest ih =>
      obtain ⟨first, tail⟩ := List.pairwise_cons.mp ordered
      exact List.nodup_cons.mpr ⟨fun member => first n member (alive n (List.mem_cons_self)),
        ih tail (fun sa member => alive sa (List.mem_cons_of_mem n member))⟩

/-- The degree-four anchors in the same actual MAINUD upper trace inject
into original full upper components and childless original X1 atoms.
The latter inject into original X1 ov-components by source port geometry,
so this is the original numerical component budget, with no charge premise. -/
theorem p1218_mainud_anchor_count_le_original_components
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (none : M.proposition1218SourceUpperTwoConnections U = ∅)
    (noTop : M.NoCTopFixedEndIn U.state U.upper)
    {T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    {anchors : List (Finset M.Atom × M.Atom)}
    (trace : M.proposition1218MainudUpperTrace hbond U U steps T anchors) :
    anchors.countP (fun sa => decide (M.degreeIn sa.1 sa.2 = 4)) ≤
      M.proposition1217FullComponentNumber U +
        M.proposition1218OvComponentNumber U.state (M.proposition1218MainudX1 U) := by
  classical
  obtain ⟨ordered, sources⟩ := p1218_mainud_anchorTrace_sources path acyclic regular noTwo top bottom
    noReverse trace (Finset.Subset.refl U.state) (Finset.Subset.refl U.upper)
    (Finset.Subset.refl U.lower) noTop
  have alive : ∀ sa ∈ anchors, sa.2 ∈ sa.1 := by
    intro sa member
    obtain ⟨V, state, _, _, _, anchor, _, _⟩ := sources sa member
    exact state ▸ proposition1217_upper_subset_state V anchor
  let A := (anchors.filter fun sa => decide (M.degreeIn sa.1 sa.2 = 4)).toFinset
  let K := (M.proposition1218MainudX1 U).filter fun n =>
    ∀ c ∈ M.proposition1218MainudX1 U, ¬ M.OvParentIn U.state n c
  let F := {c : M.BondComponent U.upper //
    ∀ a ∈ M.componentOfClass U.upper c, M.degreeIn U.state a = 4}
  let fits (sa : Finset M.Atom × M.Atom) (c : Sum F ↥K) : Prop :=
    match c with
    | .inl c => sa.2 ∈ M.componentOfClass U.upper c.val ∧
        M.componentOfClass U.upper c.val ⊆ sa.1
    | .inr n => sa.2 = n.val
  have original (sa : ↥A) : sa.val ∈ anchors ∧ M.degreeIn sa.val.1 sa.val.2 = 4 := by
    simpa only [A, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] using sa.property
  have charge (sa : ↥A) : ∃ c : Sum F ↥K, fits sa.val c := by
    obtain ⟨member, degree⟩ := original sa
    obtain ⟨V, state, source, upper, lower, anchor, degrees, lowest⟩ := sources sa.val member
    have degreeV : M.degreeIn V.state sa.val.2 = 4 := state.symm ▸ degree
    by_cases available : (M.proposition1218MainudCandidates U V).Nonempty
    · rw [ite_eq_left available] at lowest
      have inX1 := p1218_mainud_four_candidate_anchor_mem_x1 path acyclic regular noTwo top bottom
        source lower none degreeV lowest
      have childless := p1218_mainud_four_lowest_no_label_child path top bottom lower degreeV lowest
      refine ⟨Sum.inr ⟨sa.val.2, Finset.mem_filter.mpr ⟨inX1, ?_⟩⟩, rfl⟩
      intro c hc
      exact childless c (Finset.mem_union_right _ hc)
    · have empty := Finset.not_nonempty_iff_eq_empty.mp available
      obtain ⟨identity, full⟩ := p1218_mainud_empty_candidates_original_full_component
        path regular top bottom source upper lower degrees empty anchor
      let a : M.AtomIn U.upper := ⟨sa.val.2, upper anchor⟩
      refine ⟨Sum.inl ⟨M.atomBondComponent U.upper a, full⟩, ?_⟩
      change sa.val.2 ∈ M.componentOfAtomIn U.upper a ∧ M.componentOfAtomIn U.upper a ⊆ sa.val.1
      refine ⟨M.mem_componentOfAtomIn_self U.upper a, ?_⟩
      rw [identity]
      exact (M.componentOfAtomIn_subset V.upper ⟨sa.val.2, anchor⟩).trans
        (state ▸ proposition1217_upper_subset_state V)
  let f (sa : ↥A) : Sum F ↥K := Classical.choose (charge sa)
  have supports (sa : ↥A) : fits sa.val (f sa) := Classical.choose_spec (charge sa)
  have injective : Function.Injective f := by
    intro a b equal
    by_contra distinct
    have different : a.val ≠ b.val := fun h => distinct (Subtype.ext h)
    have first := supports a
    have second := supports b
    rw [← equal] at second
    have bothAlive : a.val.2 ∈ b.val.1 ∧ b.val.2 ∈ a.val.1 := by
      cases h : f a with
      | inl c =>
          rw [h] at first second
          change a.val.2 ∈ M.componentOfClass U.upper c.val ∧
            M.componentOfClass U.upper c.val ⊆ a.val.1 at first
          change b.val.2 ∈ M.componentOfClass U.upper c.val ∧
            M.componentOfClass U.upper c.val ⊆ b.val.1 at second
          exact ⟨second.2 first.1, first.2 second.1⟩
      | inr n =>
          rw [h] at first second
          change a.val.2 = n.val at first
          change b.val.2 = n.val at second
          exact ⟨(first.trans second.symm).symm ▸ alive b.val (original b).1,
            (second.trans first.symm).symm ▸ alive a.val (original a).1⟩
    rcases ordered_pair ordered (original a).1 (original b).1 different with forward | backward
    · exact forward bothAlive.1
    · exact backward bothAlive.2
  letI : Fintype F := Fintype.ofFinite F
  have count : A.card = anchors.countP (fun sa => decide (M.degreeIn sa.1 sa.2 = 4)) := by
    rw [List.countP_eq_length_filter]
    exact List.toFinset_card_of_nodup ((chronological_nodup ordered alive).filter _)
  have bound : A.card ≤ M.proposition1217FullComponentNumber U + K.card := by
    simpa only [Fintype.card_coe, Fintype.card_sum, proposition1217FullComponentNumber,
      Nat.card_eq_fintype_card, F] using Fintype.card_le_of_injective f injective
  rw [count] at bound
  exact bound.trans (Nat.add_le_add_left
    (p1218_mainud_x1_childless_card_le_components path acyclic regular top bottom noReverse noTop) _)

end Boltzmann.Molecule.RawIncidence

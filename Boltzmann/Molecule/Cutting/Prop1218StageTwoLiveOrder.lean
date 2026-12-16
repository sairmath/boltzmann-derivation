module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoTwoMarks

/-!
# Intact ov paths and the first live-focus cut

Source: arXiv:2408.07818v3, printed pages 156--158, the dual of
Definition 13.6(2)--(3). An intact serial O chain from a lower parent
is an actual directed path in lower by the no-reverse condition. Thus
the initial focus is closed under its actual ov-parents. The chosen
anchor is lowest in its own focus, and any degree-three lower ov-neighbor
of that initial anchor must be its ov-child.

This supplies exactly the order and carrier facts needed by the first
cut's local MONO proof. It does not equate live focus with ambient
ancestors, and it does not recompute focus after deleting the anchor.
The phase keeps its original focus and removes the atoms actually cut.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- The actual serial chain gives a directed upward path, with every
intermediate O atom retained in lower by no-reverse. -/
theorem p1218_liveUp_of_intact_oSerialChain
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {e f : M.Edge} (chain : Relation.ReflTransGen M.OSerialNext e f) :
    ∀ c a : M.Atom, M.EdgeAtAtomOnSide c .top e →
      M.EdgeAtAtomOnSide a .bottom f → M.SegmentIntact U.state f →
      a ∈ U.lower → ∃ _ : c ∈ U.lower,
        Relation.TransGen (M.proposition1218StageTwoLiveUp U.state U.lower) c a := by
  induction chain with
  | refl =>
      intro c a hc ha intact haLower
      have hcLower := p1218_lower_of_intact_oSerialChain hpath hno
        Relation.ReflTransGen.refl c a hc ha intact haLower
      exact ⟨hcLower, Relation.TransGen.single
        ⟨hcLower, haLower, _, intact, M.parentVia_of_edgeAtAtomOnSide hpath ha hc⟩⟩
  | @tail g f' _ step ih =>
      intro c a hc ha intact haLower
      have same := M.sameMaximalOvSegment_of_oSerialNext step
      obtain ⟨o, _, hoBottom, hoTop, _⟩ := step
      have hoLower := p1218_lower_of_intact_oSerialChain hpath hno
        Relation.ReflTransGen.refl o a hoTop ha intact haLower
      have intactPrefix : M.SegmentIntact U.state g :=
        (M.segmentIntact_congr U.state same).mpr intact
      obtain ⟨hcLower, path⟩ := ih c o hc hoBottom intactPrefix hoLower
      exact ⟨hcLower, Relation.TransGen.trans path (Relation.TransGen.single
        ⟨hoLower, haLower, _, intact, M.parentVia_of_edgeAtAtomOnSide hpath ha hoTop⟩)⟩

/-- A lower intact ov-parent supplies an actual lower path from its child
to itself, including the original serial O atoms. -/
theorem p1218_liveUp_of_ovParentIn
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {a b : M.Atom} (ha : a ∈ U.lower) (hab : M.OvParentIn U.state a b) :
    ∃ _ : b ∈ U.lower,
      Relation.TransGen (M.proposition1218StageTwoLiveUp U.state U.lower) b a := by
  obtain ⟨p, hpAtom, hpSide, intact, _, sees⟩ := hab
  rcases sees with ⟨_, low, hlow, chain⟩ | ⟨hside, _⟩
  · have haSide : M.EdgeAtAtomOnSide a .bottom (M.portEdge p) :=
      (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, hpAtom, hpSide, rfl⟩
    exact p1218_liveUp_of_intact_oSerialChain hpath hno chain b a hlow haSide intact ha
  · exact Side.noConfusion (hpSide.symm.trans hside)

/-- The original live focus contains every lower intact ov-parent of any
of its atoms. Its state and phase anchor are held fixed in this lemma. -/
theorem p1218_focus_of_ovParentIn
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {n m a : M.Atom}
    (hm : m ∈ M.proposition1218StageTwoLiveFocus U.state U.lower n)
    (ha : a ∈ U.lower) (ham : M.OvParentIn U.state a m) :
    a ∈ M.proposition1218StageTwoLiveFocus U.state U.lower n := by
  classical
  obtain ⟨_, path⟩ := p1218_liveUp_of_ovParentIn hpath hno ha ham
  exact Finset.mem_filter.mpr ⟨ha,
    Relation.ReflTransGen.trans (Finset.mem_filter.mp hm).2 path.to_reflTransGen⟩

/-- An anchor is lowest in its live ancestor focus. This is only an order
fact, not an assertion of the old ambient-ancestor DownInvariant. -/
theorem p1218_initial_anchor_lowest
    (hacyclic : M.ParentAcyclic) {U : M.proposition1217UD}
    {A : Finset M.Atom} {n : M.Atom}
    (selection : M.proposition1218StageTwoInitialSelection U A n) :
    M.IsLowestIn (M.proposition1218StageTwoLiveFocus U.state U.lower n) n := by
  classical
  refine ⟨selection.anchor_focus, ?_⟩
  intro m hm contrary
  have path := (Finset.mem_filter.mp hm).2
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp path with equal | strict
  · subst m
    exact hacyclic n contrary
  · have ranked := p1218_precedes_of_liveUp strict
    exact hacyclic n (Relation.TransGen.trans contrary ranked)

/-- An initial three-degree partner cannot be an ov-parent of the anchor:
it would lie in the focus, where all other atoms are four-degree. -/
theorem p1218_initial_pair_is_child
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {A : Finset M.Atom} {n k : M.Atom}
    (selection : M.proposition1218StageTwoInitialSelection U A n)
    (hk : k ∈ U.lower) (hne : k ≠ n) (degree : M.degreeIn U.state k = 3)
    (adjacent : M.OvParentIn U.state k n ∨ M.OvParentIn U.state n k) :
    M.OvParentIn U.state n k := by
  classical
  rcases adjacent with parent | child
  · have focus := p1218_focus_of_ovParentIn hpath hno selection.anchor_focus hk parent
    have four := selection.others_four k
      (Finset.mem_sdiff.mpr ⟨focus, fun h => hne (Finset.mem_singleton.mp h)⟩)
    omega
  · exact child

/-- Any permitted lower ov-neighbor is in the same actual lower component
as the anchor, even when it is outside the selected two-mark region. -/
theorem p1218_lower_neighbour_same_component
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {n k : M.Atom} (hn : n ∈ U.lower) (hk : k ∈ U.lower)
    (adjacent : M.OvParentIn U.state k n ∨ M.OvParentIn U.state n k) :
    k ∈ M.proposition1218StageTwoLowerComponent U.state U.lower n := by
  rcases adjacent with parent | child
  · exact (p1218_mem_lowerComponent_comm U.state U.lower n k).mpr
      (p1218_lowerComponent_of_ovParentIn hpath hno hk parent)
  · exact p1218_lowerComponent_of_ovParentIn hpath hno hn child

/-- The source partner search may leave A, but stays in the large selected
lower carrier because its entire actual component was selected. -/
theorem p1218_initial_neighbour_mem_large
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {A : Finset M.Atom} {n k : M.Atom}
    (selection : M.proposition1218StageTwoInitialSelection U A n)
    (hk : k ∈ U.lower)
    (adjacent : M.OvParentIn U.state k n ∨ M.OvParentIn U.state n k) :
    k ∈ M.proposition1218StageTwoLargeCarrier U.state U.lower := by
  have hnLarge := selection.region.subsetLarge selection.anchor_mem
  have hnLower := p1218_componentHull_subset U.state U.lower _ hnLarge
  exact p1218_lowerComponent_subset_componentHull hnLarge
    (p1218_lower_neighbour_same_component hpath hno hnLower hk adjacent)

end Boltzmann.Molecule.RawIncidence

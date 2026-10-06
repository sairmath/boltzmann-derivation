module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoNextAnchor
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoPhaseInvariant

/-!
# Entering a later fixed-focus phase in the original region

After lower cleanup, the original region may be disconnected and need not
retain exactly two degree-three atoms. The current partition also need not
be canonical: lower cuts can leave degree-two atoms in upper.

A newly produced highest degree-three anchor supplies the initial live
focus and its local fixed-end conditions. The first source cut enters the
same phase invariant as before, using the current no-reverse and lower
no-bottom conditions. No new two-mark region or canonicality is assumed.
The focus is fixed in the displayed current state before this first cut.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- The new anchor is lowest in its own original live ancestor focus. -/
theorem p1218_nextAnchor_lowest
    (hacyclic : M.ParentAcyclic) {U : M.proposition1217UD}
    {A : Finset M.Atom} {n : M.Atom}
    (anchor : M.proposition1218StageTwoNextAnchor U A n) :
    M.IsLowestIn (M.proposition1218StageTwoLiveFocus U.state U.lower n) n := by
  classical
  refine ⟨anchor.anchor_focus, ?_⟩
  intro m hm contrary
  have path := (Finset.mem_filter.mp hm).2
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp path with equal | strict
  · subst m
    exact hacyclic n contrary
  · have ranked := p1218_precedes_of_liveUp strict
    exact hacyclic n (Relation.TransGen.trans contrary ranked)

/-- A degree-three lower partner cannot be above the new anchor: all
other atoms of this initial focus have current degree four. -/
theorem p1218_nextAnchor_pair_is_child
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {A : Finset M.Atom} {n k : M.Atom}
    (anchor : M.proposition1218StageTwoNextAnchor U A n)
    (hk : k ∈ U.lower) (hne : k ≠ n) (degree : M.degreeIn U.state k = 3)
    (adjacent : M.OvParentIn U.state k n ∨ M.OvParentIn U.state n k) :
    M.OvParentIn U.state n k := by
  classical
  rcases adjacent with parent | child
  · have focus := p1218_focus_of_ovParentIn hpath hno anchor.anchor_focus hk parent
    have four := anchor.others_four k
      (Finset.mem_sdiff.mpr ⟨focus, fun h => hne (Finset.mem_singleton.mp h)⟩)
    omega
  · exact child

/-- The singleton entry preserves local MONO on the original live focus. -/
theorem p1218_nextAnchor_singleton_mono
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    {U : M.proposition1217UD} {A : Finset M.Atom} {n : M.Atom}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (anchor : M.proposition1218StageTwoNextAnchor U A n) :
    M.NoCTopFixedEndIn (U.state \ {n})
        (M.proposition1218StageTwoLiveFocus U.state U.lower n \ {n}) ∧
      M.NoCBottomFixedEndIn (U.state \ {n})
        ((U.lower \ {n}) \
          (M.proposition1218StageTwoLiveFocus U.state U.lower n \ {n})) := by
  classical
  have lowest := p1218_nextAnchor_lowest hacyclic anchor
  constructor
  · intro p hp hC hside hfix
    obtain ⟨hpFocus, hpNotCut⟩ := Finset.mem_sdiff.mp hp
    have hpLower := (Finset.mem_filter.mp hpFocus).1
    have hpState : M.portAtom p ∈ U.state \ {n} :=
      Finset.mem_sdiff.mpr ⟨proposition1217_lower_subset_state U hpLower, hpNotCut⟩
    have hold := anchor.focus_noTop p hp hC hside
    obtain ⟨b, hbState, hbRemoved, parent, _, _, _⟩ :=
      M.exists_cut_ovParent_of_newlyFixed_top hpath Finset.sdiff_subset
        hC hside hpState hold hfix
    have hbn : b = n := by
      by_contra hne
      exact hbRemoved (Finset.mem_sdiff.mpr
        ⟨hbState, fun hb => hne (Finset.mem_singleton.mp hb)⟩)
    subst b
    exact lowest.2 (M.portAtom p) hpFocus
      (M.precedes_of_ovParent hpath (M.ovParent_of_ovParentIn parent))
  · intro p hp hC hside hfix
    obtain ⟨hpLowerCut, hpOutside⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpLower, hpNotCut⟩ := Finset.mem_sdiff.mp hpLowerCut
    have hpNotFocus : M.portAtom p ∉
        M.proposition1218StageTwoLiveFocus U.state U.lower n := by
      intro member
      exact hpOutside (Finset.mem_sdiff.mpr ⟨member, hpNotCut⟩)
    have hold := anchor.outside_noBottom p
      (Finset.mem_sdiff.mpr ⟨hpLower, fun member =>
        hpNotFocus (Finset.mem_sdiff.mp member).1⟩) hC hside
    have hpState : M.portAtom p ∈ U.state \ {n} :=
      Finset.mem_sdiff.mpr ⟨proposition1217_lower_subset_state U hpLower, hpNotCut⟩
    obtain ⟨b, hbState, hbRemoved, parent, _, _, _⟩ :=
      M.exists_cut_ovChild_of_newlyFixed_bottom hpath Finset.sdiff_subset
        hC hside hpState hold hfix
    have hbn : b = n := by
      by_contra hne
      exact hbRemoved (Finset.mem_sdiff.mpr
        ⟨hbState, fun hb => hne (Finset.mem_singleton.mp hb)⟩)
    subst b
    exact hpNotFocus (p1218_focus_of_ovParentIn hpath hno
      anchor.anchor_focus hpLower parent)

/-- For the first pair the partner is an ov-child of the anchor.  The
degree-three anatomy of that partner sends any additional bottom boundary
back to the original focus. -/
theorem p1218_nextAnchor_pair_mono
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {U : M.proposition1217UD} {A : Finset M.Atom} {n k : M.Atom}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noBottom : M.NoCBottomFixedEndIn U.state U.lower)
    (anchor : M.proposition1218StageTwoNextAnchor U A n)
    (hk : k ∈ U.lower) (hdegk : M.degreeIn U.state k = 3)
    (child : M.OvParentIn U.state n k) :
    M.NoCTopFixedEndIn (U.state \ {n, k})
        (M.proposition1218StageTwoLiveFocus U.state U.lower n \ {n, k}) ∧
      M.NoCBottomFixedEndIn (U.state \ {n, k})
        ((U.lower \ {n, k}) \
          (M.proposition1218StageTwoLiveFocus U.state U.lower n \ {n, k})) := by
  classical
  have lowest := p1218_nextAnchor_lowest hacyclic anchor
  have hkState := proposition1217_lower_subset_state U hk
  constructor
  · intro p hp hC hside hfix
    obtain ⟨hpFocus, hpNotCut⟩ := Finset.mem_sdiff.mp hp
    have hpLower := (Finset.mem_filter.mp hpFocus).1
    have hpNotN : M.portAtom p ≠ n := fun equal => hpNotCut (by simp [equal])
    have hpState : M.portAtom p ∈ U.state \ {n, k} :=
      Finset.mem_sdiff.mpr ⟨proposition1217_lower_subset_state U hpLower, hpNotCut⟩
    have hold := anchor.focus_noTop p
      (Finset.mem_sdiff.mpr ⟨hpFocus, fun member =>
        hpNotN (Finset.mem_singleton.mp member)⟩) hC hside
    obtain ⟨b, hbState, hbRemoved, parent, _, _, _⟩ :=
      M.exists_cut_ovParent_of_newlyFixed_top hpath Finset.sdiff_subset
        hC hside hpState hold hfix
    have hbPair : b = n ∨ b = k := by
      by_contra hnot
      exact hbRemoved (Finset.mem_sdiff.mpr ⟨hbState, by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hnot⟩)
    have precedes : M.Precedes (M.portAtom p) n := by
      rcases hbPair with hbn | hbk
      · have parentN : M.OvParentIn U.state n (M.portAtom p) := by
          simpa only [hbn] using parent
        exact M.precedes_of_ovParent hpath (M.ovParent_of_ovParentIn parentN)
      · have parentK : M.OvParentIn U.state k (M.portAtom p) := by
          simpa only [hbk] using parent
        exact Relation.TransGen.trans
          (M.precedes_of_ovParent hpath (M.ovParent_of_ovParentIn child))
          (M.precedes_of_ovParent hpath (M.ovParent_of_ovParentIn parentK))
    exact lowest.2 (M.portAtom p) hpFocus precedes
  · intro p hp hC hside hfix
    obtain ⟨hpLowerCut, hpOutside⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpLower, hpNotCut⟩ := Finset.mem_sdiff.mp hpLowerCut
    have hpNotN : M.portAtom p ≠ n := fun equal => hpNotCut (by simp [equal])
    have hpNotK : M.portAtom p ≠ k := fun equal => hpNotCut (by simp [equal])
    have hpNotFocus : M.portAtom p ∉
        M.proposition1218StageTwoLiveFocus U.state U.lower n := by
      intro member
      exact hpOutside (Finset.mem_sdiff.mpr ⟨member, hpNotCut⟩)
    have hold := anchor.outside_noBottom p
      (Finset.mem_sdiff.mpr ⟨hpLower, fun member =>
        hpNotFocus (Finset.mem_sdiff.mp member).1⟩) hC hside
    have hpState : M.portAtom p ∈ U.state \ {n, k} :=
      Finset.mem_sdiff.mpr ⟨proposition1217_lower_subset_state U hpLower, hpNotCut⟩
    obtain ⟨b, hbState, hbRemoved, parent, intact, _, sees⟩ :=
      M.exists_cut_ovChild_of_newlyFixed_bottom hpath Finset.sdiff_subset
        hC hside hpState hold hfix
    have hbPair : b = n ∨ b = k := by
      by_contra hnot
      exact hbRemoved (Finset.mem_sdiff.mpr ⟨hbState, by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hnot⟩)
    have parentAnchor : M.OvParentIn U.state (M.portAtom p) n := by
      rcases hbPair with hbn | hbk
      · simpa only [hbn] using parent
      · have hCk : M.atomKind k = .C → ∀ q : M.Port, M.portAtom q = k →
            M.portSide q = .bottom →
              M.portForm U.state q ≠ .nonemptyEnd .fixed := by
          intro kind q atK side
          exact noBottom q (atK ▸ hk) (atK ▸ kind) side
        have seesK : M.SeesAtom p k := by simpa only [hbk] using sees
        have hnSegment : n ∈ M.segmentAtoms (M.portEdge p) :=
          M.mem_segmentAtoms_of_two_ovParentIn hpath hreg htop hbottom hkState
            hdegk hCk rfl hside intact seesK (Ne.symm hpNotK) child
        exact ⟨p, rfl, hside, intact, Ne.symm hpNotN,
          M.seesAtom_of_cAtom_bottom hpath hside hC hnSegment (Ne.symm hpNotN)⟩
    exact hpNotFocus (p1218_focus_of_ovParentIn hpath hno
      anchor.anchor_focus hpLower parentAnchor)

/-- The actual first cut at a newly produced anchor enters the current
phase invariant. The partition need not be canonical, and no conclusion
about connectivity or the number of marks in the current region is assumed. -/
theorem p1218_nextAnchor_firstCut_invariant
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noBottom : M.NoCBottomFixedEndIn U.state U.lower)
    {A B : Finset M.Atom} {n : M.Atom}
    (anchor : M.proposition1218StageTwoNextAnchor U A n)
    (cut : M.proposition1218StageTwoFirstCut U n B) :
    M.proposition1218StageTwoPhaseInvariant (U.state \ B) (U.lower \ B)
      (M.proposition1218StageTwoLiveFocus U.state U.lower n \ B) := by
  classical
  have fixed :
      M.NoCTopFixedEndIn (U.state \ B)
        (M.proposition1218StageTwoLiveFocus U.state U.lower n \ B) ∧
      M.NoCBottomFixedEndIn (U.state \ B)
        ((U.lower \ B) \
          (M.proposition1218StageTwoLiveFocus U.state U.lower n \ B)) := by
    cases cut with
    | singleton _ =>
        exact p1218_nextAnchor_singleton_mono hpath hacyclic hno anchor
    | @pair k hk hne hdegk hov =>
        exact p1218_nextAnchor_pair_mono hpath hacyclic hreg htop hbottom
          hno noBottom anchor hk hdegk
          (p1218_nextAnchor_pair_is_child hpath hno anchor hk hne hdegk hov)
  refine ⟨?_, ?_, ?_, fixed.1, fixed.2⟩
  · intro a ha
    exact Finset.mem_sdiff.mpr ⟨proposition1217_lower_subset_state U
      (Finset.mem_sdiff.mp ha).1, (Finset.mem_sdiff.mp ha).2⟩
  · intro a ha
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).1,
      (Finset.mem_sdiff.mp ha).2⟩
  · intro m hm a ha parent
    exact Finset.mem_sdiff.mpr ⟨p1218_focus_of_ovParentIn hpath hno
      (Finset.mem_sdiff.mp hm).1 (Finset.mem_sdiff.mp ha).1
      (p1218_ovParentIn_mono Finset.sdiff_subset parent), (Finset.mem_sdiff.mp ha).2⟩

end Boltzmann.Molecule.RawIncidence

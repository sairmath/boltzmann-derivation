module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoLiveOrder
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoFirstShapes

/-!
# The local MONO property after the first selected lower cut

The focus is the live ancestor carrier selected in the initial whole state.
It stays fixed while the cut atoms are removed from it.  Both conclusions
read port forms in the actual whole remainder, not in a detached lower
molecule.  The first pair may use a lower partner outside the selected
region.  Its degree-three port anatomy controls the extra boundary created
by that partner.

This is a local MONO statement.  It does not assert that the lower remainder
is canonical, or that the selected live focus is an old ambient DOWN focus.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Removing the selected anchor preserves the two fixed-end conditions on
the surviving part of its original live focus and its lower complement. -/
theorem p1218_first_singleton_mono
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    {U : M.proposition1217UD} {A : Finset M.Atom} {n : M.Atom}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (selection : M.proposition1218StageTwoInitialSelection U A n) :
    M.NoCTopFixedEndIn (U.state \ {n})
        (M.proposition1218StageTwoLiveFocus U.state U.lower n \ {n}) ∧
      M.NoCBottomFixedEndIn (U.state \ {n})
        ((U.lower \ {n}) \
          (M.proposition1218StageTwoLiveFocus U.state U.lower n \ {n})) := by
  classical
  have lowest := p1218_initial_anchor_lowest hacyclic selection
  constructor
  · intro p hp hC hside hfix
    obtain ⟨hpFocus, hpNotCut⟩ := Finset.mem_sdiff.mp hp
    have hpLower := (Finset.mem_filter.mp hpFocus).1
    have hpState : M.portAtom p ∈ U.state \ {n} :=
      Finset.mem_sdiff.mpr ⟨proposition1217_lower_subset_state U hpLower, hpNotCut⟩
    have hold := selection.focus_noTop p hp hC hside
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
    have hold := selection.outside_noBottom p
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
      selection.anchor_focus hpLower parent)

/-- For the first pair the partner is an ov-child of the anchor.  The
degree-three anatomy of that partner sends any additional bottom boundary
back to the original focus. -/
theorem p1218_first_pair_mono
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {U : M.proposition1217UD} {A : Finset M.Atom} {n k : M.Atom}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noBottom : M.NoCBottomFixedEndIn U.state U.lower)
    (selection : M.proposition1218StageTwoInitialSelection U A n)
    (hk : k ∈ U.lower) (hdegk : M.degreeIn U.state k = 3)
    (child : M.OvParentIn U.state n k) :
    M.NoCTopFixedEndIn (U.state \ {n, k})
        (M.proposition1218StageTwoLiveFocus U.state U.lower n \ {n, k}) ∧
      M.NoCBottomFixedEndIn (U.state \ {n, k})
        ((U.lower \ {n, k}) \
          (M.proposition1218StageTwoLiveFocus U.state U.lower n \ {n, k})) := by
  classical
  have lowest := p1218_initial_anchor_lowest hacyclic selection
  have hkState := proposition1217_lower_subset_state U hk
  constructor
  · intro p hp hC hside hfix
    obtain ⟨hpFocus, hpNotCut⟩ := Finset.mem_sdiff.mp hp
    have hpLower := (Finset.mem_filter.mp hpFocus).1
    have hpNotN : M.portAtom p ≠ n := fun equal => hpNotCut (by simp [equal])
    have hpState : M.portAtom p ∈ U.state \ {n, k} :=
      Finset.mem_sdiff.mpr ⟨proposition1217_lower_subset_state U hpLower, hpNotCut⟩
    have hold := selection.focus_noTop p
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
    have hold := selection.outside_noBottom p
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
      selection.anchor_focus hpLower parentAnchor)

/-- The actual first-cut producer preserves local MONO on the whole
remainder and the frozen initial focus.  No output invariant is an input. -/
theorem proposition1218_stageTwo_firstCut_mono
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    {A B : Finset M.Atom} {n : M.Atom}
    (selection : M.proposition1218StageTwoInitialSelection U A n)
    (firstCut : M.proposition1218StageTwoFirstCut U n B) :
    M.NoCTopFixedEndIn (U.state \ B)
        (M.proposition1218StageTwoLiveFocus U.state U.lower n \ B) ∧
      M.NoCBottomFixedEndIn (U.state \ B)
        ((U.lower \ B) \
          (M.proposition1218StageTwoLiveFocus U.state U.lower n \ B)) := by
  have hno := canonical.1.2.2.2.2
  cases firstCut with
  | singleton _ =>
      exact p1218_first_singleton_mono hpath hacyclic hno selection
  | @pair k hk hne hdegk hov =>
      exact p1218_first_pair_mono hpath hacyclic hreg htop hbottom hno canonical.2.2
        selection hk hdegk
        (p1218_initial_pair_is_child hpath hno selection hk hne hdegk hov)

end Boltzmann.Molecule.RawIncidence

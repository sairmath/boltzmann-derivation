module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoPhaseInvariant
public import Boltzmann.Molecule.Cutting.MonoDown

/-!
# Local MONO during a selected lower phase

The focus is a surviving part of the frozen source focus. Its actual
ov-parent closure, rather than an ambient-ancestor identity, is what the
boundary proof uses. A lowest atom in the ambient order is a sufficient
permitted choice for the actual live order. The cut may pair it with a
degree-three lower ov-neighbour outside the focus.

All port forms are evaluated in the whole remainder. These theorems prove
the two local fixed-end conditions; carrier inclusions and closure are
maintained separately. They require neither NoTwo nor a global canonical
state, and they do not assert an output count.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- A lowest surviving focus atom creates no top fixed end in the remaining
focus and no bottom fixed end in its lower complement. -/
theorem p1218_phase_singleton_mono
    (hpath : M.LinePathWellFormed) {S L F : Finset M.Atom}
    (inv : M.proposition1218StageTwoPhaseInvariant S L F)
    {m : M.Atom} (lowest : M.IsLowestIn F m) :
    M.NoCTopFixedEndIn (S \ {m}) (F \ {m}) ∧
      M.NoCBottomFixedEndIn (S \ {m}) ((L \ {m}) \ (F \ {m})) := by
  classical
  constructor
  · intro p hp hC hside hfix
    obtain ⟨hpFocus, hpNotCut⟩ := Finset.mem_sdiff.mp hp
    have hpState : M.portAtom p ∈ S \ {m} :=
      Finset.mem_sdiff.mpr
        ⟨inv.lower_subset (inv.focus_subset hpFocus), hpNotCut⟩
    have hold := inv.noTop p hpFocus hC hside
    obtain ⟨b, hbState, hbRemoved, parent, _, _, _⟩ :=
      M.exists_cut_ovParent_of_newlyFixed_top hpath Finset.sdiff_subset
        hC hside hpState hold hfix
    have hbm : b = m := by
      by_contra hne
      exact hbRemoved (Finset.mem_sdiff.mpr
        ⟨hbState, fun hb => hne (Finset.mem_singleton.mp hb)⟩)
    subst b
    exact lowest.2 (M.portAtom p) hpFocus
      (M.precedes_of_ovParent hpath (M.ovParent_of_ovParentIn parent))
  · intro p hp hC hside hfix
    obtain ⟨hpLowerCut, hpOutside⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpLower, hpNotCut⟩ := Finset.mem_sdiff.mp hpLowerCut
    have hpNotFocus : M.portAtom p ∉ F := by
      intro member
      exact hpOutside (Finset.mem_sdiff.mpr ⟨member, hpNotCut⟩)
    have hold := inv.noBottom p
      (Finset.mem_sdiff.mpr ⟨hpLower, hpNotFocus⟩) hC hside
    have hpState : M.portAtom p ∈ S \ {m} :=
      Finset.mem_sdiff.mpr ⟨inv.lower_subset hpLower, hpNotCut⟩
    obtain ⟨b, hbState, hbRemoved, parent, _, _, _⟩ :=
      M.exists_cut_ovChild_of_newlyFixed_bottom hpath Finset.sdiff_subset
        hC hside hpState hold hfix
    have hbm : b = m := by
      by_contra hne
      exact hbRemoved (Finset.mem_sdiff.mpr
        ⟨hbState, fun hb => hne (Finset.mem_singleton.mp hb)⟩)
    subst b
    exact hpNotFocus (inv.closed m lowest.1 (M.portAtom p) hpLower parent)

/-- A lower degree-three ov-parent of the chosen atom is inside the focus;
an ov-child is outside. Its corresponding no-top or no-bottom condition
controls all additional boundaries of the pair cut. -/
theorem p1218_phase_pair_mono
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S L F : Finset M.Atom}
    (inv : M.proposition1218StageTwoPhaseInvariant S L F)
    {m k : M.Atom} (lowest : M.IsLowestIn F m)
    (hk : k ∈ L) (hdegk : M.degreeIn S k = 3)
    (adjacent : M.OvParentIn S k m ∨ M.OvParentIn S m k) :
    M.NoCTopFixedEndIn (S \ {m, k}) (F \ {m, k}) ∧
      M.NoCBottomFixedEndIn (S \ {m, k}) ((L \ {m, k}) \ (F \ {m, k})) := by
  classical
  have hkState := inv.lower_subset hk
  have hkFocus (parent : M.OvParentIn S k m) : k ∈ F :=
    inv.closed m lowest.1 k hk parent
  have hkNotFocus (child : M.OvParentIn S m k) : k ∉ F := by
    intro member
    exact lowest.2 k member
      (M.precedes_of_ovParent hpath (M.ovParent_of_ovParentIn child))
  constructor
  · intro p hp hC hside hfix
    obtain ⟨hpFocus, hpNotCut⟩ := Finset.mem_sdiff.mp hp
    have hpNotM : M.portAtom p ≠ m := fun equal => hpNotCut (by simp [equal])
    have hpNotK : M.portAtom p ≠ k := fun equal => hpNotCut (by simp [equal])
    have hpState : M.portAtom p ∈ S \ {m, k} :=
      Finset.mem_sdiff.mpr
        ⟨inv.lower_subset (inv.focus_subset hpFocus), hpNotCut⟩
    have hold := inv.noTop p hpFocus hC hside
    obtain ⟨b, hbState, hbRemoved, parent, intact, _, sees⟩ :=
      M.exists_cut_ovParent_of_newlyFixed_top hpath Finset.sdiff_subset
        hC hside hpState hold hfix
    have hbPair : b = m ∨ b = k := by
      by_contra hnot
      exact hbRemoved (Finset.mem_sdiff.mpr ⟨hbState, by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hnot⟩)
    have precedes : M.Precedes (M.portAtom p) m := by
      rcases hbPair with hbm | hbk
      · have parentM : M.OvParentIn S m (M.portAtom p) := by
          simpa only [hbm] using parent
        exact M.precedes_of_ovParent hpath (M.ovParent_of_ovParentIn parentM)
      · have parentK : M.OvParentIn S k (M.portAtom p) := by
          simpa only [hbk] using parent
        have seesK : M.SeesAtom p k := by simpa only [hbk] using sees
        rcases adjacent with parentKM | childMK
        · have hCk : M.atomKind k = .C → ∀ q : M.Port, M.portAtom q = k →
              M.portSide q = .top → M.portForm S q ≠ .nonemptyEnd .fixed := by
            intro kind q atK side
            exact inv.noTop q (atK ▸ hkFocus parentKM) (atK ▸ kind) side
          have hmSegment : m ∈ M.segmentAtoms (M.portEdge p) :=
            M.mem_segmentAtoms_of_two_ovChildIn hpath hreg htop hbottom hkState
              hdegk hCk rfl hside intact seesK (Ne.symm hpNotK) parentKM
          have seesM := M.seesAtom_of_cAtom_top hpath hside hC hmSegment
            (Ne.symm hpNotM)
          exact M.precedes_of_ovParent hpath (M.ovParent_of_seesAtom_top hside seesM)
        · exact Relation.TransGen.trans
            (M.precedes_of_ovParent hpath (M.ovParent_of_ovParentIn childMK))
            (M.precedes_of_ovParent hpath (M.ovParent_of_ovParentIn parentK))
    exact lowest.2 (M.portAtom p) hpFocus precedes
  · intro p hp hC hside hfix
    obtain ⟨hpLowerCut, hpOutside⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpLower, hpNotCut⟩ := Finset.mem_sdiff.mp hpLowerCut
    have hpNotM : M.portAtom p ≠ m := fun equal => hpNotCut (by simp [equal])
    have hpNotK : M.portAtom p ≠ k := fun equal => hpNotCut (by simp [equal])
    have hpNotFocus : M.portAtom p ∉ F := by
      intro member
      exact hpOutside (Finset.mem_sdiff.mpr ⟨member, hpNotCut⟩)
    have hold := inv.noBottom p
      (Finset.mem_sdiff.mpr ⟨hpLower, hpNotFocus⟩) hC hside
    have hpState : M.portAtom p ∈ S \ {m, k} :=
      Finset.mem_sdiff.mpr ⟨inv.lower_subset hpLower, hpNotCut⟩
    obtain ⟨b, hbState, hbRemoved, parent, intact, _, sees⟩ :=
      M.exists_cut_ovChild_of_newlyFixed_bottom hpath Finset.sdiff_subset
        hC hside hpState hold hfix
    have hbPair : b = m ∨ b = k := by
      by_contra hnot
      exact hbRemoved (Finset.mem_sdiff.mpr ⟨hbState, by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hnot⟩)
    have hpFocus : M.portAtom p ∈ F := by
      rcases hbPair with hbm | hbk
      · have parentM : M.OvParentIn S (M.portAtom p) m := by
          simpa only [hbm] using parent
        exact inv.closed m lowest.1 (M.portAtom p) hpLower parentM
      · have parentK : M.OvParentIn S (M.portAtom p) k := by
          simpa only [hbk] using parent
        have seesK : M.SeesAtom p k := by simpa only [hbk] using sees
        rcases adjacent with parentKM | childMK
        · exact inv.closed k (hkFocus parentKM) (M.portAtom p) hpLower parentK
        · have hCk : M.atomKind k = .C → ∀ q : M.Port, M.portAtom q = k →
              M.portSide q = .bottom → M.portForm S q ≠ .nonemptyEnd .fixed := by
            intro kind q atK side
            exact inv.noBottom q
              (atK ▸ Finset.mem_sdiff.mpr ⟨hk, hkNotFocus childMK⟩) (atK ▸ kind) side
          have hmSegment : m ∈ M.segmentAtoms (M.portEdge p) :=
            M.mem_segmentAtoms_of_two_ovParentIn hpath hreg htop hbottom hkState
              hdegk hCk rfl hside intact seesK (Ne.symm hpNotK) childMK
          have parentM : M.OvParentIn S (M.portAtom p) m :=
            ⟨p, rfl, hside, intact, Ne.symm hpNotM,
              M.seesAtom_of_cAtom_bottom hpath hside hC hmSegment (Ne.symm hpNotM)⟩
          exact inv.closed m lowest.1 (M.portAtom p) hpLower parentM
    exact hpNotFocus hpFocus

end Boltzmann.Molecule.RawIncidence

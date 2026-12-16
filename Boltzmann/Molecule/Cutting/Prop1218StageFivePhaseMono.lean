module

public import Boltzmann.Molecule.Cutting.Prop1218StageFivePhaseInvariant

/-!
# Local MONO throughout the fixed upper focus

The selected atom is highest in the remaining frozen focus. Partners are
searched in the whole current state. A parent partner is outside the focus;
a child partner is inside it. Their local fixed-end conditions control the
additional boundaries, including ordinary O-atoms along an ov-segment.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- A highest remaining focus singleton preserves both local boundaries. -/
theorem p1218_stageFive_phase_singleton_mono
    (path : M.LinePathWellFormed) {S F : Finset M.Atom}
    (inv : M.proposition1218StageFivePhaseInvariant S F)
    {m : M.Atom} (highest : M.IsHighestIn F m) :
    M.NoCBottomFixedEndIn (S \ {m}) (F \ {m}) ∧
      M.NoCTopFixedEndIn (S \ {m}) ((S \ {m}) \ (F \ {m})) := by
  classical
  constructor
  · intro p hp kind side fixed
    obtain ⟨inFocus, notCut⟩ := Finset.mem_sdiff.mp hp
    have alive : M.portAtom p ∈ S \ {m} :=
      Finset.mem_sdiff.mpr ⟨inv.focus_subset inFocus, notCut⟩
    have old := inv.noBottom p inFocus kind side
    obtain ⟨b, inState, removed, child, _, _, _⟩ :=
      M.exists_cut_ovChild_of_newlyFixed_bottom path Finset.sdiff_subset
        kind side alive old fixed
    have equal : b = m := by
      by_contra different
      exact removed (Finset.mem_sdiff.mpr
        ⟨inState, fun member => different (Finset.mem_singleton.mp member)⟩)
    subst b
    exact highest.2 (M.portAtom p) inFocus
      (M.precedes_of_ovParent path (M.ovParent_of_ovParentIn child))
  · intro p hp kind side fixed
    obtain ⟨inRemainder, outside⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨inState, notCut⟩ := Finset.mem_sdiff.mp inRemainder
    have notFocus : M.portAtom p ∉ F := fun member =>
      outside (Finset.mem_sdiff.mpr ⟨member, notCut⟩)
    have old := inv.noTop p (Finset.mem_sdiff.mpr ⟨inState, notFocus⟩) kind side
    obtain ⟨b, bState, removed, parent, _, _, _⟩ :=
      M.exists_cut_ovParent_of_newlyFixed_top path Finset.sdiff_subset
        kind side inRemainder old fixed
    have equal : b = m := by
      by_contra different
      exact removed (Finset.mem_sdiff.mpr
        ⟨bState, fun member => different (Finset.mem_singleton.mp member)⟩)
    subst b
    exact notFocus (inv.closed m highest.1 (M.portAtom p) inState parent)

/-- A degree-three partner preserves the boundaries whether it is a parent
outside the focus or a child inside the focus. -/
theorem p1218_stageFive_phase_pair_mono
    (path : M.LinePathWellFormed) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {S F : Finset M.Atom} (inv : M.proposition1218StageFivePhaseInvariant S F)
    {m k : M.Atom} (highest : M.IsHighestIn F m)
    (kAlive : k ∈ S) (kDegree : M.degreeIn S k = 3)
    (adjacent : M.OvParentIn S k m ∨ M.OvParentIn S m k) :
    M.NoCBottomFixedEndIn (S \ {m, k}) (F \ {m, k}) ∧
      M.NoCTopFixedEndIn (S \ {m, k}) ((S \ {m, k}) \ (F \ {m, k})) := by
  classical
  have kFocus (child : M.OvParentIn S m k) : k ∈ F :=
    inv.closed m highest.1 k kAlive child
  have kOutside (parent : M.OvParentIn S k m) : k ∉ F := fun member =>
    highest.2 k member (M.precedes_of_ovParent path (M.ovParent_of_ovParentIn parent))
  constructor
  · intro p hp kind side fixed
    obtain ⟨inFocus, notCut⟩ := Finset.mem_sdiff.mp hp
    have notM : M.portAtom p ≠ m := fun equal => notCut (by simp [equal])
    have notK : M.portAtom p ≠ k := fun equal => notCut (by simp [equal])
    have alive : M.portAtom p ∈ S \ {m, k} :=
      Finset.mem_sdiff.mpr ⟨inv.focus_subset inFocus, notCut⟩
    have old := inv.noBottom p inFocus kind side
    obtain ⟨b, bState, removed, child, intact, _, sees⟩ :=
      M.exists_cut_ovChild_of_newlyFixed_bottom path Finset.sdiff_subset
        kind side alive old fixed
    have inPair : b = m ∨ b = k := by
      by_contra outside
      exact removed (Finset.mem_sdiff.mpr ⟨bState, by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using outside⟩)
    have precedes : M.Precedes m (M.portAtom p) := by
      rcases inPair with equal | equal
      · have childM : M.OvParentIn S (M.portAtom p) m := by simpa only [equal] using child
        exact M.precedes_of_ovParent path (M.ovParent_of_ovParentIn childM)
      · have childK : M.OvParentIn S (M.portAtom p) k := by simpa only [equal] using child
        have seesK : M.SeesAtom p k := by simpa only [equal] using sees
        rcases adjacent with parentKM | childMK
        · exact Relation.TransGen.trans
            (M.precedes_of_ovParent path (M.ovParent_of_ovParentIn childK))
            (M.precedes_of_ovParent path (M.ovParent_of_ovParentIn parentKM))
        · have noBottomK : M.atomKind k = .C → ∀ q : M.Port, M.portAtom q = k →
              M.portSide q = .bottom → M.portForm S q ≠ .nonemptyEnd .fixed := by
            intro isC q owner qSide
            exact inv.noBottom q (owner ▸ kFocus childMK) (owner ▸ isC) qSide
          have onSegment : m ∈ M.segmentAtoms (M.portEdge p) :=
            M.mem_segmentAtoms_of_two_ovParentIn path regular top bottom kAlive
              kDegree noBottomK rfl side intact seesK notK.symm childMK
          have seesM := M.seesAtom_of_cAtom_bottom path side kind onSegment notM.symm
          exact M.precedes_of_ovParent path (M.ovParent_of_seesAtom_bottom side seesM)
    exact highest.2 (M.portAtom p) inFocus precedes
  · intro p hp kind side fixed
    obtain ⟨inRemainder, outside⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨inState, notCut⟩ := Finset.mem_sdiff.mp inRemainder
    have notM : M.portAtom p ≠ m := fun equal => notCut (by simp [equal])
    have notK : M.portAtom p ≠ k := fun equal => notCut (by simp [equal])
    have notFocus : M.portAtom p ∉ F := fun member =>
      outside (Finset.mem_sdiff.mpr ⟨member, notCut⟩)
    have old := inv.noTop p (Finset.mem_sdiff.mpr ⟨inState, notFocus⟩) kind side
    obtain ⟨b, bState, removed, parent, intact, _, sees⟩ :=
      M.exists_cut_ovParent_of_newlyFixed_top path Finset.sdiff_subset
        kind side inRemainder old fixed
    have inPair : b = m ∨ b = k := by
      by_contra outside
      exact removed (Finset.mem_sdiff.mpr ⟨bState, by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using outside⟩)
    have inFocus : M.portAtom p ∈ F := by
      rcases inPair with equal | equal
      · have parentM : M.OvParentIn S m (M.portAtom p) := by simpa only [equal] using parent
        exact inv.closed m highest.1 (M.portAtom p) inState parentM
      · have parentK : M.OvParentIn S k (M.portAtom p) := by simpa only [equal] using parent
        have seesK : M.SeesAtom p k := by simpa only [equal] using sees
        rcases adjacent with parentKM | childMK
        · have noTopK : M.atomKind k = .C → ∀ q : M.Port, M.portAtom q = k →
              M.portSide q = .top → M.portForm S q ≠ .nonemptyEnd .fixed := by
            intro isC q owner qSide
            exact inv.noTop q (owner ▸ Finset.mem_sdiff.mpr ⟨kAlive, kOutside parentKM⟩)
              (owner ▸ isC) qSide
          have onSegment : m ∈ M.segmentAtoms (M.portEdge p) :=
            M.mem_segmentAtoms_of_two_ovChildIn path regular top bottom kAlive
              kDegree noTopK rfl side intact seesK notK.symm parentKM
          have seesM := M.seesAtom_of_cAtom_top path side kind onSegment notM.symm
          obtain ⟨q, owner, qSide, same, qSees⟩ := M.exists_bottom_port_of_seesAtom_top side seesM
          have parentM : M.OvParentIn S m (M.portAtom p) :=
            ⟨q, owner, qSide, (M.segmentIntact_congr S same).mp intact, notM, qSees⟩
          exact inv.closed m highest.1 (M.portAtom p) inState parentM
        · exact inv.closed k (kFocus childMK) (M.portAtom p) inState parentK
    exact notFocus inFocus

end Boltzmann.Molecule.RawIncidence

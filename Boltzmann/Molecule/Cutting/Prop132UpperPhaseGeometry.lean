module

public import Boltzmann.Molecule.Cutting.Prop132UpperAnchor
public import Boltzmann.Molecule.Cutting.Prop132UpperCut

/-!
# Actual 2CONNUP focus geometry and the two deletions of a pair

The current upper focus and the entire lower layer carry no C-bottom
fixed ends; the other upper atoms carry no C-top fixed ends. A highest
upper singleton preserves these conditions. A subsequent lower degree-two
cut preserves them as well, by applying the degree-two lemma to the union
of the two no-bottom regions. No all-C or lower-proper assumption is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Local geometry of the surviving part of a frozen upper focus. -/
structure proposition132UpperPhaseGeometry (M : RawIncidence)
    (U : M.proposition1217UD) (F : Finset M.Atom) : Prop where
  focus_subset : F ⊆ U.upper
  closed : ∀ a ∈ F, ∀ b ∈ U.upper, M.OvParentIn U.state a b → b ∈ F
  noBottom : M.NoCBottomFixedEndIn U.state F
  noTop : M.NoCTopFixedEndIn U.state (U.upper \ F)
  lowerNoBottom : M.NoCBottomFixedEndIn U.state U.lower

/-- The two no-bottom regions and the upper complement give whole-state
MONO, including at ordinary O-atoms. -/
theorem proposition132UpperPhaseGeometry.monoProperty
    {U : M.proposition1217UD} {F : Finset M.Atom}
    (inv : M.proposition132UpperPhaseGeometry U F) :
    M.MonoProperty (⟨U.state, F ∪ U.lower, ∅⟩ : UpState M) := by
  classical
  change M.NoCBottomFixedEndIn U.state ((F ∪ U.lower) \ ∅) ∧
    M.NoCTopFixedEndIn U.state (U.state \ ((F ∪ U.lower) \ ∅))
  simp only [Finset.sdiff_empty]
  constructor
  · intro p member kind side
    exact (Finset.mem_union.mp member).elim
      (fun h => inv.noBottom p h kind side) (fun h => inv.lowerNoBottom p h kind side)
  · intro p member kind side
    obtain ⟨alive, outside⟩ := Finset.mem_sdiff.mp member
    have parts : M.portAtom p ∈ U.upper ∪ U.lower := U.union_eq.symm ▸ alive
    have upper := (Finset.mem_union.mp parts).resolve_right
      (fun lower => outside (Finset.mem_union_right _ lower))
    exact inv.noTop p (Finset.mem_sdiff.mpr
      ⟨upper, fun focus => outside (Finset.mem_union_left _ focus)⟩) kind side

/-- Literal restriction preserves upper focus inclusion and child closure.
Only the cut's actual new boundary conditions need to be supplied here. -/
theorem proposition132UpperPhaseGeometry.after_cut
    {U : M.proposition1217UD} {F B : Finset M.Atom}
    (inv : M.proposition132UpperPhaseGeometry U F)
    (fixedBottom : M.NoCBottomFixedEndIn (U.afterFreeCut B).state (F \ B))
    (fixedTop : M.NoCTopFixedEndIn (U.afterFreeCut B).state ((U.afterFreeCut B).upper \ (F \ B)))
    (lowerBottom : M.NoCBottomFixedEndIn (U.afterFreeCut B).state (U.afterFreeCut B).lower) :
    M.proposition132UpperPhaseGeometry (U.afterFreeCut B) (F \ B) := by
  refine ⟨?_, ?_, fixedBottom, fixedTop, lowerBottom⟩
  · intro a member
    obtain ⟨focus, notCut⟩ := Finset.mem_sdiff.mp member
    exact Finset.mem_inter.mpr ⟨inv.focus_subset focus,
      Finset.mem_sdiff.mpr ⟨proposition1217_upper_subset_state U (inv.focus_subset focus), notCut⟩⟩
  · intro a member b upper child
    obtain ⟨oldUpper, alive⟩ := Finset.mem_inter.mp upper
    exact Finset.mem_sdiff.mpr
      ⟨inv.closed a (Finset.mem_sdiff.mp member).1 b oldUpper
        (p1218_ovParentIn_mono Finset.sdiff_subset child), (Finset.mem_sdiff.mp alive).2⟩

/-- A highest upper singleton starts or continues a focus phase. The old
no-bottom condition is required only off the atom being removed, allowing
the original anchor to have its canonical upper fixed ends. -/
theorem p132_phaseGeometry_after_upper_singleton
    (path : M.LinePathWellFormed) {U : M.proposition1217UD} {F : Finset M.Atom}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (focusSubset : F ⊆ U.upper)
    (closed : ∀ a ∈ F, ∀ b ∈ U.upper, M.OvParentIn U.state a b → b ∈ F)
    (noTop : M.NoCTopFixedEndIn U.state (U.upper \ F))
    (lowerNoBottom : M.NoCBottomFixedEndIn U.state U.lower)
    {m : M.Atom} (highest : M.IsHighestIn F m)
    (noBottom : M.NoCBottomFixedEndIn U.state (F \ {m})) :
    M.proposition132UpperPhaseGeometry (U.afterFreeCut {m}) (F \ {m}) := by
  classical
  have member := focusSubset highest.1
  have bottomAfter : M.NoCBottomFixedEndIn (U.state \ {m}) (F \ {m}) := by
    intro p inFocus kind side fixed
    obtain ⟨oldFocus, notCut⟩ := Finset.mem_sdiff.mp inFocus
    have alive := Finset.mem_sdiff.mpr
      ⟨proposition1217_upper_subset_state U (focusSubset oldFocus), notCut⟩
    obtain ⟨b, old, removed, child, _, _, _⟩ :=
      M.exists_cut_ovChild_of_newlyFixed_bottom path Finset.sdiff_subset kind side alive
        (noBottom p inFocus kind side) fixed
    have equal : b = m := by
      by_contra different
      exact removed (Finset.mem_sdiff.mpr ⟨old, by simpa using different⟩)
    subst b
    exact highest.2 (M.portAtom p) oldFocus
      (M.precedes_of_ovParent path (M.ovParent_of_ovParentIn child))
  have topAfter : M.NoCTopFixedEndIn (U.afterFreeCut {m}).state
      ((U.afterFreeCut {m}).upper \ (F \ {m})) := by
    intro p memberAfter kind side fixed
    obtain ⟨upperAfter, outside⟩ := Finset.mem_sdiff.mp memberAfter
    obtain ⟨oldUpper, alive⟩ := Finset.mem_inter.mp upperAfter
    have notCut := (Finset.mem_sdiff.mp alive).2
    have notFocus : M.portAtom p ∉ F := fun focus => outside (Finset.mem_sdiff.mpr ⟨focus, notCut⟩)
    obtain ⟨b, old, removed, parent, _, _, _⟩ :=
      M.exists_cut_ovParent_of_newlyFixed_top path Finset.sdiff_subset kind side alive
        (noTop p (Finset.mem_sdiff.mpr ⟨oldUpper, notFocus⟩) kind side) fixed
    have equal : b = m := by
      by_contra different
      exact removed (Finset.mem_sdiff.mpr ⟨old, by simpa using different⟩)
    subst b
    exact notFocus (closed m highest.1 (M.portAtom p) oldUpper parent)
  have lowerAfter : M.NoCBottomFixedEndIn (U.afterFreeCut {m}).state (U.afterFreeCut {m}).lower := by
    have law := p1218_noBottom_erase_upper path noReverse lowerNoBottom member
    change M.NoCBottomFixedEndIn (U.state \ {m}) (U.lower ∩ (U.state \ {m}))
    rw [p1218_inter_sdiff_singleton_eq_erase (proposition1217_lower_subset_state U)]
    simpa only [Finset.sdiff_singleton_eq_erase] using law
  refine ⟨?_, ?_, bottomAfter, topAfter, lowerAfter⟩
  · intro a ha
    obtain ⟨focus, notCut⟩ := Finset.mem_sdiff.mp ha
    exact Finset.mem_inter.mpr ⟨focusSubset focus,
      Finset.mem_sdiff.mpr ⟨proposition1217_upper_subset_state U (focusSubset focus), notCut⟩⟩
  · intro a ha b hb child
    exact Finset.mem_sdiff.mpr
      ⟨closed a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_inter.mp hb).1
        (p1218_ovParentIn_mono Finset.sdiff_subset child),
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp hb).2).2⟩

/-- Removing a degree-two lower atom also preserves the upper focus
geometry. The lower and focus regions are combined for the degree-two
no-bottom lemma, so lower cuts cannot silently create upper bottom ends. -/
theorem proposition132UpperPhaseGeometry.erase_lower_degreeTwo
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts)
    {U : M.proposition1217UD} {F : Finset M.Atom}
    (inv : M.proposition132UpperPhaseGeometry U F)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {k : M.Atom} (lower : k ∈ U.lower) (degree : M.degreeIn U.state k = 2) :
    M.proposition132UpperPhaseGeometry (U.afterFreeCut {k}) (F \ {k}) := by
  classical
  have combinedSubset : F ∪ U.lower ⊆ U.state := by
    intro a member
    exact (Finset.mem_union.mp member).elim
      (fun focus => proposition1217_upper_subset_state U (inv.focus_subset focus))
      (fun lower => proposition1217_lower_subset_state U lower)
  have combinedBottom : M.NoCBottomFixedEndIn U.state (F ∪ U.lower) := by
    intro p member kind side
    exact (Finset.mem_union.mp member).elim
      (fun h => inv.noBottom p h kind side) (fun h => inv.lowerNoBottom p h kind side)
  have afterBottom := M.opt1NoCBottomFixedEndIn_erase path acyclic regular top bottom
    combinedSubset (Finset.mem_union_right F lower) degree combinedBottom
  rw [← Finset.sdiff_singleton_eq_erase] at afterBottom
  apply inv.after_cut
  · intro p member kind side
    obtain ⟨focus, notCut⟩ := Finset.mem_sdiff.mp member
    apply afterBottom p (Finset.mem_erase.mpr ⟨?_, Finset.mem_union_left _ focus⟩) kind side
    exact fun equal => notCut (Finset.mem_singleton.mpr equal)
  · intro p member kind side fixed
    obtain ⟨upperAfter, outside⟩ := Finset.mem_sdiff.mp member
    obtain ⟨oldUpper, alive⟩ := Finset.mem_inter.mp upperAfter
    have notCut := (Finset.mem_sdiff.mp alive).2
    have notFocus : M.portAtom p ∉ F := fun focus => outside (Finset.mem_sdiff.mpr ⟨focus, notCut⟩)
    obtain ⟨b, old, removed, parent, _, _, _⟩ :=
      M.exists_cut_ovParent_of_newlyFixed_top path Finset.sdiff_subset kind side alive
        (inv.noTop p (Finset.mem_sdiff.mpr ⟨oldUpper, notFocus⟩) kind side) fixed
    have equal : b = k := by
      by_contra different
      exact removed (Finset.mem_sdiff.mpr ⟨old, by simpa using different⟩)
    subst b
    exact p1218_not_ovParentIn_lower_upper path noReverse lower oldUpper parent
  · intro p member kind side
    obtain ⟨oldLower, alive⟩ := Finset.mem_inter.mp member
    apply afterBottom p (Finset.mem_erase.mpr ⟨?_, Finset.mem_union_right _ oldLower⟩) kind side
    exact fun equal => (Finset.mem_sdiff.mp alive).2 (Finset.mem_singleton.mpr equal)

end Boltzmann.Molecule.RawIncidence

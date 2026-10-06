module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoFirstRun

/-!
# The actual local invariant of a fixed-focus lower phase

The phase retains its original live focus and intersects it with the
surviving state. Its useful closure is under actual lower ov-parents in
the current whole state. This closure persists under restriction because
an intact segment in a smaller state was intact in the larger state.

The first-cut theorem supplies the local fixed-end conditions. No
canonical remainder, global lower no-bottom condition, or ambient
ancestor characterization is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- The local geometry and fixed-end conditions for the remaining part of
one fixed focus. All port forms and ov-relations are read in the whole S. -/
structure proposition1218StageTwoPhaseInvariant (M : RawIncidence)
    (S L F : Finset M.Atom) : Prop where
  lower_subset : L ⊆ S
  focus_subset : F ⊆ L
  closed : ∀ m ∈ F, ∀ a ∈ L, M.OvParentIn S a m → a ∈ F
  noTop : M.NoCTopFixedEndIn S F
  noBottom : M.NoCBottomFixedEndIn S (L \ F)

/-- Actual ov-parenthood in a smaller state lifts to the larger state. -/
theorem p1218_ovParentIn_mono {S T : Finset M.Atom} (subset : T ⊆ S)
    {a b : M.Atom} (parent : M.OvParentIn T a b) : M.OvParentIn S a b := by
  obtain ⟨p, atom, side, intact, ne, sees⟩ := parent
  exact ⟨p, atom, side, intact.mono subset, ne, sees⟩

/-- The original focus remains closed under actual lower ov-parents in
any smaller whole state. The deleted anchor is never used to recompute F. -/
theorem p1218_original_focus_closed
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {n : M.Atom} {T : Finset M.Atom} (subset : T ⊆ U.state) :
    ∀ m ∈ M.proposition1218StageTwoLiveFocus U.state U.lower n ∩ T,
      ∀ a ∈ U.lower ∩ T, M.OvParentIn T a m →
        a ∈ M.proposition1218StageTwoLiveFocus U.state U.lower n ∩ T := by
  intro m hm a ha parent
  exact Finset.mem_inter.mpr ⟨p1218_focus_of_ovParentIn hpath hno
    (Finset.mem_inter.mp hm).1 (Finset.mem_inter.mp ha).1
    (p1218_ovParentIn_mono subset parent), (Finset.mem_inter.mp ha).2⟩

/-- Restriction preserves the structural clauses; step-specific port
arguments supply the two displayed fixed-end clauses. -/
theorem proposition1218StageTwoPhaseInvariant.after_cut
    {S L F B : Finset M.Atom}
    (inv : M.proposition1218StageTwoPhaseInvariant S L F)
    (fixed : M.NoCTopFixedEndIn (S \ B) (F \ B) ∧
      M.NoCBottomFixedEndIn (S \ B) ((L \ B) \ (F \ B))) :
    M.proposition1218StageTwoPhaseInvariant (S \ B) (L \ B) (F \ B) := by
  refine ⟨?_, ?_, ?_, fixed.1, fixed.2⟩
  · intro a ha
    exact Finset.mem_sdiff.mpr ⟨inv.lower_subset (Finset.mem_sdiff.mp ha).1,
      (Finset.mem_sdiff.mp ha).2⟩
  · intro a ha
    exact Finset.mem_sdiff.mpr ⟨inv.focus_subset (Finset.mem_sdiff.mp ha).1,
      (Finset.mem_sdiff.mp ha).2⟩
  · intro m hm a ha parent
    exact Finset.mem_sdiff.mpr ⟨inv.closed m (Finset.mem_sdiff.mp hm).1
      a (Finset.mem_sdiff.mp ha).1 (p1218_ovParentIn_mono Finset.sdiff_subset parent),
      (Finset.mem_sdiff.mp ha).2⟩

/-- The actual first-cut remainder produces the phase invariant internally. -/
theorem proposition1218_stageTwo_phaseInvariant_after_firstCut
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    {A B : Finset M.Atom} {n : M.Atom}
    (selection : M.proposition1218StageTwoInitialSelection U A n)
    (cut : M.proposition1218StageTwoFirstCut U n B) :
    M.proposition1218StageTwoPhaseInvariant (U.state \ B) (U.lower \ B)
      (M.proposition1218StageTwoLiveFocus U.state U.lower n \ B) := by
  classical
  have fixed := proposition1218_stageTwo_firstCut_mono hpath hacyclic hreg
    htop hbottom canonical selection cut
  refine ⟨?_, ?_, ?_, fixed.1, fixed.2⟩
  · intro a ha
    exact Finset.mem_sdiff.mpr ⟨proposition1217_lower_subset_state U
      (Finset.mem_sdiff.mp ha).1, (Finset.mem_sdiff.mp ha).2⟩
  · intro a ha
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).1,
      (Finset.mem_sdiff.mp ha).2⟩
  · intro m hm a ha parent
    exact Finset.mem_sdiff.mpr ⟨p1218_focus_of_ovParentIn hpath canonical.1.2.2.2.2
      (Finset.mem_sdiff.mp hm).1 (Finset.mem_sdiff.mp ha).1
      (p1218_ovParentIn_mono Finset.sdiff_subset parent), (Finset.mem_sdiff.mp ha).2⟩

/-- Once the fixed focus is exhausted, its local complement is the whole
remaining lower layer. This is a derived end-of-phase property. -/
theorem proposition1218StageTwoPhaseInvariant.noBottom_of_focus_empty
    {S L F : Finset M.Atom}
    (inv : M.proposition1218StageTwoPhaseInvariant S L F) (empty : F = ∅) :
    M.NoCBottomFixedEndIn S L := by
  simpa only [empty, Finset.sdiff_empty] using inv.noBottom

end Boltzmann.Molecule.RawIncidence

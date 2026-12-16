module

public import Boltzmann.Molecule.Cutting.Prop1218MainudAnchor

/-!
# MAINUD MONO through a highest upper cut and arbitrary lower repair

The descendant focus and anchor remain fixed during the phase. An actual
highest upper removal cannot create a bottom fixed end in the strict focus,
and its upper children stay strictly inside that same original live focus.
Additional lower removals are protected by the fixed source X0/X1 labels
and no-reverse condition. Thus the whole actual (3)--(5) endpoint preserves
both upper MONO regions, independently of how many lower repairs occur.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- A highest remaining atom of the frozen actual upper focus, followed
by any lower removals, preserves both original upper MONO regions. The
hypotheses concern source incidence, actual deleted atoms and the current
fixed-end geometry; no output degree or endpoint certificate is assumed. -/
theorem p1218_mainud_highest_lower_cut_mono
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    {origin base : M.proposition1217UD}
    (source : base.state ⊆ origin.state) (upper : base.upper ⊆ origin.upper)
    (noReverse : ∀ a ∈ origin.lower, ∀ b ∈ origin.upper, ¬ M.Parent a b)
    {S T : Finset M.Atom} (current : S ⊆ base.state) (subset : T ⊆ S)
    {n p : M.Atom}
    (highest : M.IsHighestIn (M.proposition1218MainudFocus base n ∩ S) p)
    (removed : S \ T ⊆ insert p origin.lower)
    (avoid : ∀ a ∈ M.proposition1218MainudFocus base n \ {n},
      a ∉ M.proposition1218MainudX0 origin ∪ M.proposition1218MainudX1 origin)
    (noBottom : M.NoCBottomFixedEndIn S ((M.proposition1218MainudFocus base n \ {n}) ∩ S))
    (noTop : M.NoCTopFixedEndIn S ((base.upper \ (M.proposition1218MainudFocus base n \ {n})) ∩ S)) :
    M.NoCBottomFixedEndIn T ((M.proposition1218MainudFocus base n \ {n}) ∩ T) ∧
      M.NoCTopFixedEndIn T ((base.upper \ (M.proposition1218MainudFocus base n \ {n})) ∩ T) := by
  classical
  have pFocus := (Finset.mem_inter.mp highest.1).1
  constructor
  · intro port member kind side fixed
    obtain ⟨inStrict, alive⟩ := Finset.mem_inter.mp member
    have inFocus := (Finset.mem_sdiff.mp inStrict).1
    have inUpper := (Finset.mem_inter.mp inFocus).1
    have old := noBottom port (Finset.mem_inter.mpr ⟨inStrict, subset alive⟩) kind side
    obtain ⟨b, original, gone, child, _, _, _⟩ :=
      M.exists_cut_ovChild_of_newlyFixed_bottom path subset kind side alive old fixed
    rcases Finset.mem_insert.mp (removed (Finset.mem_sdiff.mpr ⟨original, gone⟩)) with equal | lower
    · subst b
      exact highest.2 (M.portAtom port) (Finset.mem_inter.mpr ⟨inFocus, subset alive⟩)
        (M.precedes_of_ovParent path (M.ovParent_of_ovParentIn child))
    · exact avoid _ inStrict (p1218_mainud_lower_child_mem_fixed_sets (upper inUpper) kind lower
        (p1218_ovParentIn_mono (current.trans source) child))
  · intro port member kind side fixed
    obtain ⟨outside, alive⟩ := Finset.mem_inter.mp member
    obtain ⟨inUpper, notStrict⟩ := Finset.mem_sdiff.mp outside
    have old := noTop port (Finset.mem_inter.mpr ⟨outside, subset alive⟩) kind side
    obtain ⟨b, original, gone, parent, _, _, _⟩ :=
      M.exists_cut_ovParent_of_newlyFixed_top path subset kind side alive old fixed
    rcases Finset.mem_insert.mp (removed (Finset.mem_sdiff.mpr ⟨original, gone⟩)) with equal | lower
    · subst b
      have originalParent := p1218_ovParentIn_mono current parent
      have inLiveFocus := p1218_stageFive_focus_of_ovChildIn path
        (Finset.mem_inter.mp pFocus).2 originalParent
      have chain := (Finset.mem_filter.mp (Finset.mem_inter.mp pFocus).2).2
      have down := p1218_liveDown_of_ovParentIn path originalParent
      have strict : Relation.TransGen (M.proposition1218LiveParent base.state) n (M.portAtom port) := by
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp chain with equal | before
        · simpa only [equal] using down
        · exact Relation.TransGen.trans before down
      have different : M.portAtom port ≠ n := by
        intro equal
        have order := p1218_precedes_of_liveDown strict
        exact acyclic n (equal ▸ order)
      exact notStrict (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨inUpper, inLiveFocus⟩,
        by simpa using different⟩)
    · exact p1218_not_ovParentIn_lower_upper path noReverse lower (upper inUpper)
        (p1218_ovParentIn_mono (current.trans source) parent)

end Boltzmann.Molecule.RawIncidence

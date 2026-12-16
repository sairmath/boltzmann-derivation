module

public import Boltzmann.Molecule.Cutting.Prop1218MainudHighestCycle

/-!
# Frozen MAINUD focus geometry limits all later highest degrees

The last bond on the frozen live path gives an upper parent of every
non-anchor atom. Highest selection forces that parent to have been cut,
so the selected degree is at most three. A surviving anchor is necessarily
the highest choice; after the first choice, no phase can spend a second
anchor contribution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- An actual highest surviving non-anchor atom of the frozen upper focus
has a broken original parent port, even when its original live path has
subsequently been broken in several places. -/
theorem p1218_mainud_highest_nonanchor_degree_le_three
    (path : M.LinePathWellFormed) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) {base : M.proposition1217UD}
    (noReverse : ∀ a ∈ base.lower, ∀ b ∈ base.upper, ¬ M.Parent a b)
    {S : Finset M.Atom} {n p : M.Atom} (different : p ≠ n)
    (highest : M.IsHighestIn (M.proposition1218MainudFocus base n ∩ S) p) :
    M.degreeIn S p ≤ 3 := by
  classical
  obtain ⟨inFocus, _⟩ := Finset.mem_inter.mp highest.1
  obtain ⟨inUpper, liveFocus⟩ := Finset.mem_inter.mp inFocus
  have chain := (Finset.mem_filter.mp liveFocus).2
  rcases Relation.ReflTransGen.cases_tail chain with equal | ⟨c, initialPath, edge⟩
  · exact False.elim (different equal)
  · have cState := (M.p1218_mem_of_liveParent edge).1
    have cUpper : c ∈ base.upper := by
      have parts : c ∈ base.upper ∪ base.lower := base.union_eq.symm ▸ cState
      rcases Finset.mem_union.mp parts with hu | hl
      · exact hu
      · exact False.elim (noReverse c hl p inUpper (M.p1218_parent_of_liveParent edge))
    have missing : c ∉ S := by
      intro cAlive
      have inFocusC : c ∈ M.proposition1218MainudFocus base n :=
        Finset.mem_inter.mpr ⟨cUpper, Finset.mem_filter.mpr ⟨cState, initialPath⟩⟩
      exact highest.2 c (Finset.mem_inter.mpr ⟨inFocusC, cAlive⟩)
        (p1218_precedes_of_liveDown (Relation.TransGen.single edge))
    obtain ⟨e, _, via⟩ := edge
    obtain ⟨port, owner, _, portEdge⟩ := M.exists_port_of_edgeAtAtomOnSide via.2.2
    apply M.degreeIn_le_three_of_broken path top bottom owner
    intro intact
    apply missing
    apply intact
    rw [portEdge]
    exact (M.r106_mem_segmentAtoms_of_parentVia via).1

/-- If the frozen anchor survives, every actual highest focus selection
is precisely that anchor. This is a property of the original live path,
not a requirement on the later surviving path. -/
theorem p1218_mainud_highest_eq_anchor_of_alive
    {base : M.proposition1217UD} {S : Finset M.Atom} {n p : M.Atom}
    (anchor : n ∈ base.upper) (alive : n ∈ S)
    (highest : M.IsHighestIn (M.proposition1218MainudFocus base n ∩ S) p) : p = n := by
  classical
  have chain := (Finset.mem_filter.mp
    (Finset.mem_inter.mp (Finset.mem_inter.mp highest.1).1).2).2
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp chain with equal | strict
  · exact equal
  · have nFocus : n ∈ M.proposition1218MainudFocus base n :=
      Finset.mem_inter.mpr ⟨anchor, Finset.mem_filter.mpr
        ⟨proposition1217_upper_subset_state base anchor, Relation.ReflTransGen.refl⟩⟩
    exact False.elim (highest.2 n (Finset.mem_inter.mpr ⟨nFocus, alive⟩)
      (p1218_precedes_of_liveDown strict))

end Boltzmann.Molecule.RawIncidence

module

public import Boltzmann.Molecule.Cutting.Prop1218MainudUpperTwo

/-!
# Source geometry for actual MAINUD upper degree-two cleanup

A displayed no-C-top carrier has whole-state degrees between two and four,
including its O-atoms. Removing one of its degree-two atoms preserves that
no-top condition: a new top fixed end would make the removed atom an intact
ov-parent, which would force its original degree to be at least three.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Local no-top geometry bounds the actual whole-state degree, with
regularity supplying the O-atom bound. No all-C assumption is used. -/
theorem p1218_noTop_carrier_degree_bounds
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {S L : Finset M.Atom} (inside : L ⊆ S) (noTop : M.NoCTopFixedEndIn S L)
    {p : M.Atom} (hp : p ∈ L) : 2 ≤ M.degreeIn S p ∧ M.degreeIn S p ≤ 4 := by
  classical
  have atLeast : 2 ≤ M.degreeIn S p := by
    cases kind : M.atomKind p with
    | C =>
        have ports : M.topPortsAt p ⊆ M.nonFixedPortsIn S p := by
          intro r member
          obtain ⟨owner, side⟩ := (M.mem_topPortsAt p r).mp member
          exact (M.mem_nonFixedPortsIn S p r).mpr ⟨owner,
            noTop r (owner.symm ▸ hp) (by rwa [owner]) side⟩
        have count := Finset.card_le_card ports
        rw [M.card_topPortsAt top p] at count
        exact count
    | O =>
        have noBottom : M.NoCBottomFixedEndIn S {p} := by
          intro r member isC
          have owner := Finset.mem_singleton.mp member
          have pC : M.atomKind p = .C := owner ▸ isC
          rw [kind] at pC
          cases pC
        exact M.opt1_two_le_degreeIn path acyclic regular top bottom (inside hp)
          (Finset.mem_singleton_self p) noBottom
  have sum := M.degreeIn_add_card_fixedPortsIn top bottom S p
  exact ⟨atLeast, by omega⟩

/-- Deleting a degree-two member preserves no C-top fixed ends on the
remaining displayed carrier, even when the rest of the whole state has
no such condition. This is the actual upper cleanup geometry. -/
theorem p1218_noTop_two_cut
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {S L : Finset M.Atom} (inside : L ⊆ S) (noTop : M.NoCTopFixedEndIn S L)
    {p : M.Atom} (hp : p ∈ L) (two : M.degreeIn S p = 2) :
    M.NoCTopFixedEndIn (S \ {p}) (L \ {p}) := by
  classical
  intro port member kind side fixed
  obtain ⟨inL, notCut⟩ := Finset.mem_sdiff.mp member
  have alive : M.portAtom port ∈ S \ {p} := Finset.mem_sdiff.mpr ⟨inside inL, notCut⟩
  obtain ⟨b, original, gone, parent, _, _, _⟩ :=
    M.exists_cut_ovParent_of_newlyFixed_top path Finset.sdiff_subset kind side alive
      (noTop port inL kind side) fixed
  have equal : b = p := by
    by_contra different
    exact gone (Finset.mem_sdiff.mpr ⟨original, by simpa using different⟩)
  subst b
  have parentNoTop : M.NoCTopFixedEndIn S {p} := noTop.mono (Finset.singleton_subset_iff.mpr hp)
  have bound := p1218_noTop_ovParent_degree_ge_three path acyclic regular noTwo top bottom
    parentNoTop parent
  omega

end Boltzmann.Molecule.RawIncidence

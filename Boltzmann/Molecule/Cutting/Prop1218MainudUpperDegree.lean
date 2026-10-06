module

public import Boltzmann.Molecule.Cutting.Prop1218MainudUpperPairShape

/-!
# A MAINUD upper atom meeting lower cannot have degree two

At a C-parent the complementary no-top condition leaves both top ports
nonfixed, and the intact child segment supplies a third nonfixed port.
At an O-parent, deleting the child loses exactly one degree, while regularity
keeps every surviving O-atom at degree at least two. This handles both atom
kinds without an all-C reduction or an assumed selected-degree bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- A no-C-top atom with an intact ov-child has degree at least three.
The O case uses the exact singleton degree law and general regularity. -/
theorem p1218_noTop_ovParent_degree_ge_three
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {S : Finset M.Atom} {p q : M.Atom}
    (noTop : M.NoCTopFixedEndIn S {p}) (parent : M.OvParentIn S p q) :
    3 ≤ M.degreeIn S p := by
  classical
  have pState := (M.mem_of_ovParentIn parent).1
  obtain ⟨r, owner, side, intact, different, sees⟩ := parent
  cases kind : M.atomKind p with
  | C =>
      have nonfixed : M.portForm S r ≠ .nonemptyEnd .fixed :=
        M.portForm_ne_fixed_on_segment path regular intact (M.portAtom_mem_segmentAtoms r)
          (M.mem_segmentAtoms_of_seesAtom sees) (by rw [owner]; exact different.symm)
          (M.sameMaximalOvSegment_refl _)
      have notTop : r ∉ M.topPortsAt p := by
        intro member
        have topSide := ((M.mem_topPortsAt p r).mp member).2
        rw [side] at topSide
        cases topSide
      have ports : insert r (M.topPortsAt p) ⊆ M.nonFixedPortsIn S p := by
        intro z member
        rcases Finset.mem_insert.mp member with rfl | isTop
        · exact (M.mem_nonFixedPortsIn S p z).mpr ⟨owner, nonfixed⟩
        · obtain ⟨zOwner, zSide⟩ := (M.mem_topPortsAt p z).mp isTop
          exact (M.mem_nonFixedPortsIn S p z).mpr ⟨zOwner,
            noTop z (Finset.mem_singleton.mpr zOwner) (by rwa [zOwner]) zSide⟩
      have count := Finset.card_le_card ports
      rw [Finset.card_insert_of_notMem notTop, M.card_topPortsAt top p] at count
      exact count
  | O =>
      have alive : p ∈ S.erase q := Finset.mem_erase.mpr ⟨different.symm, pState⟩
      have noBottomAfter : M.NoCBottomFixedEndIn (S.erase q) {p} := by
        intro z member isC
        have equal := Finset.mem_singleton.mp member
        have pC : M.atomKind p = .C := equal ▸ isC
        rw [kind] at pC
        cases pC
      have atLeastTwo := M.opt1_two_le_degreeIn path acyclic regular top bottom alive
        (Finset.mem_singleton_self p) noBottomAfter
      have drop := M.degreeIn_erase_of_ovAdjacentIn path acyclic regular noTwo pState different.symm
        (Or.inl ⟨r, owner, side, intact, different, sees⟩)
      omega

/-- Under the actual MAINUD fixed-label and upper MONO source conditions,
any selected upper atom with a lower ov-neighbour has degree at least three.
Consequently degree-two upper choices have no lower pair branch. -/
theorem p1218_mainud_upper_lower_neighbour_degree_ge_three
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {origin current : M.proposition1217UD}
    (source : current.state ⊆ origin.state)
    (upper : current.upper ⊆ origin.upper) (lower : current.lower ⊆ origin.lower)
    (noReverse : ∀ a ∈ origin.lower, ∀ b ∈ origin.upper, ¬ M.Parent a b)
    {F : Finset M.Atom}
    (avoid : ∀ a ∈ F, a ∉ M.proposition1218MainudX0 origin ∪ M.proposition1218MainudX1 origin)
    (noTop : M.NoCTopFixedEndIn current.state (current.upper \ F))
    {p q : M.Atom} (hp : p ∈ current.upper) (hq : q ∈ current.lower)
    (near : M.proposition1218OvAdjacentIn current.state p q) :
    3 ≤ M.degreeIn current.state p := by
  obtain ⟨parent, parentNoTop⟩ := p1218_mainud_upper_lower_pair_parent_noTop path
    source upper lower noReverse avoid noTop hp hq near
  exact p1218_noTop_ovParent_degree_ge_three path acyclic regular noTwo top bottom parentNoTop parent

end Boltzmann.Molecule.RawIncidence

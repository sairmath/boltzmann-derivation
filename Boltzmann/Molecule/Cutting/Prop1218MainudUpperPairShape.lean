module

public import Boltzmann.Molecule.Cutting.Prop1218MainudCycleMono

/-!
# MAINUD upper/lower pairs have the original 33A shape

A C-atom in the strict upper focus cannot have a lower ov-child, since
that would put it in the fixed original X0/X1 labels avoided by the focus.
Every upper/lower pair therefore has a parent with no C-top fixed end:
for C parents this is the complementary MONO condition, and for O parents
the condition is vacuous. The original degree-two splitting test gives 33A.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The fixed-label exclusion and local upper no-top condition supply
no C-top fixed end at every actual upper endpoint with a lower neighbour.
The downward ov-parent direction is derived from the original UD condition. -/
theorem p1218_mainud_upper_lower_pair_parent_noTop
    (path : M.LinePathWellFormed) {origin current : M.proposition1217UD}
    (source : current.state ⊆ origin.state)
    (upper : current.upper ⊆ origin.upper) (lower : current.lower ⊆ origin.lower)
    (noReverse : ∀ a ∈ origin.lower, ∀ b ∈ origin.upper, ¬ M.Parent a b)
    {F : Finset M.Atom}
    (avoid : ∀ a ∈ F, a ∉ M.proposition1218MainudX0 origin ∪ M.proposition1218MainudX1 origin)
    (noTop : M.NoCTopFixedEndIn current.state (current.upper \ F))
    {p q : M.Atom} (hp : p ∈ current.upper) (hq : q ∈ current.lower)
    (near : M.proposition1218OvAdjacentIn current.state p q) :
    M.OvParentIn current.state p q ∧ M.NoCTopFixedEndIn current.state {p} := by
  classical
  have parent : M.OvParentIn current.state p q := near.resolve_right (fun reversed =>
    p1218_not_ovParentIn_lower_upper path noReverse (lower hq) (upper hp)
      (p1218_ovParentIn_mono source reversed))
  refine ⟨parent, ?_⟩
  intro port member kind side fixed
  have owner := Finset.mem_singleton.mp member
  have pKind : M.atomKind p = .C := owner ▸ kind
  have notFocus : p ∉ F := fun inF => avoid p inF
    (p1218_mainud_lower_child_mem_fixed_sets (upper hp) pKind (lower hq)
      (p1218_ovParentIn_mono source parent))
  exact noTop port (Finset.mem_sdiff.mpr ⟨owner.symm ▸ hp,
    fun inF => notFocus (owner ▸ inF)⟩) kind side fixed

/-- An actual degree-three upper/lower pair in the MAINUD MONO regions
is an original 33A, not merely an unclassified 33. Its no-top witness and
orientation follow from fixed source labels and the actual lower neighbour. -/
theorem p1218_mainud_upper_pair_thirtyThreeA
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    {origin current : M.proposition1217UD}
    (source : current.state ⊆ origin.state)
    (upper : current.upper ⊆ origin.upper) (lower : current.lower ⊆ origin.lower)
    (noReverse : ∀ a ∈ origin.lower, ∀ b ∈ origin.upper, ¬ M.Parent a b)
    {F : Finset M.Atom}
    (avoid : ∀ a ∈ F, a ∉ M.proposition1218MainudX0 origin ∪ M.proposition1218MainudX1 origin)
    (noTop : M.NoCTopFixedEndIn current.state (current.upper \ F))
    {p q : M.Atom} (hp : p ∈ current.upper) (hq : q ∈ current.lower)
    (near : M.proposition1218OvAdjacentIn current.state p q)
    (pThree : M.degreeIn current.state p = 3) (qThree : M.degreeIn current.state q = 3) :
    M.PieceIsThirtyThreeA current.state {p, q} := by
  obtain ⟨parent, parentNoTop⟩ := p1218_mainud_upper_lower_pair_parent_noTop path
    source upper lower noReverse avoid noTop hp hq near
  exact p1218_pieceIsThirtyThreeA_of_upper_ovParent_in path acyclic regular noTwo
    parentNoTop (Finset.mem_singleton_self p) pThree qThree parent

end Boltzmann.Molecule.RawIncidence

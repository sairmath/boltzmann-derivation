module

public import Boltzmann.Molecule.Cutting.ToyDownTransport

/-!
# Actual clock orientation reversal

Locked arXiv:2408.07818v3, printed92, Proposition9.8 proof part2:
the rooted clock argument also applies to upside-down trees.

The existing `RawIncidence.toyReverse` is already a literal operation on
arbitrary raw incidence, despite its historical name. It preserves all
five identity carriers and counts, atom kinds, edge forms and fixed/free
statuses, incidence ownership and line ownership. Its only change is the
top/bottom port designation. No new reversal representation is introduced.

Its parent reversal, involution, side-end exchange and parent acyclicity
transfer are existing proved declarations. Here we supply the missing
clock-facing reflexive descendant/ancestor identities and transfer the
original at-most-one-child condition to reversed at-most-one-parent.
Empty ends, unary branches and every original identity are retained.

This is only the representation bridge for the existing rooted clock
volume theorems. It asserts no clock-reflection measure identity, dynamics,
source equality, line well-formedness, forest decomposition or counting
algorithm. No regularity or atom-kind restriction is used.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualClockOrientationReversal

private theorem reversed_parent_relation (M : RawIncidence) :
    M.toyReverse.Parent = Function.swap M.Parent := by
  funext first second
  exact propext (M.toyReverse_parent first second)

/-- A reversed descendant is exactly an original ancestor, on the same
literal atom identities and with reflexive membership included. -/
theorem isDescendant_toyReverse_iff_isAncestor
    (M : RawIncidence) (descendant root : M.Atom) :
    M.toyReverse.IsDescendant descendant root ↔ M.IsAncestor descendant root := by
  change Relation.ReflTransGen M.toyReverse.Parent root descendant ↔
    Relation.ReflTransGen M.Parent descendant root
  rw [reversed_parent_relation]
  exact Relation.reflTransGen_swap

/-- The converse reflexive carrier identity, with no acyclicity premise. -/
theorem isAncestor_toyReverse_iff_isDescendant
    (M : RawIncidence) (ancestor root : M.Atom) :
    M.toyReverse.IsAncestor ancestor root ↔ M.IsDescendant ancestor root := by
  change Relation.ReflTransGen M.toyReverse.Parent ancestor root ↔
    Relation.ReflTransGen M.Parent root ancestor
  rw [reversed_parent_relation]
  exact Relation.reflTransGen_swap

/-- The actual finite descendant carrier in reversed orientation is the
original ancestor carrier. In particular their cardinalities and all
finite products over these carriers transport by this literal equality. -/
theorem descendantsOf_toyReverse_eq_ancestorsOf
    (M : RawIncidence) (root : M.Atom) :
    M.toyReverse.descendantsOf root = M.ancestorsOf root := by
  classical
  ext atom
  rw [M.toyReverse.mem_descendantsOf, M.mem_ancestorsOf]
  exact isDescendant_toyReverse_iff_isAncestor M atom root

/-- The reversed ancestor carrier is the original descendant carrier. -/
theorem ancestorsOf_toyReverse_eq_descendantsOf
    (M : RawIncidence) (root : M.Atom) :
    M.toyReverse.ancestorsOf root = M.descendantsOf root := by
  classical
  ext atom
  rw [M.toyReverse.mem_ancestorsOf, M.mem_descendantsOf]
  exact isAncestor_toyReverse_iff_isDescendant M atom root

/-- The original upside-down-tree uniqueness condition is exactly the
one-parent hypothesis needed by the rooted clock-volume argument after
reversal. Acyclicity is separately supplied by the existing
`RawIncidence.toyReverse_parentAcyclic`, without any new hypothesis. -/
theorem oneParent_toyReverse_of_oneChild
    (M : RawIncidence)
    (oneChild : ∀ {parent first second : M.Atom},
      M.Parent parent first → M.Parent parent second → first = second) :
    ∀ {child first second : M.toyReverse.Atom},
      M.toyReverse.Parent first child → M.toyReverse.Parent second child →
        first = second := by
  intro child first second firstParent secondParent
  exact oneChild ((M.toyReverse_parent first child).mp firstParent)
    ((M.toyReverse_parent second child).mp secondParent)

end Boltzmann.Molecule.ActualClockOrientationReversal

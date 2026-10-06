module

public import Boltzmann.Molecule.Section15TransversalOriented

/-!
# Section 15: order convexity of the actual upper closure

Locked source: arXiv:2408.07818v3, Proposition 15.1 case (2), printed
page 186, applying Proposition 15.2 to the literal `XPlus(A)`.
Transversal sets are convex for the original parent-generated order.
The upper closure itself has a constructed transversal decomposition,
so its required particle-line convexity will not be a new hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence} {A : Finset M.Atom}

/-- A child of the lower complement remains in that same original part. -/
theorem Section15TransversalWitness.minus_child
    (w : M.Section15TransversalWitness A) {a b : M.Atom}
    (ha : a ∈ w.minus) (parent : M.Parent a b) : b ∈ w.minus := by
  by_cases hb : b ∈ A
  · exact False.elim (w.minus_not_parent a ha b (Finset.mem_union_left _ hb) parent)
  rcases w.mem_plus_or_minus hb with plus | minus
  · exact False.elim (w.minus_not_parent a ha b (Finset.mem_union_right _ plus) parent)
  · exact minus

/-- A child of the base or lower complement cannot enter the upper part. -/
theorem Section15TransversalWitness.base_minus_child
    (w : M.Section15TransversalWitness A) {a b : M.Atom}
    (ha : a ∈ A ∪ w.minus) (parent : M.Parent a b) : b ∈ A ∪ w.minus := by
  rcases Finset.mem_union.mp ha with base | minus
  · by_cases hb : b ∈ A
    · exact Finset.mem_union_left _ hb
    rcases w.mem_plus_or_minus hb with plus | lower
    · exact False.elim (w.base_not_parent a base b plus parent)
    · exact Finset.mem_union_right _ lower
  · exact Finset.mem_union_right _ (w.minus_child minus parent)

/-- The original parent order cannot exit a transversal set and reenter it.
This is stronger than convexity restricted to one particle line. -/
theorem Section15TransversalWitness.orderConvex
    (w : M.Section15TransversalWitness A) {first middle last : M.Atom}
    (firstIn : first ∈ A) (lastIn : last ∈ A)
    (before : M.Precedes first middle) (after : M.Precedes middle last) : middle ∈ A := by
  have middleRegion : middle ∈ A ∪ w.minus := by
    clear before
    change Relation.TransGen M.Parent last middle at after
    induction after with
    | single edge => exact w.base_minus_child (Finset.mem_union_left _ lastIn) edge
    | tail _ edge ih => exact w.base_minus_child ih edge
  rcases Finset.mem_union.mp middleRegion with base | lower
  · exact base
  have firstLower : first ∈ w.minus := by
    clear firstIn
    change Relation.TransGen M.Parent middle first at before
    induction before with
    | single edge => exact w.minus_child lower edge
    | tail _ edge ih => exact w.minus_child ih edge
  exact False.elim (w.minus_not_mem firstLower firstIn)

/-- All children of an actual upper-closure atom lie in that closure or
the original base, using the same stage and the original two ports. -/
theorem section15XPlus_all_children (h : M.BondOrientationWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {n a : M.Atom} (member : n ∈ M.section15XPlus h A) (parent : M.Parent n a) :
    a ∈ M.section15XPlus h A ∪ A := by
  obtain ⟨q, stage⟩ := (Finset.mem_filter.mp member).2
  rcases Finset.mem_union.mp (M.section15XPlusStage_all_children h top bottom A q stage parent)
    with next | base
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, next⟩)
  · exact Finset.mem_union_right _ base

/-- A constructed transversal witness for the actual upper closure. Its
lower complement is the old base together with the old lower complement. -/
def Section15TransversalWitness.upperClosure
    (w : M.Section15TransversalWitness A) (h : M.BondOrientationWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts) :
    M.Section15TransversalWitness (M.section15XPlus h A) := by
  let U := M.section15XPlus h A
  have inside : U ⊆ w.plus := by
    intro n member
    change n ∈ M.section15XPlus h A at member
    rw [(M.section15X_oriented_eq h top bottom w).1] at member
    exact (Finset.mem_inter.mp member).2
  refine ⟨w.plus \ U, A ∪ w.minus, ?_, ?_, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro n upper lower
    have plus := (Finset.mem_sdiff.mp upper).1
    rcases Finset.mem_union.mp lower with base | minus
    · exact w.plus_not_mem plus base
    · exact Finset.disjoint_left.mp w.disjoint plus minus
  · ext n
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨_, outside⟩ | base | minus)
      · exact outside
      · intro member
        exact w.plus_not_mem (inside member) base
      · intro member
        exact Finset.disjoint_left.mp w.disjoint (inside member) minus
    · intro outside
      by_cases base : n ∈ A
      · exact Or.inr (Or.inl base)
      rcases w.mem_plus_or_minus base with plus | minus
      · exact Or.inl ⟨plus, outside⟩
      · exact Or.inr (Or.inr minus)
  · intro a lower b upper parent
    have plus : b ∈ w.plus := by
      rcases Finset.mem_union.mp upper with closure | rest
      · exact inside closure
      · exact (Finset.mem_sdiff.mp rest).1
    rcases Finset.mem_union.mp lower with base | minus
    · exact w.base_not_parent a base b plus parent
    · exact w.minus_not_parent a minus b (Finset.mem_union_right _ plus) parent
  · intro a member b upper parent
    obtain ⟨plus, outside⟩ := Finset.mem_sdiff.mp upper
    rcases Finset.mem_union.mp (M.section15XPlus_all_children h top bottom member parent)
      with closure | base
    · exact outside closure
    · exact w.plus_not_mem plus base

end
end Boltzmann.Molecule.RawIncidence

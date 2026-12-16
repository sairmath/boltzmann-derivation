module

public import Boltzmann.HardSphere.Definition57TerminalSummandCarrierGluing

/-!
# Strict order in terminal coproduct summands

This production module proves that the strict parent order is
preserved and reflected by each literal coproduct injection.  It contains
no dependent primitive-structure record.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.RawIncidence
open Definition57TerminalReconstruction

noncomputable section

/-- Strict parent order is preserved and reflected by the left coproduct
injection. The reflection follows from the fact that every union parent bond
lies wholly in one summand. -/
theorem definition57DisjointUnion_precedes_inl_iff
    (left right : RawIncidence)
    (first second : left.Atom) :
    (disjointUnion left right).Precedes
        (inlAtom left right first) (inlAtom left right second) ↔
      left.Precedes first second := by
  constructor
  · intro h
    have reflect : ∀ {upper lower : (disjointUnion left right).Atom},
        Relation.TransGen (disjointUnion left right).Parent upper lower →
        ∀ {sourceUpper sourceLower : left.Atom},
          upper = inlAtom left right sourceUpper →
          lower = inlAtom left right sourceLower →
          Relation.TransGen left.Parent sourceUpper sourceLower := by
      intro upper lower path
      induction path with
      | single parent =>
          intro sourceUpper sourceLower hUpper hLower
          rcases parent_disjointUnion_cases left right parent with
            ⟨leftUpper, leftLower, hu, hl, sourceParent⟩ |
            ⟨rightUpper, rightLower, hu, hl, sourceParent⟩
          · have upperEq : leftUpper = sourceUpper :=
              (inlAtom left right).injective (hu.symm.trans hUpper)
            have lowerEq : leftLower = sourceLower :=
              (inlAtom left right).injective (hl.symm.trans hLower)
            subst upperEq
            subst lowerEq
            exact Relation.TransGen.single sourceParent
          · exact False.elim
              (inlAtom_ne_inrAtom left right sourceUpper rightUpper
                (hUpper.symm.trans hu))
      | @tail middle lower upperMiddle middleLower ih =>
          intro sourceUpper sourceLower hUpper hLower
          rcases parent_disjointUnion_cases left right middleLower with
            ⟨leftMiddle, leftLower, hm, hl, sourceParent⟩ |
            ⟨rightMiddle, rightLower, hm, hl, sourceParent⟩
          · have lowerEq : leftLower = sourceLower :=
              (inlAtom left right).injective (hl.symm.trans hLower)
            subst lowerEq
            exact Relation.TransGen.tail
              (ih hUpper hm) sourceParent
          · exact False.elim
              (inlAtom_ne_inrAtom left right sourceLower rightLower
                (hLower.symm.trans hl))
    exact reflect h rfl rfl
  · intro h
    induction h with
    | single parent =>
        rcases parent with ⟨edge, parentVia⟩
        exact Relation.TransGen.single
          ⟨inlEdge left right edge,
            disjointUnion_parentVia_inl left right parentVia⟩
    | tail _ parent ih =>
        rcases parent with ⟨edge, parentVia⟩
        exact Relation.TransGen.tail ih
          ⟨inlEdge left right edge,
            disjointUnion_parentVia_inl left right parentVia⟩

/-- Strict parent order is preserved and reflected by the right coproduct
injection. -/
theorem definition57DisjointUnion_precedes_inr_iff
    (left right : RawIncidence)
    (first second : right.Atom) :
    (disjointUnion left right).Precedes
        (inrAtom left right first) (inrAtom left right second) ↔
      right.Precedes first second := by
  constructor
  · intro h
    have reflect : ∀ {upper lower : (disjointUnion left right).Atom},
        Relation.TransGen (disjointUnion left right).Parent upper lower →
        ∀ {sourceUpper sourceLower : right.Atom},
          upper = inrAtom left right sourceUpper →
          lower = inrAtom left right sourceLower →
          Relation.TransGen right.Parent sourceUpper sourceLower := by
      intro upper lower path
      induction path with
      | single parent =>
          intro sourceUpper sourceLower hUpper hLower
          rcases parent_disjointUnion_cases left right parent with
            ⟨leftUpper, leftLower, hu, hl, sourceParent⟩ |
            ⟨rightUpper, rightLower, hu, hl, sourceParent⟩
          · exact False.elim
              (inlAtom_ne_inrAtom left right leftUpper sourceUpper
                (hu.symm.trans hUpper))
          · have upperEq : rightUpper = sourceUpper :=
              (inrAtom left right).injective (hu.symm.trans hUpper)
            have lowerEq : rightLower = sourceLower :=
              (inrAtom left right).injective (hl.symm.trans hLower)
            subst upperEq
            subst lowerEq
            exact Relation.TransGen.single sourceParent
      | @tail middle lower upperMiddle middleLower ih =>
          intro sourceUpper sourceLower hUpper hLower
          rcases parent_disjointUnion_cases left right middleLower with
            ⟨leftMiddle, leftLower, hm, hl, sourceParent⟩ |
            ⟨rightMiddle, rightLower, hm, hl, sourceParent⟩
          · exact False.elim
              (inlAtom_ne_inrAtom left right leftLower sourceLower
                (hl.symm.trans hLower))
          · have lowerEq : rightLower = sourceLower :=
              (inrAtom left right).injective (hl.symm.trans hLower)
            subst lowerEq
            exact Relation.TransGen.tail
              (ih hUpper hm) sourceParent
    exact reflect h rfl rfl
  · intro h
    induction h with
    | single parent =>
        rcases parent with ⟨edge, parentVia⟩
        exact Relation.TransGen.single
          ⟨inrEdge left right edge,
            disjointUnion_parentVia_inr left right parentVia⟩
    | tail _ parent ih =>
        rcases parent with ⟨edge, parentVia⟩
        exact Relation.TransGen.tail ih
          ⟨inrEdge left right edge,
            disjointUnion_parentVia_inr left right parentVia⟩


end

end Boltzmann.HardSphere

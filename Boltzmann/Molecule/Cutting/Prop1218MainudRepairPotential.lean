module

public import Boltzmann.Molecule.Cutting.Prop1218MainudSinglePotential

/-!
# Actual lower repair steps decrease the original potential by their 33 count

Read the original priority-respecting pair/triple step. Its source single-
loss geometry gives the actual next invariant and boundary degrees. Each
macro removes exactly two original degree-three atoms, and its literal
elementary list has exactly one 33 piece. No replacement Run is constructed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

private theorem pair_connected {S : Finset M.Atom} {a b : M.Atom}
    (edge : M.proposition1218OvAdjacentIn S a b) :
    ∀ x y : M.AtomIn ({a, b} : Finset M.Atom),
      M.proposition1218SameOvComponentWithin S {a, b} x y := by
  classical
  have reach (x : M.AtomIn ({a, b} : Finset M.Atom)) :
      M.proposition1218SameOvComponentWithin S {a, b} x ⟨a, by simp⟩ := by
    rcases Finset.mem_insert.mp x.property with same | singleton
    · have equal : x = (⟨a, by simp⟩ : M.AtomIn ({a, b} : Finset M.Atom)) := Subtype.ext same
      rw [equal]
      exact Relation.EqvGen.refl _
    · apply Relation.EqvGen.rel
      change M.proposition1218OvAdjacentIn S x.val a
      rw [Finset.mem_singleton.mp singleton]
      exact edge.symm
  intro x y
  exact Relation.EqvGen.trans _ _ _ (reach x) (Relation.EqvGen.symm _ _ (reach y))

private theorem triple_connected {S : Finset M.Atom} {a b c : M.Atom}
    (first : M.proposition1218OvAdjacentIn S a b) (last : M.proposition1218OvAdjacentIn S b c) :
    ∀ x y : M.AtomIn ({a, b, c} : Finset M.Atom),
      M.proposition1218SameOvComponentWithin S {a, b, c} x y := by
  classical
  have reach (x : M.AtomIn ({a, b, c} : Finset M.Atom)) :
      M.proposition1218SameOvComponentWithin S {a, b, c} x ⟨b, by simp⟩ := by
    rcases Finset.mem_insert.mp x.property with same | rest
    · apply Relation.EqvGen.rel
      change M.proposition1218OvAdjacentIn S x.val b
      rw [same]
      exact first
    · rcases Finset.mem_insert.mp rest with same | singleton
      · have equal : x = (⟨b, by simp⟩ : M.AtomIn ({a, b, c} : Finset M.Atom)) := Subtype.ext same
        rw [equal]
        exact Relation.EqvGen.refl _
      · apply Relation.EqvGen.rel
        change M.proposition1218OvAdjacentIn S x.val b
        rw [Finset.mem_singleton.mp singleton]
        exact last.symm
  intro x y
  exact Relation.EqvGen.trans _ _ _ (reach x) (Relation.EqvGen.symm _ _ (reach y))

/-- Each recorded (4)--(5) step preserves the same source single-loss
invariant and lowers the actual original potential by exactly its literal
33 count. Boundary degrees and the numerical increment are proved inside. -/
theorem p1218_mainud_repair_step_potential
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {R S T : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (state : M.proposition1218LowerNearProper hbond R S)
    (step : M.proposition1218LowerRepairStep S steps T) :
    M.proposition1218LowerNearProper hbond R T ∧
      M.proposition1218MainudLowerPotential T = M.proposition1218MainudLowerPotential S -
        ((steps.countP fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) : ℤ) := by
  classical
  cases step with
  | @pair a b segment marked witness minimal =>
      obtain ⟨ha, hb, distinct, edge, aThree, bThree⟩ := marked
      have inside : ({a, b} : Finset M.Atom) ⊆ S :=
        Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
      have connected := pair_connected edge
      have boundary := p1218_lower_nearProper_pair_boundary_four path state ha hb distinct edge aThree bThree
      have next : M.proposition1218LowerNearProper hbond R (S \ {a, b}) := by
        rcases p1218_lower_nearProper_pair_has_changed state ha hb distinct edge aThree bThree with first | last
        · exact p1218_lower_nearProper_cut_connected path acyclic regular noTwo state inside connected
            ⟨a, by simp⟩ first (fun q hq => (boundary q hq).1)
        · exact p1218_lower_nearProper_cut_connected path acyclic regular noTwo state inside connected
            ⟨b, by simp⟩ last (fun q hq => (boundary q hq).1)
      have balance := p1218_mainud_connected_cut_potential path acyclic regular noTwo hbond state.proper.1
        inside (Finset.insert_nonempty _ _) connected (fun q hq => (boundary q hq).2)
      have marks : M.proposition1218StageTwoDegreeThree S S ∩ {a, b} = {a, b} := by
        apply Finset.inter_eq_right.mpr
        intro q hq
        rcases Finset.mem_insert.mp hq with equal | hq
        · subst q
          exact (p1218_mem_stageTwoDegreeThree S S a).mpr ⟨ha, aThree⟩
        · have equal := Finset.mem_singleton.mp hq
          subst q
          exact (p1218_mem_stageTwoDegreeThree S S b).mpr ⟨hb, bThree⟩
      rw [marks, Finset.card_pair distinct] at balance
      have shape := p1218_pieceIsThirtyThree_of_ovAdjacent path regular edge aThree bThree
      have count : ([(S, {a, b})].countP fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) = 1 := by
        simp [shape]
      refine ⟨next, ?_⟩
      rw [count]
      omega
  | @triple a b c noPair ha hb hc distinct first last aThree bFour cThree =>
      have inside : ({a, b, c} : Finset M.Atom) ⊆ S :=
        Finset.insert_subset_iff.mpr ⟨ha, Finset.insert_subset_iff.mpr
          ⟨hb, Finset.singleton_subset_iff.mpr hc⟩⟩
      have connected := triple_connected first last
      obtain ⟨single, pair, _, next⟩ := p1218_lower_triple_intermediate path acyclic regular noTwo
        state noPair ha hb hc distinct first last aThree bFour cThree
      let U : M.proposition1217UD := ⟨S, ∅, S, Finset.empty_union S, Finset.disjoint_empty_left S⟩
      have noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b := by
        intro _ _ q empty
        exact False.elim (Finset.notMem_empty q empty)
      have boundary : ∀ q ∈ M.proposition1218StageTwoOvBoundary S S {a, b, c}, M.degreeIn S q = 4 := by
        intro q hq
        have alive := p1218_stageTwoOvBoundary_subset S S {a, b, c} hq
        have law := p1218_boundary_degree_law path acyclic regular noTwo hbond (U := U)
          state.proper.1 noReverse inside (Finset.insert_nonempty _ _) connected alive
        change M.degreeIn (S \ {a, b, c}) q +
          (if q ∈ M.proposition1218StageTwoOvBoundary S S {a, b, c} then 1 else 0) = M.degreeIn S q at law
        rw [ite_eq_left hq] at law
        have before := p1218_lower_nearProper_degrees state q (Finset.mem_sdiff.mp alive).1
        have after := p1218_lower_nearProper_degrees next q alive
        omega
      have balance := p1218_mainud_connected_cut_potential path acyclic regular noTwo hbond state.proper.1
        inside (Finset.insert_nonempty _ _) connected boundary
      have marks : M.proposition1218StageTwoDegreeThree S S ∩ {a, b, c} = {a, c} := by
        ext q
        constructor
        · intro hq
          obtain ⟨mark, hq⟩ := Finset.mem_inter.mp hq
          rcases Finset.mem_insert.mp hq with equal | hq
          · exact Finset.mem_insert.mpr (Or.inl equal)
          · rcases Finset.mem_insert.mp hq with equal | singleton
            · have three := (p1218_mem_stageTwoDegreeThree S S q).mp mark
              rw [equal] at three
              omega
            · exact Finset.mem_insert.mpr (Or.inr singleton)
        · intro hq
          rcases Finset.mem_insert.mp hq with equal | hq
          · subst q
            exact Finset.mem_inter.mpr ⟨(p1218_mem_stageTwoDegreeThree S S a).mpr ⟨ha, aThree⟩, by simp⟩
          · have equal := Finset.mem_singleton.mp hq
            subst q
            exact Finset.mem_inter.mpr ⟨(p1218_mem_stageTwoDegreeThree S S c).mpr ⟨hc, cThree⟩, by simp⟩
      rw [marks, Finset.card_pair distinct] at balance
      have notPair : ¬ M.PieceIsThirtyThree S {a} := by
        intro shape
        have one := M.card_eq_one_of_pieceIsThree single
        have two := M.card_eq_two_of_pieceIsThirtyThree shape
        omega
      have count : ([(S, {a}), (S \ {a}, {b, c})].countP
          fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) = 1 := by simp [notPair, pair]
      refine ⟨next, ?_⟩
      rw [count]
      omega

end Boltzmann.Molecule.RawIncidence

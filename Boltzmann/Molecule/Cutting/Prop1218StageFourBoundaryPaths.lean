module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourFixedDown

/-!
# Original parent paths through a unique Stage 4 boundary

The complement of a set with one boundary bond is order-convex for genuine
original parent paths. A path with both endpoints retained cannot pass
through the removed fixed set: whichever way the unique bond points, one
side is closed under taking children. This is source graph structure for
the actual-output edge argument, not a target graph certificate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

/-- A unique boundary bond prevents an original directed parent path from
leaving the retained complement and returning to it. -/
theorem p1218_stageFour_complement_parent_convex
    (M : RawIncidence) (hbond : M.BondOrientationWellFormed)
    (A : Finset M.Atom) {e : M.BondEdge}
    (boundary : M.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e}) :
    ∀ a ∈ Aᶜ, ∀ b ∈ Aᶜ, ∀ c,
      Relation.TransGen M.Parent a c → Relation.TransGen M.Parent c b → c ∈ Aᶜ := by
  classical
  have crossing {x y : M.Atom} (parent : M.Parent x y)
      (cross : (x ∈ A ∧ y ∉ A) ∨ (x ∉ A ∧ y ∈ A)) :
      hbond.childAtom e = y := by
    obtain ⟨q, parentEq, childEq⟩ := (hbond.parent_iff_exists_bondEdge x y).mp parent
    have intact : M.SegmentIntact Finset.univ q.val := by
      intro a _
      exact Finset.mem_univ a
    have member : q ∈ M.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) := by
      apply (M.ud_mem_udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) q).mpr
      refine ⟨?_, intact⟩
      rw [← parentEq, ← childEq]
      rcases cross with ⟨inside, outside⟩ | ⟨outside, inside⟩
      · exact Or.inl ⟨inside, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, outside⟩⟩
      · exact Or.inr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, outside⟩, inside⟩
    have equal : q = e := Finset.mem_singleton.mp (boundary ▸ member)
    exact (congrArg hbond.childAtom equal).symm.trans childEq.symm
  have reach_closed (S : Finset M.Atom)
      (closed : ∀ x ∈ S, ∀ y, M.Parent x y → y ∈ S)
      {x y : M.Atom} (path : Relation.TransGen M.Parent x y) : x ∈ S → y ∈ S := by
    induction path with
    | single parent => exact fun member => closed _ member _ parent
    | tail _ parent ih => exact fun member => closed _ (ih member) _ parent
  intro a ha b hb c first last
  by_cases incoming : hbond.childAtom e ∈ A
  · have closed : ∀ x ∈ A, ∀ y, M.Parent x y → y ∈ A := by
      intro x hx y parent
      by_contra outside
      have child := crossing parent (Or.inl ⟨hx, outside⟩)
      exact outside (child ▸ incoming)
    apply Finset.mem_compl.mpr
    intro removed
    exact (Finset.mem_compl.mp hb) (reach_closed A closed last removed)
  · have closed : ∀ x ∈ Aᶜ, ∀ y, M.Parent x y → y ∈ Aᶜ := by
      intro x hx y parent
      apply Finset.mem_compl.mpr
      intro inside
      have child := crossing parent (Or.inr ⟨Finset.mem_compl.mp hx, inside⟩)
      exact incoming (child.symm ▸ inside)
    exact reach_closed Aᶜ closed first ha

end Boltzmann.Molecule.RawIncidence

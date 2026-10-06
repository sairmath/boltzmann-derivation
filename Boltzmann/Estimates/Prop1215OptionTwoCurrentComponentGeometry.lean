module

public import Boltzmann.Estimates.Prop1215OptionTwoFreeRemainder

/-!
# Geometry of the next component on the changing Option 2 carrier

A lower component is closed under taking children in a whole one-way
partition. Both it and its complement are parent-convex. Its forest and
fullness are inherited from the remaining lower set. The current printed
one-bond test to upper gives its unique actual incoming boundary bond.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

private theorem component_child_closed
    (U : M.proposition1217UD) (whole : U.state = Finset.univ)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (c : M.BondComponent U.lower) :
    ∀ a ∈ M.componentOfClass U.lower c, ∀ b, M.Parent a b → b ∈ M.componentOfClass U.lower c := by
  intro a member b parent
  obtain ⟨aLower, aClass⟩ := (M.mem_componentOfClass U.lower c a).mp member
  have bLower := p1218_lower_of_parent_in_state noReverse aLower
    (by rw [whole]; exact Finset.mem_univ b) parent
  have same := (M.bondComponentMk_eq_iff U.lower ⟨a, aLower⟩ ⟨b, bLower⟩).mpr
    (Relation.EqvGen.rel _ _ (Or.inl parent))
  exact (M.mem_componentOfClass U.lower c b).mpr ⟨bLower, same.symm.trans aClass⟩

/-- All geometric and full-degree inputs of the next fixed/free tree
branch follow from the current lower invariants. -/
theorem q1215_option2_current_component_geometry
    (hbond : M.BondOrientationWellFormed) (U : M.proposition1217UD)
    (whole : U.state = Finset.univ)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (full : M.r106IsFullIn U.state U.lower) (forest : M.IsForestIn hbond U.lower)
    (c : M.BondComponent U.lower) :
    let A := M.componentOfClass U.lower c
    A.Nonempty ∧ (∀ a b : M.AtomIn A, M.SameBondComponentWithin A a b) ∧
      (∀ a ∈ A, ∀ b ∈ A, ∀ x,
        Relation.TransGen M.Parent a x → Relation.TransGen M.Parent x b → x ∈ A) ∧
      (∀ a ∈ Aᶜ, ∀ b ∈ Aᶜ, ∀ x,
        Relation.TransGen M.Parent a x → Relation.TransGen M.Parent x b → x ∈ Aᶜ) ∧
      M.IsForestIn hbond A ∧ M.r106IsFullIn Finset.univ A := by
  classical
  intro A
  have closed := component_child_closed U whole noReverse c
  have pathClosed {a b : M.Atom} (path : Relation.TransGen M.Parent a b) : a ∈ A → b ∈ A := by
    induction path with
    | single parent => exact fun member => closed _ member _ parent
    | tail _ parent ih => exact fun member => closed _ (ih member) _ parent
  have nonempty : A.Nonempty :=
    ⟨(Quotient.out c).val, (M.mem_componentOfClass U.lower c _).mpr
      ⟨(Quotient.out c).property, Quotient.out_eq c⟩⟩
  have componentForest : M.IsForestIn hbond A := by
    have monotone := M.def128_recollisionNumber_subset_le hbond (M.componentOfClass_subset U.lower c)
    change M.recollisionNumber hbond A ≤ M.recollisionNumber hbond U.lower at monotone
    have nonnegative := M.recollisionNumber_nonneg hbond A
    unfold IsForestIn at forest ⊢
    omega
  refine ⟨nonempty, M.lemma127_isConnectedIn_componentOfClass U.lower c,
    fun _ member _ _ _ first _ => pathClosed first member, ?_, componentForest, ?_⟩
  · intro _ _ b hb x _ last
    exact Finset.mem_compl.mpr (fun member => (Finset.mem_compl.mp hb) (pathClosed last member))
  · intro a member
    rw [← whole]
    exact full _ (M.componentOfClass_subset U.lower c member)

/-- For the current lower component, the printed boundary-to-upper test
is exactly the whole actual boundary, and its one bond points into lower. -/
theorem q1215_option2_current_fixed_boundary
    (hbond : M.BondOrientationWellFormed) (U : M.proposition1217UD)
    (whole : U.state = Finset.univ)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (c : M.BondComponent U.lower)
    (one : (M.udBondsBetween hbond (M.componentOfClass U.lower c) U.upper).card = 1) :
    let A := M.componentOfClass U.lower c
    ∃ e : M.BondEdge,
      M.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e} ∧
      hbond.childAtom e ∈ A ∧ hbond.parentAtom e ∈ U.upper := by
  classical
  intro A
  have closed {a b : M.Atom} (member : a ∈ A) (bLower : b ∈ U.lower) (adjacent : M.BondAdjacent a b) : b ∈ A := by
    obtain ⟨aLower, aClass⟩ := (M.mem_componentOfClass U.lower c a).mp member
    have same := (M.bondComponentMk_eq_iff U.lower ⟨a, aLower⟩ ⟨b, bLower⟩).mpr
      (Relation.EqvGen.rel _ _ adjacent)
    exact (M.mem_componentOfClass U.lower c b).mpr ⟨bLower, same.symm.trans aClass⟩
  have outsideUpper {a b : M.Atom} (member : a ∈ A) (outside : b ∉ A) (adjacent : M.BondAdjacent a b) : b ∈ U.upper := by
    have cover : b ∈ U.upper ∪ U.lower := by rw [U.union_eq, whole]; exact Finset.mem_univ _
    exact (Finset.mem_union.mp cover).elim id (fun low => False.elim (outside (closed member low adjacent)))
  have upperOutside {a : M.Atom} (member : a ∈ U.upper) : a ∈ Finset.univ \ A :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun low =>
      Finset.disjoint_left.mp U.disjoint_parts member (M.componentOfClass_subset U.lower c low)⟩
  have equal : M.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = M.udBondsBetween hbond A U.upper := by
    ext e
    have adjacent : M.BondAdjacent (hbond.parentAtom e) (hbond.childAtom e) :=
      Or.inl ⟨e.val, hbond.parentVia_endpoints e⟩
    rw [M.ud_mem_udIntactBondsBetween, M.ud_mem_udBondsBetween]
    constructor
    · rintro ⟨forward | backward, _⟩
      · exact Or.inl ⟨forward.1, outsideUpper forward.1 (Finset.mem_sdiff.mp forward.2).2 adjacent⟩
      · exact Or.inr ⟨outsideUpper backward.2 (Finset.mem_sdiff.mp backward.1).2 adjacent.symm, backward.2⟩
    · intro endpoints
      exact ⟨endpoints.elim (fun h => Or.inl ⟨h.1, upperOutside h.2⟩)
        (fun h => Or.inr ⟨upperOutside h.1, h.2⟩), M.segmentIntact_univ _⟩
  obtain ⟨e, singleton⟩ := Finset.card_eq_one.mp one
  have member : e ∈ M.udBondsBetween hbond A U.upper := by rw [singleton]; exact Finset.mem_singleton_self _
  refine ⟨e, equal.trans singleton, ?_⟩
  rcases (M.ud_mem_udBondsBetween hbond A U.upper e).mp member with forward | backward
  · exact False.elim (noReverse _ (M.componentOfClass_subset U.lower c forward.1) _ forward.2
      ⟨e.val, hbond.parentVia_endpoints e⟩)
  · exact ⟨backward.2, backward.1⟩

end Boltzmann.HardSphere

module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoOvComponents

/-!
# Partitioning the actual restricted ov-component quotient

A carrier splits into two parts when every current-state adjacency keeps
membership in the chosen part. The two inclusion maps then give a
bijection from the sum of the restricted component types onto the
original component type. No component count or matching is assumed.

Changing the current state preserves the component count when it
preserves adjacency between all atoms of the same allowed carrier. Both
statements retain the carrier-restricted path convention.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

/-- An adjacency-closed part is constant along the actual restricted path. -/
private theorem p1218_ov_path_mem_iff
    (S A B : Finset M.Atom)
    (closed : ∀ a ∈ A, ∀ b ∈ A, M.proposition1218OvAdjacentIn S a b →
      (a ∈ B ↔ b ∈ B))
    {a b : M.AtomIn A}
    (same : M.proposition1218SameOvComponentWithin S A a b) :
    a.1 ∈ B ↔ b.1 ∈ B := by
  induction same with
  | rel x y adjacent => exact closed x.1 x.2 y.1 y.2 adjacent
  | refl x => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A path with endpoints in an adjacency-closed part stays in that part. -/
private theorem p1218_ov_path_restrict
    (S A B : Finset M.Atom)
    (closed : ∀ a ∈ A, ∀ b ∈ A, M.proposition1218OvAdjacentIn S a b →
      (a ∈ B ↔ b ∈ B))
    {a b : M.AtomIn A}
    (same : M.proposition1218SameOvComponentWithin S A a b)
    (ha : a.1 ∈ B) (hb : b.1 ∈ B) :
    M.proposition1218SameOvComponentWithin S B ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
  revert ha hb
  induction same with
  | rel x y adjacent =>
      intro hx hy
      exact Relation.EqvGen.rel _ _ adjacent
  | refl x =>
      intro hx hy
      exact Relation.EqvGen.refl _
  | symm _ _ _ ih =>
      intro hx hy
      exact Relation.EqvGen.symm _ _ (ih hy hx)
  | trans x y z first _ ih₁ ih₂ =>
      intro hx hz
      have hy : y.1 ∈ B := (p1218_ov_path_mem_iff S A B closed first).mp hx
      exact Relation.EqvGen.trans _ _ _ (ih₁ hx hy) (ih₂ hy hz)

/-- An adjacency-closed part partitions the actual carrier-restricted
component quotient, including its isolated vertices. -/
theorem p1218_ovComponentNumber_partition
    (S A H : Finset M.Atom)
    (closed : ∀ a ∈ A, ∀ b ∈ A, M.proposition1218OvAdjacentIn S a b →
      (a ∈ H ↔ b ∈ H)) :
    M.proposition1218OvComponentNumber S A =
      M.proposition1218OvComponentNumber S (A ∩ H) +
        M.proposition1218OvComponentNumber S (A \ H) := by
  classical
  have leftClosed : ∀ a ∈ A, ∀ b ∈ A, M.proposition1218OvAdjacentIn S a b →
      (a ∈ A ∩ H ↔ b ∈ A ∩ H) := by
    intro a ha b hb adjacent
    simpa only [Finset.mem_inter, ha, hb, true_and] using closed a ha b hb adjacent
  have rightClosed : ∀ a ∈ A, ∀ b ∈ A, M.proposition1218OvAdjacentIn S a b →
      (a ∈ A \ H ↔ b ∈ A \ H) := by
    intro a ha b hb adjacent
    simpa only [Finset.mem_sdiff, ha, hb, true_and] using
      (not_congr (closed a ha b hb adjacent))
  have inclusionInjective (B : Finset M.Atom) (subset : B ⊆ A)
      (preserves : ∀ a ∈ A, ∀ b ∈ A, M.proposition1218OvAdjacentIn S a b →
        (a ∈ B ↔ b ∈ B)) :
      Function.Injective (M.proposition1218OvComponentIncl S subset) := by
    intro x y equal
    obtain ⟨a, rfl⟩ := Quotient.exists_rep x
    obtain ⟨b, rfl⟩ := Quotient.exists_rep y
    apply (M.proposition1218_atomOvComponent_eq_iff S B a b).mpr
    have same := (M.proposition1218_atomOvComponent_eq_iff S A
      ⟨a.1, subset a.2⟩ ⟨b.1, subset b.2⟩).mp equal
    exact p1218_ov_path_restrict S A B preserves same a.2 b.2
  let f : M.proposition1218OvComponent S (A ∩ H) ⊕
      M.proposition1218OvComponent S (A \ H) →
      M.proposition1218OvComponent S A :=
    Sum.elim
      (M.proposition1218OvComponentIncl S Finset.inter_subset_left)
      (M.proposition1218OvComponentIncl S Finset.sdiff_subset)
  have injective : Function.Injective f := by
    intro x y equal
    cases x with
    | inl x =>
        cases y with
        | inl y =>
            exact congrArg Sum.inl
              (inclusionInjective (A ∩ H) Finset.inter_subset_left leftClosed equal)
        | inr y =>
            obtain ⟨a, rfl⟩ := Quotient.exists_rep x
            obtain ⟨b, rfl⟩ := Quotient.exists_rep y
            have same := (M.proposition1218_atomOvComponent_eq_iff S A
              ⟨a.1, (Finset.mem_inter.mp a.2).1⟩
              ⟨b.1, (Finset.mem_sdiff.mp b.2).1⟩).mp equal
            have inH := (p1218_ov_path_mem_iff S A H closed same).mp
              (Finset.mem_inter.mp a.2).2
            exact False.elim ((Finset.mem_sdiff.mp b.2).2 inH)
    | inr x =>
        cases y with
        | inl y =>
            obtain ⟨a, rfl⟩ := Quotient.exists_rep x
            obtain ⟨b, rfl⟩ := Quotient.exists_rep y
            have same := (M.proposition1218_atomOvComponent_eq_iff S A
              ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩
              ⟨b.1, (Finset.mem_inter.mp b.2).1⟩).mp equal
            have inH := (p1218_ov_path_mem_iff S A H closed same).mpr
              (Finset.mem_inter.mp b.2).2
            exact False.elim ((Finset.mem_sdiff.mp a.2).2 inH)
        | inr y =>
            exact congrArg Sum.inr
              (inclusionInjective (A \ H) Finset.sdiff_subset rightClosed equal)
  have surjective : Function.Surjective f := by
    intro component
    obtain ⟨a, rfl⟩ := Quotient.exists_rep component
    by_cases inside : a.1 ∈ H
    · exact ⟨Sum.inl (M.proposition1218AtomOvComponent S (A ∩ H)
        ⟨a.1, Finset.mem_inter.mpr ⟨a.2, inside⟩⟩), rfl⟩
    · exact ⟨Sum.inr (M.proposition1218AtomOvComponent S (A \ H)
        ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, inside⟩⟩), rfl⟩
  have count := Nat.card_congr (Equiv.ofBijective f ⟨injective, surjective⟩)
  rw [Nat.card_sum] at count
  exact count.symm

/-- Identical adjacency on the same allowed carrier gives the identical
restricted equivalence relation and hence the same component count. -/
theorem p1218_ovComponentNumber_state_congr
    (S T A : Finset M.Atom)
    (adjacent : ∀ a ∈ A, ∀ b ∈ A,
      M.proposition1218OvAdjacentIn S a b ↔ M.proposition1218OvAdjacentIn T a b) :
    M.proposition1218OvComponentNumber S A =
      M.proposition1218OvComponentNumber T A := by
  have equal :
      (fun x y : M.AtomIn A => M.proposition1218OvAdjacentIn S x.1 y.1) =
        (fun x y : M.AtomIn A => M.proposition1218OvAdjacentIn T x.1 y.1) := by
    funext x y
    exact propext (adjacent x.1 x.2 y.1 y.2)
  unfold proposition1218OvComponentNumber proposition1218OvComponent
    proposition1218OvComponentSetoid
  rw [equal]

end Boltzmann.Molecule.RawIncidence

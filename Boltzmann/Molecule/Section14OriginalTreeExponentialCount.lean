module

public import Boltzmann.Molecule.Section14OriginalTreeCodeInjective

/-! # Proposition 14.4: a uniform exponential bound on the actual original quotient -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical _root_.Boltzmann.Combinatorics
noncomputable section

/-- The actual original order-n tree quotient injects into the counted
ternary plane trees of size 5n+1. No counting or code-injectivity premise is supplied. -/
theorem section14OriginalTreeClass_card_le_code_bound (n : ℕ) :
    Nat.card (Section14DescendantTreeClass n) ≤ 4 ^ (5 * n + 1) := by
  letI : Finite (Section14DescendantTreeClass n) := section14DescendantTreeClass_finite n
  letI : Fintype (Section14DescendantTreeClass n) := Fintype.ofFinite _
  let encode : Section14DescendantTreeClass n → PlaneTree := fun treeClass =>
    section14OriginalTreeCode (some ⟨n, treeClass⟩)
  have injective : Function.Injective encode := by
    intro first second equal
    have branches := section14OriginalTreeCode_injective equal
    exact eq_of_heq (Sigma.mk.inj (Option.some.inj branches)).2
  let codes := Finset.univ.image encode
  have codeCount : codes.card = Nat.card (Section14DescendantTreeClass n) := by
    rw [Finset.card_image_of_injective _ injective, Finset.card_univ, Nat.card_eq_fintype_card]
  have counted := Combinatorics.card_le_pow (k := 3) (n := 5 * n + 1) codes (by
    intro code member
    obtain ⟨treeClass, _, equal⟩ := Finset.mem_image.mp member
    subst code
    exact ⟨section14OriginalTreeCode_size (some ⟨n, treeClass⟩),
      section14OriginalTreeCode_bounded (some ⟨n, treeClass⟩)⟩)
  rw [codeCount] at counted
  exact counted

/-- A concrete universal C^n bound for the actual original Definition 14.1
tree quotient. The constant is independent of n and of every physical cutoff. -/
theorem section14OriginalTreeClass_card_le_exponential (n : ℕ) :
    Nat.card (Section14DescendantTreeClass n) ≤ 4096 ^ n := by
  cases n with
  | zero =>
      letI : IsEmpty (Section14DescendantTreeClass 0) := section14DescendantTreeClass_zero_empty
      simp
  | succ n =>
      calc
        Nat.card (Section14DescendantTreeClass (n + 1)) ≤ 4 ^ (5 * (n + 1) + 1) :=
          section14OriginalTreeClass_card_le_code_bound (n + 1)
        _ ≤ 4 ^ (6 * (n + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 4096 ^ (n + 1) := by rw [Nat.pow_mul]

end
end Boltzmann.Molecule

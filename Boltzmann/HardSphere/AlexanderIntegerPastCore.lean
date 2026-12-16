module

public import Mathlib.Data.NNReal.Basic
public import Mathlib.Data.Set.Function
public import Mathlib.Algebra.Order.Sub.Unbundled.Basic

/-!
# The all-integer-past core of an injective forward semigroup

An invariant forward domain need not itself have preimages at all times.
Its integer-past core consists of states with domain-valued preimages at
every natural-number time. Forward invariance and injectivity then imply
that every nonnegative-time map is a bijection of this single core.

This is a purely algebraic kernel. No measure, continuity, reverse-path
existence, or pointwise time-reversal formula is assumed. Applications to
original hard-sphere dynamics must separately prove that this core is
conull and identify its positive-time maps with actual source paths.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open scoped NNReal

/-- States in the forward domain with a domain-valued preimage at every
integer time. This is one common all-past core, not a horizon-specific set. -/
def integerPastCore {α : Type*} (E : Set α) (F : ℝ≥0 → α → α) : Set α :=
  {x | x ∈ E ∧ ∀ n : ℕ, x ∈ F (n : ℝ≥0) '' E}

/-- The integer-past core retains the exact displayed forward domain. -/
theorem integerPastCore_subset {α : Type*} (E : Set α) (F : ℝ≥0 → α → α) :
    integerPastCore E F ⊆ E :=
  fun _ hx => hx.1

private theorem integer_past_core_commute
    {α : Type*} (F : ℝ≥0 → α → α)
    (addition : ∀ (s t : ℝ≥0) (x : α), F (s + t) x = F t (F s x))
    (s t : ℝ≥0) (x : α) : F s (F t x) = F t (F s x) := by
  calc
    F s (F t x) = F (t + s) x := (addition t s x).symm
    _ = F (s + t) x := by rw [add_comm t s]
    _ = F t (F s x) := addition s t x

/-- Every forward map preserves the same integer-past core. This uses
only the semigroup law and forward preservation of E, not injectivity. -/
theorem mapsTo_integerPastCore
    {α : Type*} (E : Set α) (F : ℝ≥0 → α → α)
    (addition : ∀ (s t : ℝ≥0) (x : α), F (s + t) x = F t (F s x))
    (preserves : ∀ t : ℝ≥0, MapsTo (F t) E E) (t : ℝ≥0) :
    MapsTo (F t) (integerPastCore E F) (integerPastCore E F) := by
  intro x hx
  refine ⟨preserves t hx.1, ?_⟩
  intro n
  obtain ⟨y, hy, equal⟩ := hx.2 n
  refine ⟨F t y, preserves t hy, ?_⟩
  rw [integer_past_core_commute F addition (n : ℝ≥0) t y, equal]

/-- Every nonnegative-time map has a preimage inside the integer-past
core. An integer n≥t supplies a domain-valued preimage. Earlier integer
preimages and injectivity on E show that the selected t-preimage itself
has domain-valued preimages at every integer time. -/
theorem surjOn_integerPastCore
    {α : Type*} (E : Set α) (F : ℝ≥0 → α → α)
    (addition : ∀ (s t : ℝ≥0) (x : α), F (s + t) x = F t (F s x))
    (preserves : ∀ t : ℝ≥0, MapsTo (F t) E E)
    (injective : ∀ t : ℝ≥0, InjOn (F t) E) (t : ℝ≥0) :
    SurjOn (F t) (integerPastCore E F) (integerPastCore E F) := by
  intro x hx
  obtain ⟨n, htn⟩ := exists_nat_ge t
  obtain ⟨y, hy, equal⟩ := hx.2 n
  let z : α := F ((n : ℝ≥0) - t) y
  have inDomain : z ∈ E := preserves ((n : ℝ≥0) - t) hy
  have inCore : z ∈ integerPastCore E F := by
    refine ⟨inDomain, ?_⟩
    intro k
    obtain ⟨w, hw, earlier⟩ := hx.2 (n + k)
    have compare : F (n : ℝ≥0) y = F (n : ℝ≥0) (F (k : ℝ≥0) w) := by
      calc
        F (n : ℝ≥0) y = x := equal
        _ = F ((n + k : ℕ) : ℝ≥0) w := earlier.symm
        _ = F (n : ℝ≥0) (F (k : ℝ≥0) w) := by
          simpa only [Nat.cast_add, add_comm (n : ℝ≥0) (k : ℝ≥0)] using
            addition (k : ℝ≥0) (n : ℝ≥0) w
    have yEqual : y = F (k : ℝ≥0) w :=
      injective (n : ℝ≥0) hy (preserves (k : ℝ≥0) hw) compare
    refine ⟨F ((n : ℝ≥0) - t) w, preserves ((n : ℝ≥0) - t) hw, ?_⟩
    change F (k : ℝ≥0) (F ((n : ℝ≥0) - t) w) = F ((n : ℝ≥0) - t) y
    rw [yEqual]
    exact integer_past_core_commute F addition (k : ℝ≥0) ((n : ℝ≥0) - t) w
  refine ⟨z, inCore, ?_⟩
  change F t (F ((n : ℝ≥0) - t) y) = x
  rw [← addition ((n : ℝ≥0) - t) t y, tsub_add_cancel_of_le htn, equal]

/-- An injective forward semigroup restricts to bijections of its single
all-integer-past core at every nonnegative time. -/
theorem bijOn_integerPastCore
    {α : Type*} (E : Set α) (F : ℝ≥0 → α → α)
    (addition : ∀ (s t : ℝ≥0) (x : α), F (s + t) x = F t (F s x))
    (preserves : ∀ t : ℝ≥0, MapsTo (F t) E E)
    (injective : ∀ t : ℝ≥0, InjOn (F t) E) (t : ℝ≥0) :
    BijOn (F t) (integerPastCore E F) (integerPastCore E F) :=
  ⟨mapsTo_integerPastCore E F addition preserves t,
    (injective t).mono (integerPastCore_subset E F),
    surjOn_integerPastCore E F addition preserves injective t⟩

/-- The actual positive-time map on the core, packaged as an equivalence.
Only the inverse component uses choice; the forward component remains
definitionally the originally displayed F_t. -/
def integerPastCoreEquiv
    {α : Type*} (E : Set α) (F : ℝ≥0 → α → α)
    (addition : ∀ (s t : ℝ≥0) (x : α), F (s + t) x = F t (F s x))
    (preserves : ∀ t : ℝ≥0, MapsTo (F t) E E)
    (injective : ∀ t : ℝ≥0, InjOn (F t) E) (t : ℝ≥0) :
    integerPastCore E F ≃ integerPastCore E F :=
  Equiv.ofBijective
    (fun x : integerPastCore E F =>
      (⟨F t x, mapsTo_integerPastCore E F addition preserves t x.property⟩ : integerPastCore E F))
    (by
      constructor
      · intro x y equal
        apply Subtype.ext
        exact injective t x.property.1 y.property.1 (congrArg Subtype.val equal)
      · intro y
        obtain ⟨x, hx, equal⟩ := surjOn_integerPastCore E F addition preserves injective t y.property
        exact ⟨⟨x, hx⟩, Subtype.ext equal⟩)

/-- Coercing the core equivalence gives exactly the original positive-time
phase map, not a newly selected trajectory. -/
theorem integerPastCoreEquiv_apply
    {α : Type*} (E : Set α) (F : ℝ≥0 → α → α)
    (addition : ∀ (s t : ℝ≥0) (x : α), F (s + t) x = F t (F s x))
    (preserves : ∀ t : ℝ≥0, MapsTo (F t) E E)
    (injective : ∀ t : ℝ≥0, InjOn (F t) E) (t : ℝ≥0)
    (x : integerPastCore E F) :
    (integerPastCoreEquiv E F addition preserves injective t x : α) = F t x := rfl

/-- The zero-time equivalence is the identity when the displayed forward
semigroup has the actual initial identity. -/
theorem integerPastCoreEquiv_zero
    {α : Type*} (E : Set α) (F : ℝ≥0 → α → α)
    (addition : ∀ (s t : ℝ≥0) (x : α), F (s + t) x = F t (F s x))
    (preserves : ∀ t : ℝ≥0, MapsTo (F t) E E)
    (injective : ∀ t : ℝ≥0, InjOn (F t) E)
    (identity : ∀ x : α, F 0 x = x) :
    integerPastCoreEquiv E F addition preserves injective 0 = Equiv.refl (integerPastCore E F) := by
  apply Equiv.ext
  intro x
  apply Subtype.ext
  exact identity x

/-- The positive-time core equivalences obey the actual forward
semigroup law in the same order as F_(s+t)=F_t∘F_s. -/
theorem integerPastCoreEquiv_add
    {α : Type*} (E : Set α) (F : ℝ≥0 → α → α)
    (addition : ∀ (s t : ℝ≥0) (x : α), F (s + t) x = F t (F s x))
    (preserves : ∀ t : ℝ≥0, MapsTo (F t) E E)
    (injective : ∀ t : ℝ≥0, InjOn (F t) E) (s t : ℝ≥0) :
    integerPastCoreEquiv E F addition preserves injective (s + t) =
      (integerPastCoreEquiv E F addition preserves injective s).trans
        (integerPastCoreEquiv E F addition preserves injective t) := by
  apply Equiv.ext
  intro x
  apply Subtype.ext
  exact addition s t x

end Boltzmann.HardSphere

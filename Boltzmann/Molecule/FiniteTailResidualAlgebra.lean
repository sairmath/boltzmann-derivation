module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Data.Fin.Basic

/-!
# Finite dependent tail-residual substitution algebra


The coordinate family is dependent and keeps every original Fin n index.
A tail residual transforms exactly the coordinates at or after its cut.
Finite prefix causality factors the residual into the next residual and
one actual coordinate update. No local inverse is assumed: injectivity of
the full map on the original set implies injectivity of every residual,
and of each step on the next residual image.

Measurability is coordinatewise. Under the stated standard Borel and
countably separated hypotheses, injective measurable images of measurable
sets are measurable. The image recursion is an exact set equality, not a
measure identity, marginal interpretation or source substitution theorem.
The zero-coordinate case and empty sets require no special exclusions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.FiniteTailResidualAlgebra

open Function Set MeasureTheory

universe u v

variable {n : ℕ} {E : Fin n → Type u}
  (F : (∀ i, E i) → (∀ i, E i))

/-- Retain the original strict prefix and apply F on the remaining tail. -/
def tailResidual (k : ℕ) (x : ∀ i, E i) (i : Fin n) : E i :=
  if k ≤ i.val then F x i else x i

/-- Update only the specified original coordinate, including its own input. -/
def step (i : Fin n) (x : ∀ j, E j) : ∀ j, E j :=
  Function.update x i (F x i)

theorem tailResidual_apply_of_lt (k : ℕ) (x : ∀ i, E i) (i : Fin n)
    (before : i.val < k) : tailResidual F k x i = x i := by
  exact ite_eq_right (Nat.not_le_of_lt before)

theorem tailResidual_apply_of_le (k : ℕ) (x : ∀ i, E i) (i : Fin n)
    (after : k ≤ i.val) : tailResidual F k x i = F x i := by
  exact ite_eq_left after

/-- The initial residual is literally the identity, even when n = 0. -/
theorem tailResidual_n : tailResidual F n = id := by
  funext x i
  exact tailResidual_apply_of_lt F n x i i.isLt

/-- The completed residual is the full map. -/
theorem tailResidual_zero : tailResidual F 0 = F := by
  funext x i
  exact tailResidual_apply_of_le F 0 x i (Nat.zero_le _)

theorem step_apply_self (i : Fin n) (x : ∀ j, E j) : step F i x i = F x i :=
  Function.update_self i (F x i) x

theorem step_apply_of_ne (i j : Fin n) (different : j ≠ i) (x : ∀ j, E j) :
    step F i x j = x j :=
  Function.update_of_ne different (F x i) x

/-- Any reading that depends only on the strict prefix is unchanged. This
includes a causal weight; no measurability or measure statement is needed. -/
theorem prefix_reading_tailResidual {Y : Sort v} (k : ℕ) (reading : (∀ i, E i) → Y)
    (depends : ∀ x y, (∀ i : Fin n, i.val < k → x i = y i) → reading x = reading y)
    (x : ∀ i, E i) : reading (tailResidual F k x) = reading x := by
  apply depends
  intro i before
  exact tailResidual_apply_of_lt F k x i before

section Causal

/-- Earlier output rows can be recovered from the unchanged input prefix. -/
theorem row_tailResidual_of_lt
    (causal : ∀ (x y : ∀ i, E i) (i : Fin n),
      (∀ j : Fin n, j.val ≤ i.val → x j = y j) → F x i = F y i)
    (k : ℕ) (x : ∀ i, E i) (i : Fin n)
    (before : i.val < k) : F (tailResidual F k x) i = F x i := by
  apply causal
  intro j earlier
  exact tailResidual_apply_of_lt F k x j (lt_of_le_of_lt earlier before)

/-- Descending one coordinate in the tail is exactly one update AFTER the
next residual. Causality uses all original coordinates up to that index. -/
theorem tailResidual_eq_step_comp
    (causal : ∀ (x y : ∀ i, E i) (i : Fin n),
      (∀ j : Fin n, j.val ≤ i.val → x j = y j) → F x i = F y i)
    (i : Fin n) :
    tailResidual F i.val = step F i ∘ tailResidual F (i.val + 1) := by
  funext x j
  change tailResidual F i.val x j = step F i (tailResidual F (i.val + 1) x) j
  by_cases same : j = i
  · subst j
    calc
      _ = F x i := tailResidual_apply_of_le F i.val x i (le_refl _)
      _ = F (tailResidual F (i.val + 1) x) i :=
        (row_tailResidual_of_lt F causal (i.val + 1) x i (Nat.lt_succ_self _)).symm
      _ = _ := (step_apply_self F i (tailResidual F (i.val + 1) x)).symm
  · rw [step_apply_of_ne F i j same]
    by_cases before : j.val < i.val
    · rw [tailResidual_apply_of_lt F i.val x j before,
        tailResidual_apply_of_lt F (i.val + 1) x j (Nat.lt_succ_of_lt before)]
    · have different : i.val ≠ j.val := fun equal => same (Fin.ext equal.symm)
      have after : i.val + 1 ≤ j.val :=
        Nat.succ_le_of_lt (lt_of_le_of_ne (Nat.le_of_not_gt before) different)
      rw [tailResidual_apply_of_le F i.val x j (Nat.le_of_not_gt before),
        tailResidual_apply_of_le F (i.val + 1) x j after]

/-- Full-map injectivity on A implies residual injectivity on the SAME A.
Earlier output rows follow from prefix equality; later rows are visible. -/
theorem tailResidual_injOn
    (causal : ∀ (x y : ∀ i, E i) (i : Fin n),
      (∀ j : Fin n, j.val ≤ i.val → x j = y j) → F x i = F y i)
    (k : ℕ) {A : Set (∀ i, E i)} (injective : Set.InjOn F A) :
    Set.InjOn (tailResidual F k) A := by
  intro x xA y yA same
  apply injective xA yA
  funext i
  by_cases after : k ≤ i.val
  · simpa only [tailResidual, ite_eq_left after] using congrFun same i
  · apply causal
    intro j earlier
    have before : j.val < k := lt_of_le_of_lt earlier (Nat.lt_of_not_ge after)
    simpa only [tailResidual, ite_eq_right (Nat.not_le_of_lt before)] using congrFun same j

/-- The precise image recursion needed by a later substitution proof. -/
theorem tailResidual_image_eq_step_image
    (causal : ∀ (x y : ∀ i, E i) (i : Fin n),
      (∀ j : Fin n, j.val ≤ i.val → x j = y j) → F x i = F y i)
    (i : Fin n) (A : Set (∀ i, E i)) :
    tailResidual F i.val '' A = step F i '' (tailResidual F (i.val + 1) '' A) := by
  rw [tailResidual_eq_step_comp F causal i, Set.image_comp]

/-- No separate coordinatewise injectivity assumption is required on the
actual next-stage image. This does not assert injectivity on arbitrary fibers. -/
theorem step_injOn_tailResidual_image
    (causal : ∀ (x y : ∀ i, E i) (i : Fin n),
      (∀ j : Fin n, j.val ≤ i.val → x j = y j) → F x i = F y i)
    (i : Fin n) {A : Set (∀ i, E i)}
    (injective : Set.InjOn F A) :
    Set.InjOn (step F i) (tailResidual F (i.val + 1) '' A) := by
  rintro _ ⟨x, xA, rfl⟩ _ ⟨y, yA, rfl⟩ equal
  have same : tailResidual F i.val x = tailResidual F i.val y := by
    simpa only [tailResidual_eq_step_comp F causal i, Function.comp_apply] using equal
  exact congrArg (tailResidual F (i.val + 1))
    (tailResidual_injOn F causal i.val injective xA yA same)

end Causal

section Measurable

variable [∀ i, MeasurableSpace (E i)]

/-- Measurability of a residual needs no causality assumption. -/
theorem measurable_tailResidual (measurableF : Measurable F) (k : ℕ) :
    Measurable (tailResidual F k) := by
  apply Measurable.of_eval
  intro i
  by_cases after : k ≤ i.val
  · simp only [tailResidual, ite_eq_left after]
    exact (measurable_pi_apply (X := E) i).comp measurableF
  · simp only [tailResidual, ite_eq_right after]
    exact measurable_pi_apply (X := E) i

/-- The dependent single-coordinate update is a measurable map. -/
theorem measurable_step (measurableF : Measurable F) (i : Fin n) : Measurable (step F i) := by
  exact measurable_update'.comp
    (measurable_id.prodMk ((measurable_pi_apply (X := E) i).comp measurableF))

/-- Lusin--Souslin applies to the exact residual image, not to an assumed
measurable image or an integral over the omitted coordinates. -/
theorem measurableSet_tailResidual_image
    [StandardBorelSpace (∀ i, E i)] [MeasurableSpace.CountablySeparated (∀ i, E i)]
    (causal : ∀ (x y : ∀ i, E i) (i : Fin n),
      (∀ j : Fin n, j.val ≤ i.val → x j = y j) → F x i = F y i)
    (measurableF : Measurable F) (k : ℕ) {A : Set (∀ i, E i)}
    (measurableA : MeasurableSet A) (injective : Set.InjOn F A) :
    MeasurableSet (tailResidual F k '' A) :=
  measurableA.image_of_measurable_injOn (measurable_tailResidual F measurableF k)
    (tailResidual_injOn F causal k injective)

end Measurable

end Boltzmann.Molecule.FiniteTailResidualAlgebra

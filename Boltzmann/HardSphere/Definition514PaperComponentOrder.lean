module

public import Boltzmann.HardSphere.Definition514LiftedComponentOperators

/-!
# Singles-first, residual-last component order

Choose a finite enumeration of the actual single-root subtype, without
deduplicating molecule data or asserting an order on physical labels.  The
Option list retains every `some root`, followed by exactly one `none`.
The latter residual slot is retained even when its line carrier is empty.

Ordered composition puts the head operator outside the tail, so the final
residual operator acts first.  The arbitrary-operator theorem below only
groups this order; it never commutes operators.  The multiplication results
are the pure common-carrier algebra of the lifted component operators, not an identification with
Penrose operators, physical flows, (5.59), or Proposition 5.16.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped BigOperators

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

/-- A fixed choice of enumeration of the actual single-root subtype.
This is not a sorting or a deduplication of the associated molecule data. -/
def definition514SingleRootEnumeration : List (Definition514SingleRoot M Hprev) :=
  (Finset.univ : Finset (Definition514SingleRoot M Hprev)).toList

/-- The enumeration has no repeated root index, includes every such index,
and has exactly the cardinality of the actual subtype. -/
theorem definition514SingleRootEnumeration_spec :
    (definition514SingleRootEnumeration M Hprev).Nodup ∧
    (∀ root : Definition514SingleRoot M Hprev,
      root ∈ definition514SingleRootEnumeration M Hprev) ∧
    (definition514SingleRootEnumeration M Hprev).length =
      Fintype.card (Definition514SingleRoot M Hprev) := by
  refine ⟨Finset.nodup_toList _, ?_, ?_⟩
  · intro root
    simp [definition514SingleRootEnumeration]
  · simp [definition514SingleRootEnumeration]

/-- The paper-shaped ordered component indices: all single components first,
then the unique residual slot.  The residual slot is never removed. -/
def definition514PaperComponentOrder : List (Option (Definition514SingleRoot M Hprev)) :=
  (definition514SingleRootEnumeration M Hprev).map some ++ [none]

/-- Exact enumeration, last-slot and cardinality properties, including the
zero-single case in which the complete list is still `[none]`. -/
theorem definition514PaperComponentOrder_spec :
    let parts := definition514PaperComponentOrder M Hprev
    parts.Nodup ∧
    (∀ part, part ∈ parts ↔ part = none ∨
      ∃ root ∈ definition514SingleRootEnumeration M Hprev, part = some root) ∧
    (∀ part, part ∈ parts) ∧
    parts.getLast? = some none ∧
    parts.length = Fintype.card (Definition514SingleRoot M Hprev) + 1 ∧
    parts.length = Fintype.card (Option (Definition514SingleRoot M Hprev)) ∧
    parts.count none = 1 ∧
    (Fintype.card (Definition514SingleRoot M Hprev) = 0 → parts = [none]) := by
  dsimp only
  have henum := definition514SingleRootEnumeration_spec M Hprev
  have hnodup : (definition514PaperComponentOrder M Hprev).Nodup := by
    rw [definition514PaperComponentOrder, List.nodup_append]
    refine ⟨henum.1.map (Option.some_injective _), by simp, ?_⟩
    intro part hpart other hother
    obtain ⟨root, _, rfl⟩ := List.mem_map.mp hpart
    have hother' : other = none := List.mem_singleton.mp hother
    rw [hother']
    exact Option.some_ne_none root
  have hmem (part) : part ∈ definition514PaperComponentOrder M Hprev := by
    cases part with
    | none => simp [definition514PaperComponentOrder]
    | some root =>
        exact List.mem_append_left _ (List.mem_map.mpr ⟨root, henum.2.1 root, rfl⟩)
  have hlength : (definition514PaperComponentOrder M Hprev).length =
      Fintype.card (Definition514SingleRoot M Hprev) + 1 := by
    simp [definition514PaperComponentOrder, henum.2.2]
  refine ⟨hnodup, ?_, hmem, ?_, hlength, ?_, ?_, ?_⟩
  · intro part
    simp [definition514PaperComponentOrder, eq_comm, or_comm]
  · exact List.getLast?_concat
  · simpa using hlength
  · exact List.count_eq_one_of_mem hnodup (hmem none)
  · intro hzero
    have hempty : definition514SingleRootEnumeration M Hprev = [] :=
      List.length_eq_zero_iff.mp (henum.2.2.trans hzero)
    simp [definition514PaperComponentOrder, hempty]

/-- The literal paper-order RHS on one common carrier for arbitrary supplied
component operators.  Only ordered concatenation is used: residual acts
first, followed by the single operators in the displayed nested order. -/
theorem definition514PaperComponentOperators_compose (d : ℕ)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (componentLabels : ∀ part : Option (Definition514SingleRoot M Hprev),
      NormalizedLineLabeling (definition514ComponentPart M Hprev part).data.incidence)
    (operator : ∀ part : Option (Definition514SingleRoot M Hprev),
      Definition57LinearOperator (Configuration d
        (definition514ComponentPart M Hprev part).data.incidence.lineCount)) :
    let lift := fun part => definition514LiftedComponentOperator M Hprev d
      ambientLabels part (componentLabels part) (operator part)
    definition57ComposeOperators ((definition514PaperComponentOrder M Hprev).map lift) =
      (definition57ComposeOperators
        ((definition514SingleRootEnumeration M Hprev).map fun root => lift (some root))).comp
        (lift none) := by
  dsimp only
  simp only [definition514PaperComponentOrder, List.map_append, List.map_map,
    List.map_cons, List.map_nil, Function.comp_def, definition57ComposeOperators_append,
    definition57ComposeOperators_cons, definition57ComposeOperators_nil,
    LinearMap.comp_id]

/-- The canonical ordered multiplier product is the finite product of all
actual single factors, times the actual residual factor, at the same point. -/
theorem definition514PaperComponentMultiplierProduct_eq (d : ℕ)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (componentLabels : ∀ part : Option (Definition514SingleRoot M Hprev),
      NormalizedLineLabeling (definition514ComponentPart M Hprev part).data.incidence)
    (multiplier : ∀ part : Option (Definition514SingleRoot M Hprev),
      Configuration d
        (definition514ComponentPart M Hprev part).data.incidence.lineCount → ℝ)
    (z : Configuration d M.1.data.incidence.lineCount) :
    definition514LiftedComponentMultiplierProduct M Hprev d ambientLabels
      componentLabels multiplier (definition514PaperComponentOrder M Hprev) z =
      (∏ root : Definition514SingleRoot M Hprev, multiplier (some root)
        (definition514ComponentConfigurationAt M Hprev d ambientLabels (some root)
          (componentLabels (some root)) z)) *
      multiplier none (definition514ComponentConfigurationAt M Hprev d ambientLabels none
        (componentLabels none) z) := by
  simp only [definition514LiftedComponentMultiplierProduct, definition514PaperComponentOrder,
    definition514SingleRootEnumeration, List.map_append, List.map_map, List.map_cons,
    List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one,
    Finset.prod_map_toList, Function.comp_def]

/-- Exact common-carrier operator equality and pointwise formula for the
canonical list of actual lifted component multiplications.  Scalar products
may use commutativity in `ℝ`; no reordering of arbitrary operators occurs. -/
theorem definition514PaperComposeLiftedComponentMultiplications_eq_and_apply (d : ℕ)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (componentLabels : ∀ part : Option (Definition514SingleRoot M Hprev),
      NormalizedLineLabeling (definition514ComponentPart M Hprev part).data.incidence)
    (multiplier : ∀ part : Option (Definition514SingleRoot M Hprev),
      Configuration d
        (definition514ComponentPart M Hprev part).data.incidence.lineCount → ℝ) :
    let operators := definition514LiftedComponentMultiplicationOperators M Hprev d
      ambientLabels componentLabels multiplier (definition514PaperComponentOrder M Hprev)
    let value := fun z =>
      (∏ root : Definition514SingleRoot M Hprev, multiplier (some root)
        (definition514ComponentConfigurationAt M Hprev d ambientLabels (some root)
          (componentLabels (some root)) z)) *
      multiplier none (definition514ComponentConfigurationAt M Hprev d ambientLabels none
        (componentLabels none) z)
    definition57ComposeOperators operators = definition57MultiplicationOperator value ∧
    ∀ (f : Configuration d M.1.data.incidence.lineCount → ℝ) z,
      definition57ComposeOperators operators f z = value z * f z := by
  intro operators value
  have hvalue : definition514LiftedComponentMultiplierProduct M Hprev d ambientLabels
      componentLabels multiplier (definition514PaperComponentOrder M Hprev) = value := by
    funext z
    exact definition514PaperComponentMultiplierProduct_eq M Hprev d
      ambientLabels componentLabels multiplier z
  have hoperator := definition514ComposeLiftedComponentMultiplications_eq
    M Hprev d ambientLabels componentLabels multiplier (definition514PaperComponentOrder M Hprev)
  rw [hvalue] at hoperator
  refine ⟨hoperator, ?_⟩
  intro f z
  rw [hoperator]
  rfl

end

end Boltzmann.HardSphere

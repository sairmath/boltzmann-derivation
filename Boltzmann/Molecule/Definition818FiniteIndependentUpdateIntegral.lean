module

public import Boltzmann.Molecule.Definition818FiniteDependentUpdateIntegral
public import Boltzmann.Molecule.Definition818FiniteOrderedJointIntegral
public import Mathlib.Data.List.OfFn

/-!
# Complete independent coordinate updates are the same ordered integral

Formalization of the independent leaf step of Definition 8.16 /
equation (8.7). The Definition818FiniteDependentUpdateIntegral execution updates the actual incoming tuple one
coordinate at a time, retaining its original external parameter. When
the local laws depend only on that external parameter and the order enumerates EVERY
coordinate exactly once, the result is precisely Definition818FiniteOrderedJointIntegral's ordered integral
of the SAME full joint test, for EVERY supplied initial tuple.

The proof follows the exact supplied order; it never permutes operators
or factors the test. All initial coordinates are actually overwritten,
not sampled from a default law. The empty-carrier case is retained.
This is an algebraic equality of the same nested lower integrals, so it
does not need sigma-finiteness, unit mass, finite mass or test measurability.
It does not replace genuinely prefix-dependent laws by constant ones.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.FiniteIndependentUpdateIntegral

open Classical MeasureTheory ProbabilityTheory
open FiniteDependentUpdateIntegral FiniteOrderedJointIntegral
open scoped ENNReal

noncomputable section

variable {B : Type*} [MeasurableSpace B]
  {ι : Type*} [DecidableEq ι] {X : ι → Type*}
  [∀ i, MeasurableSpace (X i)]

/-- The literal chronological updates of a finite supplied coordinate
family. This auxiliary function records the actual accumulated tuple. -/
private def finiteUpdates : {n : ℕ} → (index : Fin n → ι) →
    ((j : Fin n) → X (index j)) → ((i : ι) → X i) → ((i : ι) → X i)
  | 0, _, _, initial => initial
  | n + 1, index, values, initial =>
      finiteUpdates (fun j : Fin n => index j.succ) (fun j => values j.succ)
        (Function.update initial (index 0) (values 0))

omit [∀ i, MeasurableSpace (X i)] in
/-- A coordinate outside the executed family is retained literally. -/
private theorem finiteUpdates_apply_outside {n : ℕ} :
    ∀ (index : Fin n → ι) (values : (j : Fin n) → X (index j))
      (initial : (i : ι) → X i) (point : ι),
      (∀ j, index j ≠ point) →
      finiteUpdates index values initial point = initial point := by
  induction n with
  | zero =>
      intro index values initial point _
      rfl
  | succ n ih =>
      intro index values initial point outside
      change finiteUpdates (fun j : Fin n => index j.succ) (fun j => values j.succ)
        (Function.update initial (index 0) (values 0)) point = initial point
      exact (ih _ _ _ point (fun j => outside j.succ)).trans
        (Function.update_of_ne (Ne.symm (outside 0)) (values 0) initial)

omit [∀ i, MeasurableSpace (X i)] in
/-- Injectivity ensures that a supplied coordinate is not overwritten by
a later different index. Every value is read back at its literal carrier. -/
private theorem finiteUpdates_apply_index {n : ℕ} :
    ∀ (index : Fin n → ι), Function.Injective index →
      ∀ (values : (j : Fin n) → X (index j)) (initial : (i : ι) → X i) (j : Fin n),
      finiteUpdates index values initial (index j) = values j := by
  induction n with
  | zero =>
      intro index injective values initial j
      exact Fin.elim0 j
  | succ n ih =>
      intro index injective values initial j
      refine Fin.cases ?_ (fun k => ?_) j
      · change finiteUpdates (fun k : Fin n => index k.succ) (fun k => values k.succ)
          (Function.update initial (index 0) (values 0)) (index 0) = values 0
        have outside : ∀ k : Fin n, index k.succ ≠ index 0 := by
          intro k equal
          exact Fin.succ_ne_zero k (injective equal)
        exact (finiteUpdates_apply_outside _ _ _ _ outside).trans
          (Function.update_self (index 0) (values 0) initial)
      · exact ih (fun k : Fin n => index k.succ)
          (injective.comp (Fin.succ_injective n)) (fun k => values k.succ)
          (Function.update initial (index 0) (values 0)) k

/-- A complete enumeration overwrites every initial coordinate, giving
the SAME dependent reindexing used by Definition818FiniteOrderedJointIntegral rather than a chosen tuple. -/
private theorem finiteUpdates_equiv {n : ℕ} (order : ι ≃ Fin n)
    (values : (j : Fin n) → X (order.symm j)) (initial : (i : ι) → X i) :
    finiteUpdates order.symm values initial =
      MeasurableEquiv.piCongrLeft X order.symm values := by
  funext point
  obtain ⟨j, rfl⟩ := order.symm.surjective point
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  exact finiteUpdates_apply_index order.symm order.symm.injective values initial j

/-- Repeated coordinate indices are allowed in this intermediate
identity: it preserves their actual sequential overwriting semantics. -/
private theorem orderedUpdateIntegral_comap_fst_eq_finIterated
    (coordinateKernel : (i : ι) → Kernel B (X i)) {n : ℕ} :
    ∀ (index : Fin n → ι) (Q : (B × ((i : ι) → X i)) → ℝ≥0∞)
      (external : B) (initial : (i : ι) → X i),
      orderedUpdateIntegral
          (fun i => (coordinateKernel i).comap
            (Prod.fst : B × ((j : ι) → X j) → B) measurable_fst)
          (List.ofFn index) Q (external, initial) =
        finIteratedLIntegral (fun j : Fin n => coordinateKernel (index j) external)
          (fun values => Q (external, finiteUpdates index values initial)) := by
  induction n with
  | zero =>
      intro index Q external initial
      rfl
  | succ n ih =>
      intro index Q external initial
      rw [List.ofFn_succ]
      change (∫⁻ value,
        orderedUpdateIntegral
          (fun i => (coordinateKernel i).comap
            (Prod.fst : B × ((j : ι) → X j) → B) measurable_fst)
          (List.ofFn (fun j : Fin n => index j.succ)) Q
          (external, Function.update initial (index 0) value)
          ∂coordinateKernel (index 0) external) =
        ∫⁻ value,
          finIteratedLIntegral (fun j : Fin n => coordinateKernel (index j.succ) external)
            (fun tail => Q (external,
              finiteUpdates index
                ((MeasurableEquiv.piFinSuccAbove (fun j => X (index j)) 0).symm
                  (value, tail)) initial)) ∂coordinateKernel (index 0) external
      apply lintegral_congr
      intro value
      rw [ih (fun j : Fin n => index j.succ) Q external
        (Function.update initial (index 0) value)]
      apply congrArg
        (finIteratedLIntegral (fun j : Fin n => coordinateKernel (index j.succ) external))
      funext tail
      let inserted :=
        (MeasurableEquiv.piFinSuccAbove (fun j => X (index j)) 0).symm (value, tail)
      have first : inserted 0 = value :=
        Fin.insertNth_apply_same (α := fun j => X (index j))
          (0 : Fin (n + 1)) value tail
      have later : (fun j : Fin n => inserted j.succ) = tail := by
        funext j
        exact Fin.insertNth_apply_succAbove (α := fun j => X (index j))
          (0 : Fin (n + 1)) value tail j
      change Q (external,
          finiteUpdates (fun j : Fin n => index j.succ) tail
            (Function.update initial (index 0) value)) =
        Q (external,
          finiteUpdates (fun j : Fin n => index j.succ) (fun j => inserted j.succ)
            (Function.update initial (index 0) (inserted 0)))
      rw [later, first]

/-- Executing local laws depending only on the retained external parameter
in an exact complete finite enumeration
is precisely the same Definition818FiniteOrderedJointIntegral ordered joint lower integral, at EVERY initial
tuple and with the external parameter retained verbatim. No independent
replacement is made for laws that actually depend on their prefix. -/
theorem orderedUpdateIntegral_comap_fst_eq_orderedLIntegral
    {n : ℕ} (order : ι ≃ Fin n)
    (coordinateKernel : (i : ι) → Kernel B (X i))
    (Q : (B × ((i : ι) → X i)) → ℝ≥0∞)
    (external : B) (initial : (i : ι) → X i) :
    orderedUpdateIntegral
        (fun i => (coordinateKernel i).comap
          (Prod.fst : B × ((j : ι) → X j) → B) measurable_fst)
        (List.ofFn order.symm) Q (external, initial) =
      orderedLIntegral order (fun i => coordinateKernel i external)
        (fun values => Q (external, values)) := by
  rw [orderedUpdateIntegral_comap_fst_eq_finIterated coordinateKernel
    order.symm Q external initial]
  unfold orderedLIntegral
  apply congrArg
    (finIteratedLIntegral (fun j : Fin n => coordinateKernel (order.symm j) external))
  funext values
  rw [finiteUpdates_equiv order values initial]

/-- Initial-value independence follows because the supplied enumeration
really overwrites every coordinate, not because future values are assigned
an arbitrary law or the terminal kernels have unit mass. -/
theorem orderedUpdateIntegral_comap_fst_eq_of_initial
    {n : ℕ} (order : ι ≃ Fin n)
    (coordinateKernel : (i : ι) → Kernel B (X i))
    (Q : (B × ((i : ι) → X i)) → ℝ≥0∞)
    (external : B) (first later : (i : ι) → X i) :
    orderedUpdateIntegral
        (fun i => (coordinateKernel i).comap
          (Prod.fst : B × ((j : ι) → X j) → B) measurable_fst)
        (List.ofFn order.symm) Q (external, first) =
      orderedUpdateIntegral
        (fun i => (coordinateKernel i).comap
          (Prod.fst : B × ((j : ι) → X j) → B) measurable_fst)
        (List.ofFn order.symm) Q (external, later) := by
  rw [orderedUpdateIntegral_comap_fst_eq_orderedLIntegral order coordinateKernel Q external first,
    orderedUpdateIntegral_comap_fst_eq_orderedLIntegral order coordinateKernel Q external later]

end

end Boltzmann.Molecule.FiniteIndependentUpdateIntegral

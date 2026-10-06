module

public import Boltzmann.Molecule.Definition818FiniteIndependentUpdateIntegral
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Real finite independent coordinate updates with the complete continuation

The actual terminal-source consumer needs real, rather than nonnegative,
nested integrals. The measures here are constant independent coordinate
measures; no kernel, probability normalization or source identity is supplied.
The incoming external parameter and complete dependent tuple are retained.
Repeated coordinates are allowed in the list recursion, with literal sequential
overwriting. Only the final complete-enumeration identity uses an equivalence.

The real finite integral has exactly the recursive equations of the private
finite integral in ActualTerminalOrderedJointPairing. The enumeration theorem
is an equality of the same nested integrals, not Fubini or a reordering. It
does not assert joint integrability. Continuation measurability is separately
proved from measurable Q and sigma-finite coordinate measures, including the
total Bochner integral's nonintegrable case. Empty lists retain Q itself.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.FiniteRealUpdateIntegral

open Classical MeasureTheory
open FiniteDependentUpdateIntegral

universe u

noncomputable section

/-- The same head-outermost real finite integral used by the actual
terminal ordered pairing, with every dependent coordinate inserted literally. -/
def finIteratedIntegral : {n : ℕ} → {X : Fin n → Type u} →
    [∀ i, MeasurableSpace (X i)] → (μ : ∀ i, Measure (X i)) →
    ((∀ i, X i) → ℝ) → ℝ
  | 0, _, _, _, Q => Q (fun i => Fin.elim0 i)
  | n + 1, X, _, μ, Q =>
      ∫ x : X 0,
        finIteratedIntegral (fun i : Fin n => μ ((0 : Fin (n + 1)).succAbove i))
          (fun tail => Q ((MeasurableEquiv.piFinSuccAbove X 0).symm (x, tail))) ∂μ 0

/-- Genuine joint L1 supplies finite dependent real Fubini in this exact
order. This does not infer integrability from measurability of the test. -/
theorem integral_pi_eq_finIterated
    {n : ℕ} {X : Fin n → Type u} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (Q : (∀ i, X i) → ℝ) (hQ : Integrable Q (Measure.pi μ)) :
    (∫ input, Q input ∂Measure.pi μ) = finIteratedIntegral μ Q := by
  induction n with
  | zero =>
      rw [Measure.pi_of_empty μ (fun i => Fin.elim0 i)]
      exact integral_dirac _ _
  | succ n induction =>
      let chart := MeasurableEquiv.piFinSuccAbove X 0
      have preserving := (measurePreserving_piFinSuccAbove μ 0).symm
      have jointL1 := preserving.integrable_comp_of_integrable hQ
      calc
        _ = ∫ input, Q (chart.symm input)
            ∂(μ 0).prod (Measure.pi fun i : Fin n => μ ((0 : Fin (n + 1)).succAbove i)) :=
          (preserving.integral_comp chart.symm.measurableEmbedding Q).symm
        _ = ∫ x : X 0, ∫ tail, Q (chart.symm (x, tail))
            ∂Measure.pi (fun i : Fin n => μ ((0 : Fin (n + 1)).succAbove i)) ∂μ 0 :=
          integral_prod _ jointL1
        _ = finIteratedIntegral μ Q := by
          apply integral_congr_ae
          filter_upwards [jointL1.prod_right_ae] with x hx
          exact induction _ _ hx

variable {B : Type*} [MeasurableSpace B]
  {ι : Type*} [DecidableEq ι] {X : ι → Type u}
  [∀ i, MeasurableSpace (X i)]

/-- Independent coordinate measures update the actual full tuple. The
head step is outermost, and later steps see its updated coordinate. -/
def orderedUpdateIntegral (μ : (i : ι) → Measure (X i)) :
    List ι → ((B × ((j : ι) → X j)) → ℝ) →
      (B × ((j : ι) → X j)) → ℝ
  | [], Q => Q
  | i :: rest, Q => fun input =>
      ∫ value, orderedUpdateIntegral μ rest Q (coordinateUpdate i input value) ∂μ i

/-- Parameterized real integration proves measurability of the ENTIRE
continuation; it is not assumed anew at successive native-source calls. -/
theorem measurable_orderedUpdateIntegral
    (μ : (i : ι) → Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (order : List ι) {Q : (B × ((j : ι) → X j)) → ℝ}
    (measurableQ : Measurable Q) :
    Measurable (orderedUpdateIntegral μ order Q) := by
  induction order with
  | nil => exact measurableQ
  | cons i rest ih =>
      have joint : Measurable
          (fun pair : (B × ((j : ι) → X j)) × X i =>
            orderedUpdateIntegral μ rest Q (coordinateUpdate i pair.1 pair.2)) :=
        ih.comp (measurable_coordinateUpdate (B := B) (X := X) i)
      change Measurable (fun input =>
        ∫ value, orderedUpdateIntegral μ rest Q (coordinateUpdate i input value) ∂μ i)
      exact (joint.stronglyMeasurable.integral_prod_right' (ν := μ i)).measurable

private def finiteUpdates : {n : ℕ} → (index : Fin n → ι) →
    ((j : Fin n) → X (index j)) → ((i : ι) → X i) → ((i : ι) → X i)
  | 0, _, _, initial => initial
  | n + 1, index, values, initial =>
      finiteUpdates (fun j : Fin n => index j.succ) (fun j => values j.succ)
        (Function.update initial (index 0) (values 0))

omit [∀ i, MeasurableSpace (X i)] in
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

private theorem finiteUpdates_equiv {n : ℕ} (order : ι ≃ Fin n)
    (values : (j : Fin n) → X (order.symm j)) (initial : (i : ι) → X i) :
    finiteUpdates order.symm values initial =
      MeasurableEquiv.piCongrLeft X order.symm values := by
  funext point
  obtain ⟨j, rfl⟩ := order.symm.surjective point
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  exact finiteUpdates_apply_index order.symm order.symm.injective values initial j

omit [MeasurableSpace B] in
/-- This intermediate equality allows repeated indices: its final tuple
records each actual overwrite in the supplied order. -/
private theorem orderedUpdateIntegral_eq_finIterated_updates
    (μ : (i : ι) → Measure (X i)) {n : ℕ} :
    ∀ (index : Fin n → ι) (Q : (B × ((i : ι) → X i)) → ℝ)
      (external : B) (initial : (i : ι) → X i),
      orderedUpdateIntegral μ (List.ofFn index) Q (external, initial) =
        finIteratedIntegral (fun j : Fin n => μ (index j))
          (fun values => Q (external, finiteUpdates index values initial)) := by
  induction n with
  | zero =>
      intro index Q external initial
      rfl
  | succ n ih =>
      intro index Q external initial
      rw [List.ofFn_succ]
      change (∫ value,
        orderedUpdateIntegral μ (List.ofFn (fun j : Fin n => index j.succ)) Q
          (external, Function.update initial (index 0) value) ∂μ (index 0)) =
        ∫ value,
          finIteratedIntegral (fun j : Fin n => μ (index j.succ))
            (fun tail => Q (external,
              finiteUpdates index
                ((MeasurableEquiv.piFinSuccAbove (fun j => X (index j)) 0).symm
                  (value, tail)) initial)) ∂μ (index 0)
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun value => ?_
      refine (ih (fun j : Fin n => index j.succ) Q external
        (Function.update initial (index 0) value)).trans ?_
      apply congrArg (finIteratedIntegral (fun j : Fin n => μ (index j.succ)))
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

omit [MeasurableSpace B] in
/-- A complete actual enumeration overwrites every initial coordinate.
This identifies the SAME real nested integral, including the empty carrier,
without exchanging order or assuming measurable Q, L1, or normalized mass. -/
theorem orderedUpdateIntegral_eq_finIterated
    {n : ℕ} (order : ι ≃ Fin n) (μ : (i : ι) → Measure (X i))
    (Q : (B × ((i : ι) → X i)) → ℝ)
    (external : B) (initial : (i : ι) → X i) :
    orderedUpdateIntegral μ (List.ofFn order.symm) Q (external, initial) =
      finIteratedIntegral (fun j : Fin n => μ (order.symm j))
        (fun values => Q (external, MeasurableEquiv.piCongrLeft X order.symm values)) := by
  rw [orderedUpdateIntegral_eq_finIterated_updates μ order.symm Q external initial]
  apply congrArg (finIteratedIntegral (fun j : Fin n => μ (order.symm j)))
  funext values
  rw [finiteUpdates_equiv order values initial]

end
end Boltzmann.Molecule.FiniteRealUpdateIntegral

module

public import Boltzmann.Molecule.Definition73SelectedClockRestoration
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Native finite selected-clock product transport and insertion

These are measure identities on the literal selected schedule subtypes.
The actual castSucc clock map transports the old product without changing
any clock law. Inserting a genuinely new index adds exactly its specified
clock law, including zero laws and empty old selections. No probability,
normalization, independence from other history data, or chronology claim
is assumed. The test identities retain an arbitrary complete observable.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.SelectedClockPiTransport

open Classical MeasureTheory SelectedClockRestoration
open scoped ENNReal

noncomputable section

/-- Exact product transport on the native finite carriers, proved on
rectangles. The explicit map is ordinary reindexing, with no encoding. -/
theorem map_pi_reindex {I J Y : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace Y] (equiv : I ≃ J)
    (mu : I → Measure Y) [∀ i, SigmaFinite (mu i)] :
    (Measure.pi mu).map (fun clocks j => clocks (equiv.symm j)) =
      Measure.pi (fun j => mu (equiv.symm j)) := by
  refine (Measure.pi_eq (fun s hs => ?_)).symm
  have hmap : Measurable (fun clocks : I → Y => fun j => clocks (equiv.symm j)) := by
    exact Measurable.of_eval (fun j => measurable_pi_apply (equiv.symm j))
  rw [Measure.map_apply hmap (MeasurableSet.univ_pi hs)]
  have preimage :
      (fun clocks : I → Y => fun j => clocks (equiv.symm j)) ⁻¹' Set.pi Set.univ s =
        Set.pi Set.univ (fun i => s (equiv i)) := by
    ext clocks
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h i
      simpa only [Equiv.symm_apply_apply] using h (equiv i)
    · intro h j
      simpa only [Equiv.apply_symm_apply] using h (equiv.symm j)
  rw [preimage, Measure.pi_pi]
  simpa only [Equiv.symm_apply_apply] using
    equiv.prod_comp (fun j => mu (equiv.symm j) (s j))

variable {count : ℕ}

/-- The actual selected-prefix castSucc map preserves the literal product
and its individual original clock laws. -/
theorem map_pi_succClocks (selection : Finset (Fin count))
    (mu : selection → Measure ℝ) [∀ i, SigmaFinite (mu i)] :
    (Measure.pi mu).map (succClocks selection) =
      Measure.pi (fun i => mu ((selectedSuccEquiv selection).symm i)) :=
  map_pi_reindex (selectedSuccEquiv selection) mu

/-- An arbitrary complete test has the exact original selected-clock
integral after castSucc, not merely agreement of product tests. -/
theorem lintegral_pi_succClocks (selection : Finset (Fin count))
    (mu : selection → Measure ℝ) [∀ i, SigmaFinite (mu i)]
    {Q : (selectedSucc selection → ℝ) → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ clocks, Q clocks
      ∂Measure.pi (fun i => mu ((selectedSuccEquiv selection).symm i))) =
      ∫⁻ clocks, Q (succClocks selection clocks) ∂Measure.pi mu := by
  rw [← map_pi_succClocks selection mu]
  exact lintegral_map hQ (measurable_succClocks selection)

/-- Original laws at old selected slots and the supplied law at the
inserted slot. The dependent branch retains the exact subtype member. -/
def insertClockMeasures (selection : Finset (Fin count)) (index : Fin count)
    (mu : selection → Measure ℝ) (nu : Measure ℝ) :
    ↥(insert index selection) → Measure ℝ :=
  fun position => if same : position.val = index then nu
    else mu ⟨position.val, (Finset.mem_insert.mp position.property).resolve_left same⟩

theorem insertClockMeasures_at (selection : Finset (Fin count)) (index : Fin count)
    (mu : selection → Measure ℝ) (nu : Measure ℝ) :
    insertClockMeasures selection index mu nu
        ⟨index, Finset.mem_insert_self index selection⟩ = nu := by
  simp [insertClockMeasures]

theorem insertClockMeasures_old (selection : Finset (Fin count)) (index : Fin count)
    (fresh : index ∉ selection) (mu : selection → Measure ℝ) (nu : Measure ℝ)
    (position : selection) :
    insertClockMeasures selection index mu nu
        ⟨position.val, Finset.mem_insert_of_mem position.property⟩ = mu position := by
  have different : position.val ≠ index := fun same => fresh (same ▸ position.property)
  simp only [insertClockMeasures, dite_eq_right different]

/-- Sigma-finiteness of the inserted factors follows from the actual
factors; no extra finiteness property of the inserted product is assumed. -/
theorem sigmaFinite_insertClockMeasures (selection : Finset (Fin count)) (index : Fin count)
    (mu : selection → Measure ℝ) [∀ i, SigmaFinite (mu i)]
    (nu : Measure ℝ) [SigmaFinite nu] (position : ↥(insert index selection)) :
    SigmaFinite (insertClockMeasures selection index mu nu position) := by
  unfold insertClockMeasures
  split <;> infer_instance

private theorem prod_insertSubtype (selection : Finset (Fin count)) (index : Fin count)
    (fresh : index ∉ selection) (f : ↥(insert index selection) → ℝ≥0∞) :
    (∏ position, f position) =
      f ⟨index, Finset.mem_insert_self index selection⟩ *
        ∏ position : selection,
          f ⟨position.val, Finset.mem_insert_of_mem position.property⟩ := by
  rw [← (Finset.subtypeInsertEquivOption fresh).symm.prod_comp f]
  simp only [univ_option, Finset.prod_insertNone]
  rfl

/-- Adding one genuinely new selected atom gives exactly the original
product of its law and all old laws on the literal inserted subtype. -/
theorem map_pi_prod_insertClocks (selection : Finset (Fin count)) (index : Fin count)
    (fresh : index ∉ selection) (mu : selection → Measure ℝ)
    [∀ i, SigmaFinite (mu i)] (nu : Measure ℝ) [SigmaFinite nu] :
    ((Measure.pi mu).prod nu).map
        (fun point => insertClocks selection index point.1 point.2) =
      Measure.pi (insertClockMeasures selection index mu nu) := by
  letI : ∀ position, SigmaFinite (insertClockMeasures selection index mu nu position) :=
    sigmaFinite_insertClockMeasures selection index mu nu
  refine (Measure.pi_eq (fun s hs => ?_)).symm
  rw [Measure.map_apply (measurable_insertClocks selection index)
    (MeasurableSet.univ_pi hs)]
  have preimage :
      (fun point : (selection → ℝ) × ℝ =>
        insertClocks selection index point.1 point.2) ⁻¹' Set.pi Set.univ s =
      (Set.pi Set.univ (fun position : selection =>
        s ⟨position.val, Finset.mem_insert_of_mem position.property⟩)) ×ˢ
        s ⟨index, Finset.mem_insert_self index selection⟩ := by
    ext point
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      constructor
      · intro position
        have different : position.val ≠ index :=
          fun same => fresh (same ▸ position.property)
        simpa only [insertClocks_old selection index point.1 point.2 position different]
          using h ⟨position.val, Finset.mem_insert_of_mem position.property⟩
      · simpa only [insertClocks_at] using
          h ⟨index, Finset.mem_insert_self index selection⟩
    · rintro ⟨hold, hnew⟩ position
      by_cases same : position.val = index
      · have equal : position = ⟨index, Finset.mem_insert_self index selection⟩ :=
          Subtype.ext same
        simpa only [equal, insertClocks_at] using hnew
      · have selected : position.val ∈ selection :=
          (Finset.mem_insert.mp position.property).resolve_left same
        simpa only [insertClocks, dite_eq_right same] using hold ⟨position.val, selected⟩
  rw [preimage, Measure.prod_prod, Measure.pi_pi,
    prod_insertSubtype selection index fresh, insertClockMeasures_at]
  have oldFactors :
      (∏ position : selection,
        insertClockMeasures selection index mu nu
          ⟨position.val, Finset.mem_insert_of_mem position.property⟩
          (s ⟨position.val, Finset.mem_insert_of_mem position.property⟩)) =
        ∏ position : selection,
          mu position (s ⟨position.val, Finset.mem_insert_of_mem position.property⟩) := by
    apply Finset.prod_congr rfl
    intro position _
    rw [insertClockMeasures_old selection index fresh]
  rw [oldFactors, mul_comm]

/-- The complete inserted-clock test is integrated against the actual old
product and the one new law. No factorization of the test is used. -/
theorem lintegral_pi_insertClocks (selection : Finset (Fin count)) (index : Fin count)
    (fresh : index ∉ selection) (mu : selection → Measure ℝ)
    [∀ i, SigmaFinite (mu i)] (nu : Measure ℝ) [SigmaFinite nu]
    {Q : (↥(insert index selection) → ℝ) → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ clocks, Q clocks ∂Measure.pi (insertClockMeasures selection index mu nu)) =
      ∫⁻ oldClocks, ∫⁻ time, Q (insertClocks selection index oldClocks time)
        ∂nu ∂Measure.pi mu := by
  rw [← map_pi_prod_insertClocks selection index fresh mu nu,
    lintegral_map hQ (measurable_insertClocks selection index)]
  exact lintegral_prod _ (hQ.comp (measurable_insertClocks selection index)).aemeasurable

/-- The external parameter remains in the SAME arbitrary joint test after
selected-prefix relabeling. -/
theorem lintegral_joint_pi_succClocks {X : Type*} [MeasurableSpace X]
    (selection : Finset (Fin count)) (mu : selection → Measure ℝ)
    [∀ i, SigmaFinite (mu i)]
    {Q : X × (selectedSucc selection → ℝ) → ℝ≥0∞} (hQ : Measurable Q) (x : X) :
    (∫⁻ clocks, Q (x, clocks)
      ∂Measure.pi (fun i => mu ((selectedSuccEquiv selection).symm i))) =
      ∫⁻ clocks, Q (x, succClocks selection clocks) ∂Measure.pi mu :=
  lintegral_pi_succClocks selection mu (hQ.comp measurable_prodMk_left)

/-- The external parameter and every original selected clock stay in the
SAME joint test when the new signed time is inserted. -/
theorem lintegral_joint_pi_insertClocks {X : Type*} [MeasurableSpace X]
    (selection : Finset (Fin count)) (index : Fin count) (fresh : index ∉ selection)
    (mu : selection → Measure ℝ) [∀ i, SigmaFinite (mu i)]
    (nu : Measure ℝ) [SigmaFinite nu]
    {Q : X × (↥(insert index selection) → ℝ) → ℝ≥0∞} (hQ : Measurable Q) (x : X) :
    (∫⁻ clocks, Q (x, clocks) ∂Measure.pi (insertClockMeasures selection index mu nu)) =
      ∫⁻ oldClocks, ∫⁻ time, Q (x, insertClocks selection index oldClocks time)
        ∂nu ∂Measure.pi mu :=
  lintegral_pi_insertClocks selection index fresh mu nu (hQ.comp measurable_prodMk_left)

end

end Boltzmann.Molecule.SelectedClockPiTransport

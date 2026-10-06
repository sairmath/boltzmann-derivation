module

public import Boltzmann.Molecule.Definition73OverlapClockKernel
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# The literal finite product of the original O clock measures

The finite clock block is parameter measurable without normalizing its
fibers. Its value is definitionally the original `Measure.pi`, indexed by
the supplied finite type, including the empty type. Each radial-time law
contains exactly one original incoming flux. Zero clock fibers are retained.

The general measurability argument uses the measurable rectangle pi-system
and finite measures; it does not replace the native carrier by an encoding.
The complete observable can depend jointly on the original parameter and
every signed clock. No independence from the parameter, chronology removal,
physical acceptance, or complete cut-source correspondence is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.FiniteClockPiKernel

open Classical MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

section General

variable {I X : Type*} [Fintype I] [MeasurableSpace X]
    {Y : I → Type*} [∀ i, MeasurableSpace (Y i)]

/-- A parameter-measurable finite family of finite measures has a measurable
LITERAL product law. No probability or nonzero-mass premise is required. -/
theorem measurable_pi_of_finite_fibers
    (mu : X → ∀ i, Measure (Y i)) [∀ x i, IsFiniteMeasure (mu x i)]
    (hmu : ∀ i, Measurable (fun x => mu x i)) :
    Measurable (fun x => Measure.pi (mu x)) := by
  apply Measurable.measure_of_isPiSystem generateFrom_pi.symm isPiSystem_pi
  · rintro _ ⟨s, hs, rfl⟩
    simp_rw [Measure.pi_pi]
    exact Finset.measurable_fun_prod Finset.univ (fun i _ =>
      (Measure.measurable_coe (hs i (Set.mem_univ i))).comp (hmu i))
  · simp_rw [Measure.pi_univ]
    exact Finset.measurable_fun_prod Finset.univ (fun i _ =>
      (Measure.measurable_coe MeasurableSet.univ).comp (hmu i))

end General

section Clocks

open OverlapClockKernel

variable {I X : Type*} [Fintype I] [MeasurableSpace X] (d : ℕ)
    (input : X → I → (ℝ × (PhasePoint d × PhasePoint d)))
    (hinput : ∀ i, Measurable (fun x => input x i))

/-- The native finite product of independent original O clock laws, with
their common external parameter retained. This is not a normalized product. -/
def finiteOverlapClockKernel : Kernel X (I → ℝ) where
  toFun x := Measure.pi (fun i => overlapClockKernel d (input x i))
  measurable' := by
    letI : ∀ x i, IsFiniteMeasure (overlapClockKernel d (input x i)) :=
      fun x i => isFiniteMeasure_overlapClockKernel (input x i).1 (input x i).2
    exact measurable_pi_of_finite_fibers
      (fun x i => overlapClockKernel d (input x i))
      (fun i => (overlapClockKernel d).measurable.comp (hinput i))

/-- The fiber is literally the same finite-index `Measure.pi`. -/
theorem finiteOverlapClockKernel_apply (x : X) :
    finiteOverlapClockKernel d input hinput x =
      Measure.pi (fun i => overlapClockKernel d (input x i)) := rfl

/-- The actual clock product keeps the product of actual masses on boxes,
including zero masses. -/
theorem finiteOverlapClockKernel_apply_pi (x : X) (s : I → Set ℝ) :
    finiteOverlapClockKernel d input hinput x (Set.pi Set.univ s) =
      ∏ i, overlapClockKernel d (input x i) (s i) := by
  letI : ∀ i, IsFiniteMeasure (overlapClockKernel d (input x i)) :=
    fun i => isFiniteMeasure_overlapClockKernel (input x i).1 (input x i).2
  exact Measure.pi_pi _ _

/-- Every finite clock block has mass at most one, not necessarily one. -/
theorem finiteOverlapClockKernel_mass_le_one (x : X) :
    finiteOverlapClockKernel d input hinput x Set.univ ≤ 1 := by
  letI : ∀ i, IsFiniteMeasure (overlapClockKernel d (input x i)) :=
    fun i => isFiniteMeasure_overlapClockKernel (input x i).1 (input x i).2
  rw [finiteOverlapClockKernel_apply, Measure.pi_univ]
  exact Finset.prod_le_one' (fun i _ =>
    overlapClockKernel_mass_le_one (input x i).1 (input x i).2)

/-- Uniform finiteness follows from the proved original clock mass bound. -/
theorem isFiniteKernel_finiteOverlapClockKernel :
    IsFiniteKernel (finiteOverlapClockKernel d input hinput) := by
  exact ⟨1, by simp, finiteOverlapClockKernel_mass_le_one d input hinput⟩

/-- S-finiteness is a consequence, never an assumed clock-block property. -/
theorem isSFiniteKernel_finiteOverlapClockKernel :
    IsSFiniteKernel (finiteOverlapClockKernel d input hinput) := by
  letI := isFiniteKernel_finiteOverlapClockKernel d input hinput
  infer_instance

/-- With no selected atoms, the unchanged empty clock assignment has unit
Dirac law. This is the actual empty product, not a special normalization. -/
theorem finiteOverlapClockKernel_of_empty [IsEmpty I] (x : X) :
    finiteOverlapClockKernel d input hinput x =
      Measure.dirac (fun i : I => isEmptyElim i) := by
  exact Measure.pi_of_empty _ _

include hinput in
/-- The complete joint test remains measurable after integrating every
selected clock, with the external parameter held fixed. -/
theorem measurable_lintegral_finiteOverlapClockKernel
    {Q : X × (I → ℝ) → ℝ≥0∞} (hQ : Measurable Q) :
    Measurable (fun x => ∫⁻ clocks, Q (x, clocks)
      ∂Measure.pi (fun i => overlapClockKernel d (input x i))) := by
  letI := isSFiniteKernel_finiteOverlapClockKernel d input hinput
  exact hQ.lintegral_kernel_prod_right'
    (κ := finiteOverlapClockKernel d input hinput)

/-- The same arbitrary joint observable has the exact native finite clock
representation under an arbitrary s-finite external source. -/
theorem lintegral_compProd_finiteOverlapClockKernel
    (source : Measure X) [SFinite source]
    {Q : X × (I → ℝ) → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ joint, Q joint ∂(source ⊗ₘ finiteOverlapClockKernel d input hinput)) =
      ∫⁻ x, ∫⁻ clocks, Q (x, clocks)
        ∂Measure.pi (fun i => overlapClockKernel d (input x i)) ∂source := by
  letI := isSFiniteKernel_finiteOverlapClockKernel d input hinput
  exact Measure.lintegral_compProd hQ

end Clocks

end

end Boltzmann.Molecule.FiniteClockPiKernel

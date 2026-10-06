module

public import Boltzmann.Molecule.Definition73ResidualDiracJointAssembly
public import Boltzmann.Molecule.Definition73ResidualDiracInverseValue
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Compact tests against the existing residual-Dirac joint measure

Locked source: arXiv:2408.07818v3, COMPLETE Definition 7.3, Remark 7.4,
the Proposition 7.5 proof and Remarks 7.6--7.7, printed pages 64--67.
Every continuous compact joint test is integrable against the EXISTING
independent residual-Dirac joint history measure. Its integral is exactly
the ordinary original-bottom integral of its actual residual-Dirac fibers.
No new measure or normalization is defined.

The proved zero-or-unit-Dirac formula gives integrability of each fiber
without a solution or mass-one assumption. A global bound for the compact
joint test bounds each integral of its norm by a constant on the compact
bottom projection of its support, and by zero outside that projection.
This is an integrable bound for the ORIGINAL bottom volume. Genuine kernel
measurability and the composition-product L1 criterion then justify the
actual Bochner composition-product integral formula.

The legacy joint measure's derived bottom finite enumeration is explicitly
identified with the native one using uniqueness of Fintype instances; no
bottom volume or carrier is replaced. Every real diameter, natural dimension,
signed compact test, empty bottom and empty atom carrier remains. There is
no positive-diameter, prescribed-flow, full Delta or Proposition 7.5 claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private theorem residualDiracJointHistoryMeasure_eq_native_compProd
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    schedule.definition73ResidualDiracJointHistoryMeasure (d := d)
        hpath presentations epsilon =
      (volume : Measure (Definition73BottomEndPhaseConfiguration d M)) ⊗ₘ
        schedule.definition73ResidualDiracKernel hpath presentations epsilon := by
  have bottomVolume :
      (letI : Fintype M.BottomEnd := Fintype.ofFinite M.BottomEnd
       (volume : Measure (Definition73BottomEndPhaseConfiguration d M))) =
        (volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
    have same : Fintype.ofFinite M.BottomEnd =
        Subtype.fintype M.IsBottomEnd := Subsingleton.elim _ _
    exact congrArg (fun enumeration : Fintype M.BottomEnd ↦
      (show Measure (Definition73BottomEndPhaseConfiguration d M) from
      @volume (Definition73BottomEndPhaseConfiguration d M)
        (@MeasureSpace.pi M.BottomEnd enumeration (fun _ ↦ PhasePoint d)
          (fun _ ↦ inferInstance)))) same
  unfold RawIncidence.Definition73AtomLinearization.definition73ResidualDiracJointHistoryMeasure
  rw [bottomVolume]

/-- Every continuous compact original joint test is genuinely L1 for the
independently defined residual-Dirac joint measure, at every real diameter. -/
theorem integrable_definition73ResidualDiracJointHistoryMeasure_compact
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (Q : (Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d)) → ℝ)
    (hQ : Continuous Q) (hcompact : HasCompactSupport Q) :
    Integrable Q (schedule.definition73ResidualDiracJointHistoryMeasure
      hpath presentations epsilon) := by
  letI : BorelSpace (Definition73LocalPhaseTimeOutput d) := by
    change BorelSpace (((Position d × Velocity d) × (Position d × Velocity d)) × ℝ)
    infer_instance
  letI : SecondCountableTopology (Definition73LocalPhaseTimeOutput d) := by
    change SecondCountableTopology
      (((Position d × Velocity d) × (Position d × Velocity d)) × ℝ)
    infer_instance
  letI : BorelSpace (Definition73BottomEndPhaseConfiguration d M) := by
    change BorelSpace (M.BottomEnd → PhasePoint d)
    infer_instance
  letI : SecondCountableTopology (Definition73BottomEndPhaseConfiguration d M) := by
    change SecondCountableTopology (M.BottomEnd → PhasePoint d)
    infer_instance
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by infer_instance
  letI : SigmaFinite (volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
    change SigmaFinite (Measure.pi fun _ : M.BottomEnd => (volume : Measure (PhasePoint d)))
    infer_instance
  letI : IsFiniteMeasureOnCompacts (volume : Measure (PhasePoint d)) := by infer_instance
  letI : IsFiniteMeasureOnCompacts
      (volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
    change IsFiniteMeasureOnCompacts
      (Measure.pi fun _ : M.BottomEnd => (volume : Measure (PhasePoint d)))
    infer_instance
  let kernel := schedule.definition73ResidualDiracKernel (d := d) hpath presentations epsilon
  letI : IsSFiniteKernel kernel :=
    schedule.isSFiniteKernel_definition73ResidualDiracKernel hpath presentations epsilon
  have strong : StronglyMeasurable Q := hQ.measurable.stronglyMeasurable
  have fibers : ∀ bottom : Definition73BottomEndPhaseConfiguration d M,
      Integrable (fun outputs => Q (bottom, outputs)) (kernel bottom) := by
    intro bottom
    change Integrable (fun outputs => Q (bottom, outputs))
      (definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom)
    rw [definition73FixedBottomResidualDiracMeasure_eq_if_literal_zero_mem_image
      schedule hpath presentations epsilon bottom]
    split_ifs
    · exact integrable_dirac'
        (strong.comp_measurable measurable_prodMk_left) (by simp)
    · exact integrable_zero_measure
  obtain ⟨bound, bounded⟩ := hcompact.exists_bound_of_continuous hQ
  have compactBottom : IsCompact (Prod.fst '' tsupport Q) :=
    hcompact.isCompact.image continuous_fst
  have integrableBound : Integrable
      ((Prod.fst '' tsupport Q).indicator (fun _ => max bound 0))
      (volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
    apply (integrable_indicator_iff compactBottom.measurableSet).2
    exact integrableOn_const compactBottom.measure_lt_top.ne
  have normFiberBound (bottom : Definition73BottomEndPhaseConfiguration d M) :
      ‖∫ outputs, ‖Q (bottom, outputs)‖ ∂kernel bottom‖ ≤
        (Prod.fst '' tsupport Q).indicator (fun _ => max bound 0) bottom := by
    by_cases bottomMember : bottom ∈ Prod.fst '' tsupport Q
    · rw [Set.indicator_of_mem bottomMember]
      change ‖∫ outputs, ‖Q (bottom, outputs)‖
        ∂definition73FixedBottomResidualDiracMeasure
          hpath presentations epsilon bottom‖ ≤ max bound 0
      rw [integral_definition73FixedBottomResidualDiracMeasure_eq_inverse_value
        schedule hpath presentations epsilon bottom (fun outputs => ‖Q (bottom, outputs)‖)]
      split_ifs <;> simp only [norm_norm, norm_zero]
      · exact (bounded _).trans (le_max_left bound 0)
      · exact le_max_right bound 0
    · rw [Set.indicator_of_notMem bottomMember]
      have sectionZero : ∀ outputs : M.Atom → Definition73LocalPhaseTimeOutput d,
          Q (bottom, outputs) = 0 := by
        intro outputs
        by_contra nonzero
        exact bottomMember ⟨(bottom, outputs), subset_tsupport Q nonzero, rfl⟩
      simp only [sectionZero, norm_zero, integral_zero, le_refl]
  have normFiberIntegrable : Integrable
      (fun bottom => ∫ outputs, ‖Q (bottom, outputs)‖ ∂kernel bottom)
      (volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
    exact integrableBound.mono'
      (strong.norm.integral_kernel_prod_right' (κ := kernel)).aestronglyMeasurable
      (Filter.Eventually.of_forall normFiberBound)
  rw [residualDiracJointHistoryMeasure_eq_native_compProd schedule hpath presentations epsilon]
  exact (Measure.integrable_compProd_iff
    (μ := (volume : Measure (Definition73BottomEndPhaseConfiguration d M)))
    (κ := kernel) strong.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall fibers, normFiberIntegrable⟩

/-- The actual existing joint residual-Dirac integral equals the literal
ordinary-bottom integral of the actual fibers, with integrability derived
from continuity and compact support rather than supplied as a premise. -/
theorem integral_definition73ResidualDiracJointHistoryMeasure_compact
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (Q : (Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d)) → ℝ)
    (hQ : Continuous Q) (hcompact : HasCompactSupport Q) :
    (∫ history, Q history ∂schedule.definition73ResidualDiracJointHistoryMeasure
      hpath presentations epsilon) =
      ∫ bottom : Definition73BottomEndPhaseConfiguration d M,
        ∫ outputs, Q (bottom, outputs)
          ∂definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by infer_instance
  letI : SigmaFinite (volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
    change SigmaFinite (Measure.pi fun _ : M.BottomEnd => (volume : Measure (PhasePoint d)))
    infer_instance
  let kernel := schedule.definition73ResidualDiracKernel (d := d) hpath presentations epsilon
  letI : IsSFiniteKernel kernel :=
    schedule.isSFiniteKernel_definition73ResidualDiracKernel hpath presentations epsilon
  have integrable := integrable_definition73ResidualDiracJointHistoryMeasure_compact
    schedule hpath presentations epsilon Q hQ hcompact
  rw [residualDiracJointHistoryMeasure_eq_native_compProd schedule hpath presentations epsilon]
    at integrable ⊢
  exact Measure.integral_compProd
    (μ := (volume : Measure (Definition73BottomEndPhaseConfiguration d M)))
    (κ := kernel) integrable

end

end Boltzmann.Molecule

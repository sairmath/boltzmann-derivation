module

public import Boltzmann.Molecule.Definition73FullRegularAssociatedIntegral

/-!
# Original single-empty-end source and its literal normalization

Locked source: arXiv:2408.07818v3, Proposition 9.1(4),
equation (9.8), printed pages 75--77, using Definition 7.3 (7.6).
The actual original edge carrier has one empty end and no atoms. Its raw
scheduled source is the image of one PhasePoint volume, without an assumed unit-mass normalization.
The original star/time observable is retained through the existing exact
full associated chart. Fullness and the one-star normalization are derived.
No event time, flux, sphere, support bound, or extra source-law premise is
inserted. All real epsilon and natural dimensions retain the existing
totalized integer-power convention. The source remains regular-only.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualEmptyEndSource

open Classical MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

attribute [local instance 2000] Fintype.ofFinite

/-- A literal single empty end has no fixed end; fullness is a conclusion. -/
theorem isFull
    (edge : M.Edge) (only : ∀ other : M.Edge, other = edge)
    (empty : M.edgeForm edge = .emptyEnd) : M.IsFull := by
  apply M.isFull_iff_no_fixedEnd.mpr
  intro other fixed
  have form : M.edgeForm other = .emptyEnd := by rw [only other, empty]
  rw [form] at fixed
  cases fixed

/-- The actual one-star, zero-atom exponent leaves the inverse radius power,
with no positivity assumption and no truncation of the integer difference. -/
theorem associatedEpsilonFactor_eq_inv_pow
    (edge : M.Edge) (only : ∀ other : M.Edge, other = edge)
    (empty : M.edgeForm edge = .emptyEnd) (zero : M.atomCount = 0)
    (epsilon : ℝ) :
    definition73AssociatedEpsilonFactor d M epsilon = (epsilon ^ (d - 1))⁻¹ := by
  have stars : M.starEdges = {edge} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    exact ⟨(M.mem_starEdges edge).mpr (Or.inr (Or.inr empty)),
      fun other _ => only other⟩
  have atoms : M.atomNumber = 0 := M.atomNumber_eq_atomCount.trans zero
  simp only [definition73AssociatedEpsilonFactor, definition73AssociatedEpsilonExponent,
    stars, Finset.card_singleton, atoms]
  norm_num only
  simp only [mul_one, zpow_neg, zpow_natCast]

private theorem rawBottomBoundaryKernel_eq_dirac
    (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (zero : M.atomCount = 0) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom =
      Measure.dirac (definition73BottomSeed bottom) := by
  have atoms : List.ofFn schedule.atomAt = [] := by
    calc
      _ = List.ofFn (fun index : Fin 0 =>
          schedule.atomAt (Fin.cast zero.symm index)) :=
        List.ofFn_congr zero schedule.atomAt
      _ = [] := by simp only [List.ofFn_zero]
  rw [schedule.definition73RawBottomBoundaryKernel_apply, atoms]
  simp only [List.map_nil, definition73ForwardKernelComposition_nil, Kernel.id_apply]

/-- The actual zero-step source is ordinary volume on the sole ORIGINAL
bottom phase, pushed to the literal all-edge/time seed. -/
theorem scheduledJointMeasure_eq_map_seed
    (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (edge : M.Edge) (only : ∀ other : M.Edge, other = edge)
    (empty : M.edgeForm edge = .emptyEnd) (zero : M.atomCount = 0)
    (epsilon : ℝ) :
    schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon =
      (volume : Measure (PhasePoint d)).map
        (fun phase => definition73BottomSeed (fun _ : M.BottomEnd => phase)) := by
  letI : Unique M.BottomEnd :=
    { default := ⟨edge, M.isBottomEnd_of_emptyEnd empty⟩
      uniq := fun other => Subtype.ext (only other.val) }
  have singletonVolume : MeasurePreserving
      (MeasurableEquiv.funUnique M.BottomEnd (PhasePoint d))
      (volume : Measure (Definition73BottomEndPhaseConfiguration d M))
      (volume : Measure (PhasePoint d)) :=
    volume_preserving_piUnique (fun _ : M.BottomEnd => PhasePoint d)
  have seedMeasurable : Measurable
      (fun phase : PhasePoint d =>
        definition73BottomSeed (fun _ : M.BottomEnd => phase)) :=
    measurable_definition73BottomSeed.comp
      (measurable_pi_lambda _ (fun _ => measurable_id))
  apply Measure.ext_of_lintegral _
  intro Q hQ
  rw [schedule.lintegral_definition73ScheduledRegularJointMeasure presentations epsilon hQ,
    lintegral_map hQ seedMeasurable]
  calc
    _ = ∫⁻ bottom : Definition73BottomEndPhaseConfiguration d M,
        Q (definition73BottomSeed bottom) ∂volume := by
      apply lintegral_congr
      intro bottom
      rw [rawBottomBoundaryKernel_eq_dirac schedule presentations zero epsilon bottom]
      exact lintegral_dirac' _ hQ
    _ = _ :=
      MeasurePreserving.lintegral_map_equiv
        (fun bottom : Definition73BottomEndPhaseConfiguration d M =>
          Q (definition73BottomSeed bottom))
        (MeasurableEquiv.funUnique M.BottomEnd (PhasePoint d)).symm
        (singletonVolume.symm (MeasurableEquiv.funUnique M.BottomEnd (PhasePoint d)))

/-- Equation (9.8) on the original real associated carrier: the actual
regular source is exactly one phase-volume integral with the literal
remaining epsilon factor. No clock or collision variable is added. -/
theorem lintegral_fullRegularAssociated_normalized
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (edge : M.Edge) (only : ∀ other : M.Edge, other = edge)
    (empty : M.edgeForm edge = .emptyEnd) (zero : M.atomCount = 0)
    (epsilon : ℝ)
    {Q : Definition73RealAssociatedVariables d M → ℝ≥0∞} (hQ : Measurable Q) :
    schedule.definition73FullRegularAssociatedLIntegral
        (isFull edge only empty) hpath presentations epsilon Q =
      ENNReal.ofReal ((epsilon ^ (d - 1))⁻¹) *
        ∫⁻ phase : PhasePoint d,
          Q ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
            (isFull edge only empty)).symm
              (definition73BottomSeed (fun _ : M.BottomEnd => phase))) ∂volume := by
  let full := isFull edge only empty
  let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
    (d := d) full
  have rawMeasurable : Measurable (fun state => Q (chart.symm state)) :=
    hQ.comp chart.symm.measurable
  have seedMeasurable : Measurable
      (fun phase : PhasePoint d =>
        definition73BottomSeed (fun _ : M.BottomEnd => phase)) :=
    measurable_definition73BottomSeed.comp
      (measurable_pi_lambda _ (fun _ => measurable_id))
  have source : ∫⁻ input, Q input
        ∂schedule.definition73FullRegularAssociatedMeasure full hpath presentations epsilon =
      ∫⁻ state, Q (chart.symm state)
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
    rw [← schedule.definition73FullRegularAssociatedMeasure_map_allEdge
      full hpath presentations epsilon]
    rw [lintegral_map rawMeasurable chart.measurable]
    simp only [MeasurableEquiv.symm_apply_apply]
  unfold RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
  rw [associatedEpsilonFactor_eq_inv_pow edge only empty zero epsilon, source,
    scheduledJointMeasure_eq_map_seed schedule presentations edge only empty zero epsilon,
    lintegral_map rawMeasurable seedMeasurable]

end

end Boltzmann.Molecule.ActualEmptyEndSource

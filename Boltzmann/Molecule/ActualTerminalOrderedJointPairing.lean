module

public import Boltzmann.Molecule.ActualTerminalOrderedSource
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Signed joint pairing in the actual complete-terminal order

For Definition 8.16 and Proposition 8.18, use the existing complete terminal
enumeration and independent owner/untouched/time measures. Each terminal's
signed clocks stay inside its own block. ALL original fixed coordinates
are integrated outermost. The SAME joint test is never factored.

Finite dependent Fubini is proved from genuine joint L1; the zero-index
case evaluates the unique empty tuple. Actual source transport then gives
the signed original-source identity and finite ordered absolute integral.
The profile consumer must discharge the explicit original L1 premise.
No native terminal contact-kernel or full P8.18 conclusion is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalOrderedJointPairing

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalClassFamily ActualTerminalClassStarSource ActualTerminalRootGrouping
open FiniteOrderedJointIntegral
open scoped ENNReal

universe u

noncomputable section

private def finIteratedIntegral : {n : ℕ} → {X : Fin n → Type u} →
    [∀ i, MeasurableSpace (X i)] → (μ : ∀ i, Measure (X i)) →
    ((∀ i, X i) → ℝ) → ℝ
  | 0, _, _, _, Q => Q (fun i => Fin.elim0 i)
  | n + 1, X, _, μ, Q =>
      ∫ x : X 0,
        finIteratedIntegral (fun i : Fin n => μ ((0 : Fin (n + 1)).succAbove i))
          (fun tail => Q ((MeasurableEquiv.piFinSuccAbove X 0).symm (x, tail))) ∂μ 0

private theorem finite_pairing
    {n : ℕ} {X : Fin n → Type u} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (Q : (∀ i, X i) → ℝ) (hQ : Integrable Q (Measure.pi μ)) :
    (∫ input, Q input ∂Measure.pi μ) = finIteratedIntegral μ Q ∧
      (∫⁻ input, ‖Q input‖ₑ ∂Measure.pi μ) =
        finIteratedLIntegral μ (fun input => ‖Q input‖ₑ) := by
  induction n with
  | zero =>
      rw [Measure.pi_of_empty μ (fun i => Fin.elim0 i)]
      exact ⟨integral_dirac _ _, lintegral_dirac _ _⟩
  | succ n induction =>
      let chart := MeasurableEquiv.piFinSuccAbove X 0
      have preserving := (measurePreserving_piFinSuccAbove μ 0).symm
      have jointL1 := preserving.integrable_comp_of_integrable hQ
      constructor
      · calc
          _ = ∫ input, Q (chart.symm input)
              ∂(μ 0).prod (Measure.pi fun i : Fin n => μ ((0 : Fin (n + 1)).succAbove i)) :=
            (preserving.integral_comp chart.symm.measurableEmbedding Q).symm
          _ = ∫ x : X 0, ∫ tail, Q (chart.symm (x, tail))
              ∂Measure.pi (fun i : Fin n => μ ((0 : Fin (n + 1)).succAbove i)) ∂μ 0 :=
            integral_prod _ jointL1
          _ = finIteratedIntegral μ Q := by
            apply integral_congr_ae
            filter_upwards [jointL1.prod_right_ae] with x hx
            exact (induction _ _ hx).1
      · calc
          _ = ∫⁻ input, ‖Q (chart.symm input)‖ₑ
              ∂(μ 0).prod (Measure.pi fun i : Fin n => μ ((0 : Fin (n + 1)).succAbove i)) :=
            (preserving.lintegral_comp_emb chart.symm.measurableEmbedding
              (fun input => ‖Q input‖ₑ)).symm
          _ = ∫⁻ x : X 0, ∫⁻ tail, ‖Q (chart.symm (x, tail))‖ₑ
              ∂Measure.pi (fun i : Fin n => μ ((0 : Fin (n + 1)).succAbove i)) ∂μ 0 :=
            lintegral_prod _ jointL1.aestronglyMeasurable.enorm
          _ = finIteratedLIntegral μ (fun input => ‖Q input‖ₑ) := by
            apply lintegral_congr_ae
            filter_upwards [jointL1.prod_right_ae] with x hx
            exact (induction _ _ hx).2

private def finiteOrderedIntegral {ι : Type*} {n : ℕ} {X : ι → Type u}
    [∀ i, MeasurableSpace (X i)] (order : ι ≃ Fin n)
    (μ : ∀ i, Measure (X i)) (Q : (∀ i, X i) → ℝ) : ℝ :=
  finIteratedIntegral (fun i => μ (order.symm i))
    (fun input => Q (MeasurableEquiv.piCongrLeft X order.symm input))

private theorem finite_ordered_pairing
    {ι : Type*} [Fintype ι] {n : ℕ} {X : ι → Type u}
    [∀ i, MeasurableSpace (X i)] (order : ι ≃ Fin n)
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (Q : (∀ i, X i) → ℝ) (hQ : Integrable Q (Measure.pi μ)) :
    (∫ input, Q input ∂Measure.pi μ) = finiteOrderedIntegral order μ Q ∧
      (∫⁻ input, ‖Q input‖ₑ ∂Measure.pi μ) =
        orderedLIntegral order μ (fun input => ‖Q input‖ₑ) := by
  let chart := MeasurableEquiv.piCongrLeft X order.symm
  have preserving := measurePreserving_piCongrLeft μ order.symm
  have facts := finite_pairing (fun i => μ (order.symm i))
    (fun input => Q (chart input)) (preserving.integrable_comp_of_integrable hQ)
  exact ⟨(preserving.integral_comp chart.measurableEmbedding Q).symm.trans facts.1,
    (preserving.lintegral_comp_emb chart.measurableEmbedding
      (fun input => ‖Q input‖ₑ)).symm.trans facts.2⟩

variable {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) (d : ℕ)

local notation "Fixed" => Definition73FixedPhaseConfiguration d data.incidence
local notation "Times" => Definition73RealAtomTimes data.incidence
private abbrev TerminalBlocks :=
  ∀ terminal : TerminalComponent tree, ActualTerminalOrderedSource.TerminalBlock tree d terminal

local notation "Blocks" => TerminalBlocks tree d
local notation "factors" => ActualTerminalOrderedSource.terminalMeasure tree d

private instance phaseSigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private instance phasePiSigmaFinite (I : Type*) [Fintype I] :
    SigmaFinite (volume : Measure (I → PhasePoint d)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

private instance realPiSigmaFinite (I : Type*) [Fintype I] :
    SigmaFinite (volume : Measure (I → ℝ)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

private instance blockSigmaFinite : SigmaFinite (blockMeasure tree d) := by
  letI : SigmaFinite (familyMeasure tree d) := by unfold familyMeasure; infer_instance
  unfold blockMeasure
  infer_instance

private instance terminalSigmaFinite (terminal : TerminalComponent tree) :
    SigmaFinite (factors terminal) := by
  unfold ActualTerminalOrderedSource.terminalMeasure ActualTerminalOrderedSource.terminalPhaseMeasure
  infer_instance

abbrev OriginalInput := (PhaseBlocks tree d × Fixed) × Times

def sourceMeasure : Measure (OriginalInput tree d) :=
  ((blockMeasure tree d).prod (volume : Measure Fixed)).prod (volume : Measure Times)

abbrev NativeInput := Fixed × Blocks

def nativeInputMeasure : Measure (NativeInput tree d) :=
  (volume : Measure Fixed).prod (Measure.pi factors)

/-- Keep the supplied fixed tuple and the actual terminal-grouped clocks. -/
def sourceReader (input : NativeInput tree d) : OriginalInput tree d :=
  let source := ActualTerminalOrderedSource.sourceReader tree d input.2
  ((source.1, input.1), source.2)

/-- The actual chain-source map is a producer, not a new source premise. -/
theorem measurePreserving_sourceReader :
    MeasurePreserving (sourceReader tree d) (nativeInputMeasure tree d) (sourceMeasure tree d) := by
  have expanded := (MeasurePreserving.id (volume : Measure Fixed)).prod
    (ActualTerminalOrderedSource.measurePreserving_sourceReader tree d)
  have associate := MeasurePreserving.symm _
    (measurePreserving_prodAssoc (volume : Measure Fixed)
      (blockMeasure tree d) (volume : Measure Times))
  have swap := (Measure.measurePreserving_swap
    (μ := (volume : Measure Fixed)) (ν := blockMeasure tree d)).prod
      (MeasurePreserving.id (volume : Measure Times))
  exact swap.comp (associate.comp expanded)

theorem integrable_sourceReader_comp {Q : OriginalInput tree d → ℝ}
    (hQ : Integrable Q (sourceMeasure tree d)) :
    Integrable (Q ∘ sourceReader tree d) (nativeInputMeasure tree d) :=
  (measurePreserving_sourceReader tree d).integrable_comp_of_integrable hQ

theorem integral_sourceReader {Q : OriginalInput tree d → ℝ}
    (hQ : Integrable Q (sourceMeasure tree d)) :
    (∫ input, Q (sourceReader tree d input) ∂nativeInputMeasure tree d) =
      ∫ original, Q original ∂sourceMeasure tree d := by
  have preserving := measurePreserving_sourceReader tree d
  have measurableQ : AEStronglyMeasurable Q
      (Measure.map (sourceReader tree d) (nativeInputMeasure tree d)) := by
    rw [preserving.map_eq]
    exact hQ.aestronglyMeasurable
  have law := integral_map preserving.measurable.aemeasurable measurableQ
  rw [preserving.map_eq] at law
  exact law.symm

/-- ALL original fixed phases outermost; the actual complete terminal order
contains each terminal's own untouched coordinates, class roots and clocks. -/
def orderedIntegral (Q : OriginalInput tree d → ℝ) : ℝ :=
  ∫ fixed : Fixed, finiteOrderedIntegral (terminalEquivFin tree) factors
    (fun blocks => Q (sourceReader tree d (fixed, blocks)))

def orderedAbsoluteIntegral (Q : OriginalInput tree d → ℝ) : ℝ≥0∞ :=
  ∫⁻ fixed : Fixed, orderedLIntegral (terminalEquivFin tree) factors
    (fun blocks => ‖Q (sourceReader tree d (fixed, blocks))‖ₑ)

private theorem native_pairing (F : NativeInput tree d → ℝ)
    (hF : Integrable F (nativeInputMeasure tree d)) :
    (∫ input, F input ∂nativeInputMeasure tree d) =
      (∫ fixed : Fixed, finiteOrderedIntegral (terminalEquivFin tree) factors
        (fun blocks => F (fixed, blocks))) ∧
    (∫⁻ input, ‖F input‖ₑ ∂nativeInputMeasure tree d) =
      ∫⁻ fixed : Fixed, orderedLIntegral (terminalEquivFin tree) factors
        (fun blocks => ‖F (fixed, blocks)‖ₑ) := by
  constructor
  · calc
      _ = ∫ fixed : Fixed, ∫ blocks : Blocks, F (fixed, blocks) ∂Measure.pi factors :=
        integral_prod _ hF
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hF.prod_right_ae] with fixed hFixed
        exact (finite_ordered_pairing (terminalEquivFin tree) factors
          (fun blocks => F (fixed, blocks)) hFixed).1
  · calc
      _ = ∫⁻ fixed : Fixed, ∫⁻ blocks : Blocks, ‖F (fixed, blocks)‖ₑ ∂Measure.pi factors :=
        lintegral_prod _ hF.aestronglyMeasurable.enorm
      _ = _ := by
        apply lintegral_congr_ae
        filter_upwards [hF.prod_right_ae] with fixed hFixed
        exact (finite_ordered_pairing (terminalEquivFin tree) factors
          (fun blocks => F (fixed, blocks)) hFixed).2

/-- Original joint L1 proves signed pairing in the actual terminal order. -/
theorem orderedIntegral_eq_original {Q : OriginalInput tree d → ℝ}
    (hQ : Integrable Q (sourceMeasure tree d)) :
    orderedIntegral tree d Q = ∫ original, Q original ∂sourceMeasure tree d := by
  have nativeL1 := integrable_sourceReader_comp tree d hQ
  exact (native_pairing tree d (Q ∘ sourceReader tree d) nativeL1).1.symm.trans
    (integral_sourceReader tree d hQ)

/-- The SAME joint L1 proves finite absolute ordered pairing, without
requiring global Borel profiles or independently supplied slice integrability. -/
theorem orderedAbsoluteIntegral_lt_top {Q : OriginalInput tree d → ℝ}
    (hQ : Integrable Q (sourceMeasure tree d)) :
    orderedAbsoluteIntegral tree d Q < ⊤ := by
  have nativeL1 := integrable_sourceReader_comp tree d hQ
  have equality := (native_pairing tree d (Q ∘ sourceReader tree d) nativeL1).2
  change _ = orderedAbsoluteIntegral tree d Q at equality
  rw [← equality]
  exact nativeL1.hasFiniteIntegral

end

end Boltzmann.Molecule.ActualTerminalOrderedJointPairing

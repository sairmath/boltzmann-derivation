module

public import Boltzmann.Estimates.ActualOverlapVelocityImage
public import Boltzmann.Molecule.Definition73RegularPresentationInvariance
public import Boltzmann.Molecule.Definition73ScheduledJointSupport
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Actual all-selected-O source support in the P9.9 velocity image

The original scheduled joint source itself supplies all O copies. Actual
terminal contact, transported to the SAME P9.9 presentation, supplies the
selected equations without restricting to a fixed-normal contact event.
The selected pieces are explicitly all O; their equations do not depend on
the auxiliary unit normals used to choose Y. Thus ONE such Y supports every
cutoff-weighted original source before any angular disintegration.

Every original fixed phase, signed clock, bad component and empty component
is retained. The observable is on the original all-edge/time carrier. The
actual selected F tuple is a measurable literal original-coordinate reading,
proved equal to the existing terminal reader. No source, alignment, regular
support, selected equation, finite mass or Y-support premise is supplied.
This is the all-O support/indicator application, not mixed-C (9.74), the
angular volume estimate, independent terminal composition or full P9.9.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOverlapVelocitySupport

open Classical MeasureTheory Set
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalStarOrigin
open ActualCutTreeRegularContact ActualTerminalAllEdgeOrigin
open ActualTerminalLocalLaws
open scoped ENNReal BigOperators

noncomputable section

private theorem restored_allEdgePhase
    {M : RawIncidence} {d : ℕ}
    (source : Definition73AllEdgeRealAssociatedVariables d M) :
    definition73GlueFixedPhase d M (definition73RestrictFixedPhase d M source.1)
      (definition73RestrictStarPhase d M source.1) = source.1 := by
  exact congrArg Subtype.val
    ((definition73StarPhaseFixedFiberMeasurableEquiv d M
      (definition73RestrictFixedPhase d M source.1)).apply_symm_apply
        ⟨source.1, fun _ => rfl⟩)

/-- Literal selected F velocities, retaining the original all-edge labels. -/
def selectedFVelocity
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (selected : Finset (TerminalComponent tree)) (d : ℕ)
    (F : (t : ↥selected) → Definition73StarEdge (terminalData tree t.val).incidence)
    (source : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    EuclideanSpace ℝ (Fin (d * selected.card)) :=
  let outputName : Fin d × ↥selected ≃ Fin (d * selected.card) :=
    (Fintype.equivFin (Fin d × ↥selected)).trans
      (finCongr (by simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]))
  WithLp.toLp 2 (fun i =>
    (source.1 (terminalOriginalEdge tree (outputName.symm i).2.val
      (F (outputName.symm i).2).val)).2 (outputName.symm i).1)

/-- No contact or measure premise is needed for the actual F readback. -/
theorem selectedFVelocity_eq_terminal
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (selected : Finset (TerminalComponent tree)) (d : ℕ)
    (F : (t : ↥selected) → Definition73StarEdge (terminalData tree t.val).incidence)
    (source : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    let outputName : Fin d × ↥selected ≃ Fin (d * selected.card) :=
      (Fintype.equivFin (Fin d × ↥selected)).trans
        (finCongr (by simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]))
    selectedFVelocity tree selected d F source = WithLp.toLp 2 (fun i =>
      ((terminalState tree d (definition73RestrictFixedPhase d data.incidence source.1)
        (definition73RestrictStarPhase d data.incidence source.1, source.2)
        (outputName.symm i).2.val).1 (F (outputName.symm i).2).val).2
          (outputName.symm i).1) := by
  intro outputName
  apply congrArg (WithLp.toLp 2)
  funext i
  have read := terminalState_phase_eq_original tree (outputName.symm i).2.val
    (F (outputName.symm i).2).val d
    (definition73RestrictFixedPhase d data.incidence source.1)
    (definition73RestrictStarPhase d data.incidence source.1, source.2)
  rw [restored_allEdgePhase source] at read
  exact (congrArg (fun phase : PhasePoint d => phase.2 (outputName.symm i).1) read).symm

/-- The retained original-coordinate F tuple is genuinely measurable. -/
theorem measurable_selectedFVelocity
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (selected : Finset (TerminalComponent tree)) (d : ℕ)
    (F : (t : ↥selected) → Definition73StarEdge (terminalData tree t.val).incidence) :
    Measurable (selectedFVelocity tree selected d F) := by
  unfold selectedFVelocity
  apply (WithLp.measurable_toLp 2 _).comp
  apply measurable_pi_lambda
  intro i
  exact (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) _).measurable.comp
    (measurable_snd.comp ((measurable_pi_apply _).comp measurable_fst))

/-- Actual all-selected-O source support, with no supplied contact/copy/Y
premise. The geometric choices precede every analytic input. Q's only
support conditions are the original end and bad-component velocity cutoffs.
The resulting measurable indicator equality uses the SAME scheduled source,
not restriction to a potentially null fixed-omega contact event. -/
theorem exists_scheduledSource_velocity_image
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (selected : Finset (TerminalComponent tree))
    (three : ∀ terminal ∈ selected,
      (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (allO : ∀ t : ↥selected, ∀ a : (terminalData tree t.val).incidence.Atom,
      (terminalData tree t.val).incidence.atomKind a = .O) :
    ∃ (atom : (t : ↥selected) → (terminalData tree t.val).incidence.Atom)
      (p : (t : ↥selected) →
        (terminalData tree t.val).incidence.Definition73AtomBranchPresentation (atom t))
      (side : ↥selected → Side)
      (H : (t : ↥selected) → Definition73FixedEdge (terminalData tree t.val).incidence)
      (F : (t : ↥selected) → Definition73StarEdge (terminalData tree t.val).incidence),
      (∀ t : ↥selected, (terminalData tree t.val).incidence.atomCount = 1) ∧
      (∀ (t : ↥selected) (edge : (terminalData tree t.val).incidence.Edge),
        edge ∈ (terminalData tree t.val).incidence.fixedEndEdges ↔ edge = (H t).val) ∧
      (∀ t : ↥selected,
        (H t).val = (if side t = .bottom then (p t).bottomEdgeAtSlot 0
          else (p t).topEdgeAtSlot 0) ∧
        (F t).val = (if side t = .bottom then (p t).bottomEdgeAtSlot 1
          else (p t).topEdgeAtSlot 1)) ∧
      (∀ t : ↥selected,
        (terminalData tree t.val).incidence.edgeForm (F t).val = .nonemptyEnd .free) ∧
      Function.Injective (fun t : ↥selected => terminalStarSigmaEquiv tree ⟨t.val, F t⟩) ∧
      ∀ (d : ℕ) (omega : ↥selected → Velocity d), (∀ t, ‖omega t‖ = 1) →
        ∀ (Cv L : ℝ), 3 ≤ L → (6 * Real.exp (2 * Real.pi)) ^ (9 * d) ≤ L →
          (∀ terminal : TerminalComponent tree, terminal ∉ selected →
            (terminalData tree terminal).incidence.PieceIsElementary Finset.univ Finset.univ ∨
              (terminalData tree terminal).incidence.atomCount = 0) →
          ∀ (X : ↥data.incidence.endEdges → ℝ), (∀ e, 1 ≤ X e) →
            ∃ Y : Set (EuclideanSpace ℝ (Fin (d * selected.card))), MeasurableSet Y ∧
              volume Y ≤ ENNReal.ofReal
                (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^ data.incidence.atomCount *
                  L ^ ((1 + 8 * (d : ℝ) * max 0 Cv) * ((Finset.univ \ selected).card : ℝ)) *
                  ∏ e : ↥data.incidence.endEdges, X e ^ d) ∧
              ∀ (schedule : data.incidence.Definition73AtomLinearization)
                (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
                (epsilon : ℝ)
                (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞),
                Measurable Q →
                (∀ source, Q source ≠ 0 →
                  (∀ e : ↥data.incidence.endEdges, ‖(source.1 e.val).2‖ ≤ X e) ∧
                  (∀ terminal : TerminalComponent tree, terminal ∉ selected →
                    ∀ edge : (terminalData tree terminal).incidence.Edge,
                      ‖((terminalState tree d
                        (definition73RestrictFixedPhase d data.incidence source.1)
                        (definition73RestrictStarPhase d data.incidence source.1, source.2)
                        terminal).1 edge).2‖ ≤ L ^ Cv)) →
                (∀ᵐ source ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon,
                  Q source ≠ 0 → selectedFVelocity tree selected d F source ∈ Y) ∧
                Measurable ({source | selectedFVelocity tree selected d F source ∈ Y}.indicator Q) ∧
                (∫⁻ source, Q source
                  ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
                  ∫⁻ source, {source | selectedFVelocity tree selected d F source ∈ Y}.indicator Q source
                    ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
  obtain ⟨atom, p, side, H, F, _R, one, fixed, slots, free, injectF, _injectR,
    _disjoint, images⟩ :=
    ActualOverlapVelocityImage.exists_overlap_selected_velocity_image tree selected three
  refine ⟨atom, p, side, H, F, one, fixed,
    fun t => ⟨(slots t).1, (slots t).2.1⟩, fun t => (free t).1, injectF, ?_⟩
  intro d omega unit Cv L large threshold shapes X radiusOne
  obtain ⟨Y, measurableY, volumeY, includes⟩ :=
    images d omega unit Cv L large threshold shapes X radiusOne
  refine ⟨Y, measurableY, volumeY, ?_⟩
  intro schedule presentations epsilon Q hQ cutoff
  have supported : ∀ᵐ source
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon,
      Q source ≠ 0 → selectedFVelocity tree selected d F source ∈ Y := by
    filter_upwards [schedule.ae_definition73ScheduledRegularJointMeasure_contact
      (d := d) wf.linePathWellFormed presentations epsilon,
      ae_scheduledRegularJointMeasure_terminal_regularContact tree d schedule presentations epsilon]
      with source original terminalContact
    intro nonzero
    let originalFixed := definition73RestrictFixedPhase d data.incidence source.1
    let input : Definition73RealAssociatedVariables d data.incidence :=
      (definition73RestrictStarPhase d data.incidence source.1, source.2)
    have restored : definition73GlueFixedPhase d data.incidence originalFixed input.1 = source.1 :=
      restored_allEdgePhase source
    have overlap : ∀ a : data.incidence.Atom, data.incidence.atomKind a = .O →
        (presentations a).outgoingPhasePair
          (definition73GlueFixedPhase d data.incidence originalFixed input.1) =
        (presentations a).incomingPhasePair
          (definition73GlueFixedPhase d data.incidence originalFixed input.1) := by
      intro a isO
      rw [restored]
      simpa only [isO, definition73SerialOutput] using (original a).2.2
    have copies (t : ↥selected) :
        (p t).outgoingPhasePair (terminalState tree d originalFixed input t.val).1 =
          (p t).incomingPhasePair (terminalState tree d originalFixed input t.val).1 := by
      have contact := terminalContact t.val (atom t)
      rw [RawIncidence.Definition73AtomBranchPresentation.definition73RegularContactStateSet_eq_of_presentation
        (terminalWellFormed tree t.val).linePathWellFormed
        (terminalPresentations tree presentations t.val (atom t)) (p t) epsilon] at contact
      simpa only [allO t (atom t), definition73SerialOutput] using contact.2.2
    rw [selectedFVelocity_eq_terminal tree selected d F source]
    apply includes presentations originalFixed input overlap
    · intro t isC
      have impossible : AtomKind.O = .C := (allO t (atom t)).symm.trans isC
      cases impossible
    · intro t _isO
      exact ⟨congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1.2) (copies t),
        congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2) (copies t)⟩
    · intro e
      simpa only [restored] using (cutoff source nonzero).1 e
    · exact (cutoff source nonzero).2
  refine ⟨supported,
    hQ.indicator (measurableY.preimage (measurable_selectedFVelocity tree selected d F)), ?_⟩
  apply lintegral_congr_ae
  filter_upwards [supported] with source support
  by_cases member : source ∈ {source | selectedFVelocity tree selected d F source ∈ Y}
  · exact (Set.indicator_of_mem member Q).symm
  · have zero : Q source = 0 := by
      by_contra nonzero
      exact member (support nonzero)
    rw [Set.indicator_of_notMem member Q, zero]

end

end Boltzmann.Molecule.ActualOverlapVelocitySupport

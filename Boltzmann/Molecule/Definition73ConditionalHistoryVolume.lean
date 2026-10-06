module

public import Boltzmann.Molecule.Definition73ConditionalHistoryCoordinates
public import Boltzmann.Molecule.Definition73AtomOutputHistoryVolume

/-!
# Direct volume preservation in conditional history coordinates

Locked source: arXiv:2408.07818v3, Definition 7.3 and Proposition 7.5,
printed pages 64--67, especially the fixed-bottom integral in (7.13).
The source measure here is the existing product of literal nonbottom-edge
phase volume and the full real atom-time volume. The target is explicitly
the finite product of the original phase-pair/real-time local output volumes.

The proof directly reindexes nonbottom edges into their actual top slots,
packs the ordered phases, and interleaves the time at the same actual atom.
Each operation preserves its specified ordinary volume with scalar one.
In particular, no fixed-bottom identity is extracted from an ambient
bottom-times-history measure identity, and no Fubini exceptional parameter
set is used. The conclusion therefore applies at every supplied bottom
tuple, including all empty ends and the empty atom carrier.

No equality with a singular measure, residual-Dirac pullback, chronological
or physical indicator, global Delta product, or arbitrary fixed-end integral
is claimed. No schedule, contact, diameter or dimension premise is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory
open scoped ENNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The actual conditional history chart preserves the existing nonbottom
phase-times-all-atom-times integration volume, directly and with scalar one.
The target is the explicit product of actual local output volumes. -/
theorem measurePreserving_definition73ConditionalHistoryMeasurableEquiv
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) :
    MeasurePreserving
      (definition73ConditionalHistoryMeasurableEquiv (d := d) hpath presentations)
      (definition75IntegrationPhaseTimeVolume d M)
      (Measure.pi fun _ : M.Atom ↦
        (volume : Measure (Definition73LocalPhaseTimeOutput d))) := by
  change MeasurePreserving
    (definition73ConditionalHistoryMeasurableEquiv (d := d) hpath presentations)
    ((volume : Measure (Definition75IntegrationPhaseConfiguration d M)).prod
      (volume : Measure (Definition73RealAtomTimes M)))
    (Measure.pi fun _ : M.Atom ↦
      (volume : Measure (Definition73LocalPhaseTimeOutput d)))
  letI : SigmaFinite (volume : Measure (Definition75IntegrationPhaseConfiguration d M)) := by
    change SigmaFinite (Measure.pi fun _ : Definition75IntegrationEdge M ↦
      (volume : Measure (PhasePoint d)))
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure (Definition73RealAtomTimes M)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure (PhasePoint d × PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (PhasePoint d)).prod
      (volume : Measure (PhasePoint d)))
    infer_instance
  have hindex := MeasurePreserving.symm _
    (volume_measurePreserving_piCongrLeft
      (fun _ : Definition75IntegrationEdge M ↦ PhasePoint d)
      (definition73TopSlotsEquivIntegrationEdge hpath presentations))
  have hpair := measurePreserving_definition73AtomSlotPhasePairs M d
  have hphase : MeasurePreserving
      (fun phases : Definition75IntegrationPhaseConfiguration d M ↦
        fun atom ↦
          (phases (definition73TopSlotsEquivIntegrationEdge hpath presentations (atom, 0)),
            phases (definition73TopSlotsEquivIntegrationEdge hpath presentations (atom, 1))))
      (volume : Measure (Definition75IntegrationPhaseConfiguration d M))
      (Measure.pi fun _ : M.Atom ↦
        (volume : Measure (PhasePoint d × PhasePoint d))) := by
    have hmeasurable : Measurable
        (fun phases : Definition75IntegrationPhaseConfiguration d M ↦
          fun atom ↦
            (phases (definition73TopSlotsEquivIntegrationEdge
                hpath presentations (atom, 0)),
              phases (definition73TopSlotsEquivIntegrationEdge
                hpath presentations (atom, 1)))) := by
      apply measurable_pi_lambda
      intro atom
      exact (measurable_pi_apply (definition73TopSlotsEquivIntegrationEdge
          hpath presentations (atom, 0))).prodMk
        (measurable_pi_apply (definition73TopSlotsEquivIntegrationEdge
          hpath presentations (atom, 1)))
    refine (hpair.comp hindex).congr hmeasurable ?_
    exact Filter.Eventually.of_forall (fun _ ↦ rfl)
  have hwithTime := hphase.prod
    (MeasurePreserving.id (volume : Measure (Definition73RealAtomTimes M)))
  have htimePairs := MeasurePreserving.symm _
    (measurePreserving_arrowProdEquivProdArrow
      (PhasePoint d × PhasePoint d) ℝ M.Atom
      (fun _ : M.Atom ↦ (volume : Measure (PhasePoint d × PhasePoint d)))
      (fun _ : M.Atom ↦ (volume : Measure ℝ)))
  refine (htimePairs.comp hwithTime).congr
    (definition73ConditionalHistoryMeasurableEquiv hpath presentations).measurable ?_
  exact Filter.Eventually.of_forall (fun _ ↦ rfl)

/-- For every fixed bottom tuple, a nonnegative test of the original glued
state's exact output history has its ordinary history-volume integral.
Infinite and nonmeasurable tests are retained by the measurable equivalence. -/
theorem lintegral_definition73ConditionalHistory_glue
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (test : (M.Atom → Definition73LocalPhaseTimeOutput d) → ℝ≥0∞) :
    (∫⁻ phaseTimes, test
      ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations
        (definition75GlueBottomIntegration bottom phaseTimes)).2)
      ∂(definition75IntegrationPhaseTimeVolume d M)) =
      ∫⁻ outputs, test outputs ∂(Measure.pi fun _ : M.Atom ↦
        (volume : Measure (Definition73LocalPhaseTimeOutput d))) := by
  have h := (measurePreserving_definition73ConditionalHistoryMeasurableEquiv
    (d := d) hpath presentations).lintegral_comp_emb
      (definition73ConditionalHistoryMeasurableEquiv hpath presentations).measurableEmbedding
      test
  simpa only [definition73ConditionalHistoryMeasurableEquiv_eq_history_glue
    hpath presentations bottom] using h

end

end Boltzmann.Molecule

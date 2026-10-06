module

public import Boltzmann.Molecule.ActualOperationStaged
public import Boltzmann.Molecule.ActualSingletonClockReadback

/-!
# reading a later-stage splitting back through the deletions

A splitting performed after the deletions `p` (Definition 8.9 at that stage)
restricts the CURRENT observable by `1_P` with `P` a set of the current
variables.  In `Staged` that restriction is kept inside the original
observable as `1_{stateTransport p ⁻¹' P}` (the pullback through the actual
reader of `p`) and the deleted clocks are restored by `restoredObservable`.

`restoredObservable_indicator_stateTransport` proves that the two readings
agree: restoring the pulled-back restriction through `p` is the restriction
`1_P` of the restored observable.  Hence the normal form of `Staged` is not
merely a re-encoding: after the deletions before a splitting, its restored
integrand IS the paper's `Q' 1_P` at that stage
(`restoredObservable_append_indicator`), and for a splitting at the last
deletion stage the target integrand in (8.9) is literally
`1_{P} · (restored Q)` (`restoredObservable_indicator_pullbackCell`).

The one-step identity uses the existing singleton clock readback: inside the
restored clock block only the deleted atom's signed clock varies, the actual
transport does not read it (`stateTransport_update_site`), and the transport
of the zero expansion is the identity (`stateTransport_zeroExpansion`).
No event descent is assumed; the indicator is carried through the block
integral as a constant factor.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualProfileCutTree.P818

open Classical MeasureTheory Set
open ActualODeletionPrefixClockBlock ActualODeletionZeroExpansion
open ActualSingletonClockReadback HistoricalClockProduct
open ODeletionPrefixAppend
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## 1. The one-step transport does not read the deleted clock -/

theorem stateTransport_update_site {source target : MoleculeData}
    (deletion : ODeletion source target)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) (time : ℝ) :
    deletion.definition73RealAssociatedStateTransport
        (state.1, Function.update state.2 deletion.site.atom time) =
      deletion.definition73RealAssociatedStateTransport state := by
  unfold ODeletion.definition73RealAssociatedStateTransport
  refine Prod.ext rfl ?_
  funext atom
  show Function.update state.2 deletion.site.atom time (deletion.atomEquiv.symm atom).1 =
    state.2 (deletion.atomEquiv.symm atom).1
  exact Function.update_of_ne (deletion.atomEquiv.symm atom).2 _ _

/-! ## 2. One deletion: the pulled-back indicator is a constant on the clock block -/

/-- **Delete → split, one step.**  Restoring the pullback of `1_P` through
one actual deletion is `1_P` times the restored observable. -/
theorem restoredObservable_step_done_indicator {source target : MoleculeData}
    (deletion : ODeletion source target)
    (schedule : source.incidence.Definition73AtomLinearization)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (P : Set (Definition73AllEdgeRealAssociatedVariables d target.incidence))
    (hP : MeasurableSet P)
    (Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞)
    (hQ : Measurable Q) :
    restoredObservable (.step deletion (.done target deletion.targetWellFormed))
        schedule presentations epsilon
        ((deletion.definition73RealAssociatedStateTransport ⁻¹' P).indicator Q) =
      P.indicator (restoredObservable (.step deletion (.done target deletion.targetWellFormed))
        schedule presentations epsilon Q) := by
  have hQ' : Measurable ((deletion.definition73RealAssociatedStateTransport ⁻¹' P).indicator Q) :=
    hQ.indicator (hP.preimage (deletion.measurable_definition73RealAssociatedStateTransport d))
  funext state
  let chart : Definition73AllEdgeRealAssociatedVariables d source.incidence ≃ᵐ
      Definition73GrowingHistoryPrefix d source.incidence source.incidence.atomCount :=
    (definition73AtomOutputHistoryMeasurableEquiv
      deletion.sourceWellFormed.linePathWellFormed presentations).trans
      schedule.definition73GrowingHistoryTerminalMeasurableEquiv
  show clockBlockObservable schedule deletion.sourceWellFormed.linePathWellFormed presentations
      {schedule.indexOf deletion.site.atom} epsilon source.incidence.atomCount le_rfl
      (fun history =>
        ((deletion.definition73RealAssociatedStateTransport ⁻¹' P).indicator Q)
          (chart.symm history))
      (chart (zeroExpansion deletion state)) =
    P.indicator (fun state =>
      clockBlockObservable schedule deletion.sourceWellFormed.linePathWellFormed presentations
        {schedule.indexOf deletion.site.atom} epsilon source.incidence.atomCount le_rfl
        (fun history => Q (chart.symm history)) (chart (zeroExpansion deletion state))) state
  rw [clockBlockObservable_singleton_state schedule deletion.sourceWellFormed.linePathWellFormed
    presentations deletion.site.atom epsilon (zeroExpansion deletion state) _ hQ',
    Set.indicator_apply]
  simp only [Set.indicator_apply, Set.mem_preimage, stateTransport_update_site,
    stateTransport_zeroExpansion]
  by_cases hs : state ∈ P
  · simp only [hs, ite_true]
    rw [clockBlockObservable_singleton_state schedule deletion.sourceWellFormed.linePathWellFormed
      presentations deletion.site.atom epsilon (zeroExpansion deletion state) Q hQ]
  · simp only [hs, ite_false, lintegral_zero]

/-! ## 3. Along a whole deletion prefix -/

/-- **Delete → split, any prefix.**  Restoring the pullback of `1_P` through
the actual deletions `trace` is `1_P` times the restored observable. -/
theorem restoredObservable_indicator_stateTransport :
    ∀ {source target : MoleculeData} (trace : ODeletionPrefix source target)
      (schedule : source.incidence.Definition73AtomLinearization)
      (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
      (epsilon : ℝ)
      (P : Set (Definition73AllEdgeRealAssociatedVariables d target.incidence))
      (_ : MeasurableSet P)
      (Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞)
      (_ : Measurable Q),
      restoredObservable trace schedule presentations epsilon
          ((trace.stateTransport ⁻¹' P).indicator Q) =
        P.indicator (restoredObservable trace schedule presentations epsilon Q)
  | _, _, .done _ _, _, _, _, _, _, _, _ => rfl
  | _, _, .step first rest, schedule, presentations, epsilon, P, hP, Q, hQ => by
      have hPrest : MeasurableSet (rest.stateTransport (d := d) ⁻¹' P) :=
        hP.preimage rest.measurable_stateTransport
      show restoredObservable rest _ _ epsilon
          (restoredObservable (.step first (.done _ first.targetWellFormed)) schedule presentations
            epsilon
            ((first.definition73RealAssociatedStateTransport ⁻¹' (rest.stateTransport ⁻¹' P)).indicator
              Q)) = _
      rw [restoredObservable_step_done_indicator first schedule presentations epsilon _ hPrest Q hQ]
      exact restoredObservable_indicator_stateTransport rest _ _ epsilon P hP _
        (measurable_restoredObservable _ _ _ _ hQ)

/-- The schedule reached at the end of a prefix (the canonical one of every
intermediate molecule, as `restoredObservable` uses it). -/
def traceSchedule : {source target : MoleculeData} → ODeletionPrefix source target →
    source.incidence.Definition73AtomLinearization → target.incidence.Definition73AtomLinearization
  | _, _, .done _ _, schedule => schedule
  | _, _, .step first rest, _ =>
      traceSchedule rest first.targetWellFormed.parentAcyclic.definition73AtomLinearization

/-- The presentation family reached at the end of a prefix. -/
def tracePresentations : {source target : MoleculeData} → ODeletionPrefix source target →
    source.incidence.Definition73AtomBranchPresentationFamily →
      target.incidence.Definition73AtomBranchPresentationFamily
  | _, _, .done _ _, presentations => presentations
  | _, _, .step first rest, _ =>
      tracePresentations rest first.targetWellFormed.definition73AtomBranchPresentationFamily

/-- Restoration along a concatenation is the iterated restoration. -/
theorem restoredObservable_append :
    ∀ {a b c : MoleculeData} (p : ODeletionPrefix a b) (q : ODeletionPrefix b c)
      (schedule : a.incidence.Definition73AtomLinearization)
      (presentations : a.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
      (Q : Definition73AllEdgeRealAssociatedVariables d a.incidence → ℝ≥0∞),
      restoredObservable (append p q) schedule presentations epsilon Q =
        restoredObservable q (traceSchedule p schedule) (tracePresentations p presentations) epsilon
          (restoredObservable p schedule presentations epsilon Q)
  | _, _, _, .done _ _, _, _, _, _, _ => rfl
  | _, _, _, .step _ rest, q, _, _, epsilon, _ =>
      restoredObservable_append rest q _ _ epsilon _

/-- **Delete → split → delete, read back.**  A splitting performed after the
deletions `p` and before the deletions `q`, kept in the original observable
as the pullback through `p`, is restored to `1_P` times the observable
restored through `p`, which the deletions `q` then restore further: exactly
the paper's `Q' 1_P` at that stage. -/
theorem restoredObservable_append_indicator {a b c : MoleculeData}
    (p : ODeletionPrefix a b) (q : ODeletionPrefix b c)
    (schedule : a.incidence.Definition73AtomLinearization)
    (presentations : a.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (P : Set (Definition73AllEdgeRealAssociatedVariables d b.incidence)) (hP : MeasurableSet P)
    (Q : Definition73AllEdgeRealAssociatedVariables d a.incidence → ℝ≥0∞) (hQ : Measurable Q) :
    restoredObservable (append p q) schedule presentations epsilon
        ((p.stateTransport ⁻¹' P).indicator Q) =
      restoredObservable q (traceSchedule p schedule) (tracePresentations p presentations) epsilon
        (P.indicator (restoredObservable p schedule presentations epsilon Q)) := by
  rw [restoredObservable_append, restoredObservable_indicator_stateTransport p schedule
    presentations epsilon P hP Q hQ]

/-! ## 4. The real-variable form used by the staged identity -/

section Real

variable {source target : MoleculeData}

/-- The pulled-back cell, read on the all-edge source variables, is the
transport preimage of the cell read on the all-edge target variables. -/
theorem preimage_pullbackCell (trace : ODeletionPrefix source target) (hfull : source.IsFull)
    (cell : Set (Definition73RealAssociatedVariables d target.incidence)) :
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) hfull).symm ⁻¹'
        pullbackCell trace hfull cell =
      trace.stateTransport ⁻¹'
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
          (trace.target_isFull hfull)).symm ⁻¹' cell) := by
  ext state
  simp only [pullbackCell, stageMap, Set.mem_preimage, MeasurableEquiv.apply_symm_apply]

/-- **A splitting at the last deletion stage is a restriction of the target
integrand.**  The staged summand with the pulled-back cell equals the summand
of the restored observable multiplied by `1_cell` read on the target. -/
theorem restoredObservable_indicator_pullbackCell (trace : ODeletionPrefix source target)
    (hfull : source.IsFull)
    (schedule : source.incidence.Definition73AtomLinearization)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (cell : Set (Definition73RealAssociatedVariables d target.incidence))
    (hcell : MeasurableSet cell)
    (event : Set (Definition73RealAssociatedVariables d source.incidence))
    (hevent : MeasurableSet event)
    (f : Definition73RealAssociatedVariables d source.incidence → ℝ≥0∞) (hf : Measurable f) :
    restoredObservable trace schedule presentations epsilon
        (fun state => (pullbackCell trace hfull cell ∩ event).indicator f
          ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm state)) =
      ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
          (trace.target_isFull hfull)).symm ⁻¹' cell).indicator
        (restoredObservable trace schedule presentations epsilon
          (fun state => event.indicator f
            ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm state))) := by
  have hrewrite : (fun state => (pullbackCell trace hfull cell ∩ event).indicator f
      ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm state)) =
      (trace.stateTransport ⁻¹'
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
          (trace.target_isFull hfull)).symm ⁻¹' cell)).indicator
        (fun state => event.indicator f
          ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm state)) := by
    funext state
    rw [← preimage_pullbackCell trace hfull cell, ← Set.indicator_indicator]
    exact (Set.indicator_comp_right
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm
      (s := pullbackCell trace hfull cell) (g := event.indicator f) (x := state)).symm
  rw [hrewrite]
  exact restoredObservable_indicator_stateTransport trace schedule presentations epsilon _
    (hcell.preimage (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      (trace.target_isFull hfull)).symm.measurable) _
    ((hf.indicator hevent).comp
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm.measurable)

end Real

end

end Boltzmann.Molecule.ActualProfileCutTree.P818

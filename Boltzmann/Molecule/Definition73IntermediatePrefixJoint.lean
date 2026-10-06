module

public import Boltzmann.Molecule.Definition73BackwardPrefixFutureJoint
public import Boltzmann.Molecule.Definition73GrowingHistorySuffixRetention

/-!
# Actual intermediate live configuration paired with the complete later history

The genuine suffix retains the literal whole earlier prefix in every fiber.
Thus the already proved joint old/future law can be expressed using the
literal truncation of the later history. Its second marginal is the actual
later forward source, whereas the first marginal remains weighted by genuine
future mass. No future weight is removed.

The result retains the actual live state at ANY bounded intermediate count
jointly with every original bottom phase and every later ordered output/time.
This is an equality of the existing source with a constructed backward/future
kernel, not an assumed alignment or a conditional marginal package.
Positive radius and dimension enter only the established contact reversal.
The exact terminal raw-source and cut-anchor consumers are subsequent steps.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.IntermediatePrefixJoint

open Classical MeasureTheory ProbabilityTheory
open GrowingPrefixForwardJoint GrowingHistorySuffixFactorization
open BackwardPrefixFutureJoint GrowingHistorySuffixRetention
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The whole earlier prefix is recovered from the actual later history
almost everywhere in the true old/future joint measure, with no normalization. -/
theorem actualPrefixFutureJoint_ae_truncate
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (start remaining : ℕ) (hbound : start + remaining ≤ M.atomCount) :
    ∀ᵐ pair ∂actualPrefixFutureJoint (d := d)
      schedule hpath presentations epsilon start remaining hbound,
      definition73GrowingHistoryTruncation (Nat.le_add_right start remaining) pair.2 =
        pair.1 := by
  letI : StandardBorelSpace (PhasePoint d) := inferInstance
  letI : StandardBorelSpace (Definition73LocalPhaseTimeOutput d) :=
    StandardBorelSpace.prod
  letI : StandardBorelSpace (Definition73BottomEndPhaseConfiguration d M) :=
    StandardBorelSpace.pi_countable
  letI : StandardBorelSpace (Fin start → Definition73LocalPhaseTimeOutput d) :=
    StandardBorelSpace.pi_countable
  letI := sFinite_actualPrefixMeasure (d := d)
    schedule hpath presentations epsilon start (by omega)
  letI := isSFiniteKernel_growingHistorySuffixKernel (d := d)
    schedule hpath presentations epsilon start remaining hbound
  unfold actualPrefixFutureJoint
  apply Measure.ae_compProd_of_ae_ae
    (measurableSet_eq_fun
      ((measurable_definition73GrowingHistoryTruncation _).comp measurable_snd)
      measurable_fst)
  exact Filter.Eventually.of_forall (fun earlier =>
    ae_growingHistorySuffixKernel_truncate
      schedule hpath presentations epsilon start remaining hbound earlier)

/-- The existing later forward law paired with its actual intermediate
live configuration. All later output pairs, all real event times and all
original bottom labels are retained in the SAME joint equality. -/
theorem actualPrefixMeasure_truncatedLive_joint
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (start remaining : ℕ) (hbound : start + remaining ≤ M.atomCount) :
    (actualPrefixMeasure schedule hpath presentations epsilon (start + remaining) hbound).map
      (fun later : Definition73GrowingHistoryPrefix d M (start + remaining) =>
        (schedule.definition73GrowingLivePhaseReader hpath presentations start (by omega)
          (definition73GrowingHistoryTruncation (Nat.le_add_right start remaining) later),
          later)) =
      (volume : Measure (Definition73LinePhaseConfiguration d M)) ⊗ₘ
        ((backwardPrefixFutureKernel
          schedule hpath presentations epsilon start remaining hbound).map Prod.snd) := by
  let joint := actualPrefixFutureJoint (d := d)
    schedule hpath presentations epsilon start remaining hbound
  let live := schedule.definition73GrowingLivePhaseReader (d := d)
    hpath presentations start (show start ≤ M.atomCount by omega)
  let truncate := definition73GrowingHistoryTruncation (d := d) (M := M)
    (Nat.le_add_right start remaining)
  have hlive : Measurable live :=
    schedule.measurable_definition73GrowingLivePhaseReader hpath presentations start (by omega)
  have htruncate : Measurable truncate := measurable_definition73GrowingHistoryTruncation _
  let graph := fun later : Definition73GrowingHistoryPrefix d M (start + remaining) =>
    (live (truncate later), later)
  have hgraph : Measurable graph := (hlive.comp htruncate).prodMk measurable_id
  let reader := fun pair : Definition73GrowingHistoryPrefix d M start ×
      Definition73GrowingHistoryPrefix d M (start + remaining) =>
    (live pair.1, pair.2)
  have hreader : Measurable reader := (hlive.comp measurable_fst).prodMk measurable_snd
  let fullReader := fun pair : Definition73GrowingHistoryPrefix d M start ×
      Definition73GrowingHistoryPrefix d M (start + remaining) =>
    (live pair.1, pair)
  have hfull : Measurable fullReader := (hlive.comp measurable_fst).prodMk measurable_id
  let forgetEarlier := Prod.map (id : Definition73LinePhaseConfiguration d M →
    Definition73LinePhaseConfiguration d M)
    (Prod.snd : Definition73GrowingHistoryPrefix d M start ×
      Definition73GrowingHistoryPrefix d M (start + remaining) →
        Definition73GrowingHistoryPrefix d M (start + remaining))
  have hforget : Measurable forgetEarlier := measurable_id.prodMap measurable_snd
  letI : SigmaFinite (volume : Measure (Definition73LinePhaseConfiguration d M)) := by
    change SigmaFinite (Measure.pi fun _ : M.Line => (volume : Measure (PhasePoint d)))
    exact Measure.pi.sigmaFinite _
  letI := isSFiniteKernel_backwardPrefixFutureKernel (d := d)
    schedule hpath presentations epsilon start remaining hbound
  calc
    _ = joint.snd.map graph := by
      rw [actualPrefixFutureJoint_snd]
    _ = joint.map (graph ∘ Prod.snd) := Measure.map_map hgraph measurable_snd
    _ = joint.map reader := by
      apply Measure.map_congr
      filter_upwards [actualPrefixFutureJoint_ae_truncate
        schedule hpath presentations epsilon start remaining hbound] with pair hp
      change (live (truncate pair.2), pair.2) = (live pair.1, pair.2)
      rw [show truncate pair.2 = pair.1 from hp]
    _ = (joint.map fullReader).map forgetEarlier := by
      rw [Measure.map_map hforget hfull]
      rfl
    _ = ((volume : Measure (Definition73LinePhaseConfiguration d M)) ⊗ₘ
        backwardPrefixFutureKernel schedule hpath presentations epsilon start remaining
          hbound).map forgetEarlier := by
      rw [actualPrefixFutureJoint_map_eq_backwardPrefixFutureKernel
        schedule hpath presentations hd he start remaining hbound]
    _ = _ := (Measure.compProd_map measurable_snd).symm

/-- SAME measurable test of actual intermediate phases and complete later
history, integrated against the genuine backward-prefix/future fiber. -/
theorem lintegral_actualPrefixMeasure_truncatedLive
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (start remaining : ℕ) (hbound : start + remaining ≤ M.atomCount)
    {Q : Definition73LinePhaseConfiguration d M ×
      Definition73GrowingHistoryPrefix d M (start + remaining) → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ later, Q
      (schedule.definition73GrowingLivePhaseReader hpath presentations start (by omega)
        (definition73GrowingHistoryTruncation (Nat.le_add_right start remaining) later), later)
      ∂actualPrefixMeasure schedule hpath presentations epsilon (start + remaining) hbound) =
      ∫⁻ live : Definition73LinePhaseConfiguration d M, ∫⁻ pair, Q (live, pair.2)
        ∂backwardPrefixFutureKernel
          schedule hpath presentations epsilon start remaining hbound live := by
  letI : SigmaFinite (volume : Measure (Definition73LinePhaseConfiguration d M)) := by
    change SigmaFinite (Measure.pi fun _ : M.Line => (volume : Measure (PhasePoint d)))
    exact Measure.pi.sigmaFinite _
  letI := isSFiniteKernel_backwardPrefixFutureKernel (d := d)
    schedule hpath presentations epsilon start remaining hbound
  have hgraph : Measurable (fun later : Definition73GrowingHistoryPrefix d M (start + remaining) =>
      (schedule.definition73GrowingLivePhaseReader hpath presentations start (by omega)
        (definition73GrowingHistoryTruncation (Nat.le_add_right start remaining) later), later)) :=
    ((schedule.measurable_definition73GrowingLivePhaseReader hpath presentations start (by omega)).comp
      (measurable_definition73GrowingHistoryTruncation _)).prodMk measurable_id
  rw [← lintegral_map hQ hgraph,
    actualPrefixMeasure_truncatedLive_joint schedule hpath presentations hd he
      start remaining hbound, Measure.lintegral_compProd hQ]
  apply lintegral_congr
  intro live
  rw [Kernel.map_apply _ measurable_snd]
  exact lintegral_map (hQ.comp measurable_prodMk_left) measurable_snd

end

end Boltzmann.Molecule.IntermediatePrefixJoint

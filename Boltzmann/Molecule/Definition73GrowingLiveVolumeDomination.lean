module

public import Boltzmann.Molecule.Definition73GrowingLiveKernelSquare
public import Boltzmann.Molecule.Definition73GrowingHistoryRecursion

/-!
# Ordinary-volume domination for every actual stopped live prefix

Locked source: arXiv:2408.07818v3, Definitions 3.1(2), 3.5 and
7.3, Remark 7.4(1) and the local calculation (7.15), printed pages
26--27 and 64--66. Start with ordinary phase volume on ALL original
bottom ends. Run the actual growing-history kernel only up to a bounded
count, retaining all original bottom phases and all visited output times.
Its separate live-phase marginal is dominated by ordinary phase volume
on ALL original particle lines, including empty lines.

The base case uses the genuine line-to-bottom measurable equivalence,
not a cardinality identification. The successor uses the proved actual
growing/live kernel square and the genuine C/O two-line volume bound.
Domination of the actual earlier live input is established by induction;
it is not supplied as a hypothesis, nor is that input assumed independent.
The map/comap measure identity below is valid for arbitrary measures.

This compares only the recursion stopped at this SAME count, not a
projection of a longer future composition. Zero local fibers retain
their actual mass. No fixed-bottom absolute continuity, ordinary-time
replacement, past-time absolute continuity, contact/time ordering,
event-time injectivity, first-tie nullity or physical indicator is claimed.
Positive dimension and radius are the actual local C volume hypotheses.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization

open Classical MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

noncomputable section

private theorem comap_bind_eq_bind_map
    {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (kernel : Kernel B C) (reader : A → B) (hreader : Measurable reader)
    (measure : Measure A) :
    kernel.comap reader hreader ∘ₘ measure = kernel ∘ₘ measure.map reader := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),
    Measure.bind_apply hs kernel.aemeasurable,
    lintegral_map (kernel.measurable_coe hs) hreader]
  simp only [Kernel.comap_apply]

variable {M : RawIncidence} {d : ℕ}

/-- For EVERY bounded stopping count, the actual prefix law integrated
against all original bottom phase volume has a live marginal below all
original line phase volume. No live-input domination is assumed. -/
theorem definition73GrowingHistoryPrefixKernel_live_le_volume
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (count : ℕ) (hcount : count ≤ M.atomCount) :
    ((schedule.definition73GrowingHistoryPrefixKernel hpath presentations epsilon count hcount) ∘ₘ
        (volume : Measure (Definition73BottomEndPhaseConfiguration d M))).map
      (schedule.definition73GrowingLivePhaseReader hpath presentations count hcount) ≤
        (volume : Measure (Definition73LinePhaseConfiguration d M)) := by
  revert hcount
  induction count with
  | zero =>
      intro hcount
      have liveMeasurable := schedule.measurable_definition73GrowingLivePhaseReader
        (d := d) hpath presentations 0 hcount
      have seedMeasurable : Measurable
          (fun bottom : Definition73BottomEndPhaseConfiguration d M ↦
            ((bottom, fun index : Fin 0 ↦ Fin.elim0 index) :
              Definition73GrowingHistoryPrefix d M 0)) :=
        measurable_id.prodMk measurable_const
      have bottomRead :
          schedule.definition73GrowingLivePhaseReader hpath presentations 0 hcount ∘
            (fun bottom : Definition73BottomEndPhaseConfiguration d M ↦
              (bottom, fun index : Fin 0 ↦ Fin.elim0 index)) =
            definition73BottomEndToLinePhaseMeasurableEquiv hpath.lineEnds d := by
        funext bottom line
        change bottom (hpath.lineEnds.bottomEndOf line) =
          (MeasurableEquiv.piCongrLeft (fun _ : M.Line ↦ PhasePoint d)
            hpath.lineEnds.lineEquivBottomEnd.symm) bottom line
        have read := MeasurableEquiv.piCongrLeft_apply_apply
          (β := fun _ : M.Line ↦ PhasePoint d)
          hpath.lineEnds.lineEquivBottomEnd.symm bottom
          (hpath.lineEnds.lineEquivBottomEnd line)
        rw [Equiv.symm_apply_apply] at read
        exact read.symm
      rw [definition73GrowingHistoryPrefixKernel_zero,
        Measure.deterministic_comp_eq_map, Measure.map_map liveMeasurable seedMeasurable,
        bottomRead]
      exact le_of_eq
        (measurePreserving_definition73BottomEndToLinePhaseMeasurableEquiv
          hpath.lineEnds d).map_eq
  | succ count ih =>
      intro hcount
      have hprevious : count ≤ M.atomCount := Nat.le_trans (Nat.le_succ count) hcount
      let index : Fin M.atomCount :=
        ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) hcount⟩
      let presentation := presentations (schedule.atomAt index)
      let pair : M.BottomPortPair (schedule.atomAt index) :=
        ⟨presentation.bottomFirst, presentation.bottomSecond,
          presentation.bottomFirst_ne_second, presentation.bottomPortsAt_eq_pair⟩
      have liveMeasurable := schedule.measurable_definition73GrowingLivePhaseReader
        (d := d) hpath presentations (index.val + 1) (Nat.succ_le_of_lt index.isLt)
      rw [definition73GrowingHistoryPrefixKernel_succ, ← Measure.comp_assoc,
        Measure.map_comp _ _ liveMeasurable,
        schedule.definition73GrowingHistoryStepKernel_map_live hpath presentations index epsilon,
        comap_bind_eq_bind_map]
      exact definition73TwoLineRegularUpdateKernel_comp_le_volume hd he
        (M.atomKind (schedule.atomAt index))
        (M.lineOfEdge (M.portEdge presentation.bottomFirst))
        (M.lineOfEdge (M.portEdge presentation.bottomSecond))
        (pair.lineOfPortEdge_ne hpath)
        (((schedule.definition73GrowingHistoryPrefixKernel
          hpath presentations epsilon count hprevious) ∘ₘ
            (volume : Measure (Definition73BottomEndPhaseConfiguration d M))).map
          (schedule.definition73GrowingLivePhaseReader hpath presentations count hprevious))
        (ih hprevious)

end

end Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization

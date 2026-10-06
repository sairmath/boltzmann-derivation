module

public import Boltzmann.Molecule.Definition73GrowingHistoryTruncation
public import Boltzmann.Molecule.Definition73GrowingHistoryRecursion
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Future growing histories lose, but cannot add, earlier-prefix mass

Locked source: arXiv:2408.07818v3, Definition 7.3 and the finite
construction in Proposition 7.5, printed pages 64--67. Every actual local
phase--time fiber is zero or the proved strict-contact Dirac measure.
Its mass is therefore at most one, for all dimensions and real diameters.
This is a FIBERWISE statement, not the stronger and generally false claim
that the entire kernel is either zero or Markov.

The genuine append formula and literal history truncation show that a
future step, viewed only through an earlier prefix, is its actual local
mass times the Dirac measure at that unchanged prefix. Induction on the
actual growing recursion therefore bounds every later count projected to
an earlier count by the SAME-count stopped kernel, pointwise for EVERY
original bottom configuration. No mass normalization is performed.

All original bottom ends and stored earlier times remain. No positive
dimension/radius, contact, chronological order, event-time injectivity,
input measure, input independence, fixed-bottom absolute continuity,
past-time absolute continuity, first-tie nullity or physical claim is
assumed. In particular the inequality is not replaced by equality when
future zero fibers remove mass.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- The existing actual local phase--time fiber has mass at most one.
The proof uses its exact zero/Dirac alternatives, not a normalization. -/
theorem definition73PhaseTimeRegularContactKernel_apply_univ_le_one
    {d : ℕ} (kind : AtomKind) (epsilon : ℝ) (incoming : PhasePoint d × PhasePoint d) :
    definition73PhaseTimeRegularContactKernel d kind (epsilon, incoming) Set.univ ≤ 1 := by
  by_cases contact : ∃ time ∈ definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2),
      ‖incoming.1.1 - incoming.2.1 + time • (incoming.1.2 - incoming.2.2)‖ = epsilon
  · obtain ⟨time, strict, radius⟩ := contact
    rw [definition73PhaseTimeRegularContactKernel_eq_dirac kind incoming strict radius]
    simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), le_refl]
  · rw [definition73PhaseTimeRegularContactKernel_eq_zero kind epsilon incoming contact]
    exact bot_le

namespace RawIncidence.Definition73AtomLinearization

variable {M : RawIncidence} {d : ℕ}

private theorem growingLocal_apply_univ_le_one
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount) (epsilon : ℝ)
    (history : Definition73GrowingHistoryPrefix d M index.val) :
    schedule.definition73GrowingHistoryLocalKernel hpath presentations index epsilon
      history Set.univ ≤ 1 := by
  simp only [definition73GrowingHistoryLocalKernel, definition73CausalHistoryPrefixKernel,
    Kernel.comap_apply]
  exact definition73PhaseTimeRegularContactKernel_apply_univ_le_one _ _ _

/-- An actual future step, truncated before its new output, is dominated
by the Dirac measure at that unchanged earlier full prefix. -/
theorem definition73GrowingHistoryStepKernel_map_truncation_le_dirac
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount) (epsilon : ℝ) {count : ℕ} (hle : count ≤ index.val)
    (history : Definition73GrowingHistoryPrefix d M index.val) :
    (schedule.definition73GrowingHistoryStepKernel hpath presentations index epsilon history).map
        (definition73GrowingHistoryTruncation (Nat.le_trans hle (Nat.le_succ index.val))) ≤
      Measure.dirac (definition73GrowingHistoryTruncation hle history) := by
  have truncateMeasurable := measurable_definition73GrowingHistoryTruncation
    (d := d) (M := M) (Nat.le_trans hle (Nat.le_succ index.val))
  have appendMeasurable : Measurable (fun output : Definition73LocalPhaseTimeOutput d ↦
      definition73GrowingHistoryAppend index.val (history, output)) :=
    (measurable_definition73GrowingHistoryAppend index.val).comp
      (measurable_const.prodMk measurable_id)
  rw [definition73GrowingHistoryStepKernel_apply,
    Measure.map_map truncateMeasurable appendMeasurable]
  have constant :
      definition73GrowingHistoryTruncation (Nat.le_trans hle (Nat.le_succ index.val)) ∘
          (fun output : Definition73LocalPhaseTimeOutput d ↦
            definition73GrowingHistoryAppend index.val (history, output)) =
        fun _ ↦ definition73GrowingHistoryTruncation hle history :=
    funext fun output ↦ definition73GrowingHistoryTruncation_append hle history output
  rw [constant, Measure.map_const]
  apply Measure.le_iff.mpr
  intro s hs
  simp only [Measure.smul_apply, smul_eq_mul]
  calc
    _ ≤ 1 * (Measure.dirac (definition73GrowingHistoryTruncation hle history)) s :=
      mul_le_mul_left
        (growingLocal_apply_univ_le_one schedule hpath presentations index epsilon history) _
    _ = _ := one_mul _

/-- Projecting any ACTUAL later growing law to an earlier prefix cannot
exceed the kernel stopped at that same earlier count. This is pointwise
for every bottom, retaining empty and terminal counts and actual zero fibers. -/
theorem definition73GrowingHistoryPrefixKernel_map_truncation_le
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    {count total : ℕ} (hle : count ≤ total) (htotal : total ≤ M.atomCount)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    (schedule.definition73GrowingHistoryPrefixKernel hpath presentations epsilon total htotal
        bottom).map (definition73GrowingHistoryTruncation hle) ≤
      schedule.definition73GrowingHistoryPrefixKernel hpath presentations epsilon count
        (Nat.le_trans hle htotal) bottom := by
  revert hle htotal
  induction total generalizing count with
  | zero =>
      intro hle htotal
      have same : count = 0 := Nat.eq_zero_of_le_zero hle
      subst count
      simp only [definition73GrowingHistoryTruncation_self, Measure.map_id, le_refl]
  | succ total ih =>
      intro hle htotal
      by_cases same : count = total + 1
      · subst count
        simp only [definition73GrowingHistoryTruncation_self, Measure.map_id, le_refl]
      · have before : count ≤ total := by omega
        have oldBound : total ≤ M.atomCount := Nat.le_trans (Nat.le_succ total) htotal
        let index : Fin M.atomCount :=
          ⟨total, Nat.lt_of_lt_of_le (Nat.lt_succ_self total) htotal⟩
        have afterMeasurable := measurable_definition73GrowingHistoryTruncation
          (d := d) (M := M) hle
        have beforeMeasurable := measurable_definition73GrowingHistoryTruncation
          (d := d) (M := M) before
        have removeLast :
            (schedule.definition73GrowingHistoryPrefixKernel hpath presentations epsilon
                (total + 1) htotal bottom).map (definition73GrowingHistoryTruncation hle) ≤
              (schedule.definition73GrowingHistoryPrefixKernel hpath presentations epsilon
                total oldBound bottom).map (definition73GrowingHistoryTruncation before) := by
          rw [definition73GrowingHistoryPrefixKernel_succ, Kernel.comp_apply,
            Measure.map_comp _ _ afterMeasurable]
          calc
            _ ≤ (Kernel.deterministic (definition73GrowingHistoryTruncation before)
                beforeMeasurable) ∘ₘ
                  (schedule.definition73GrowingHistoryPrefixKernel
                    hpath presentations epsilon total oldBound bottom) := by
              apply Measure.le_iff.mpr
              intro s hs
              rw [Measure.bind_apply hs (Kernel.aemeasurable _),
                Measure.bind_apply hs (Kernel.aemeasurable _)]
              apply lintegral_mono
              intro history
              dsimp only
              rw [Kernel.map_apply _ afterMeasurable, Kernel.deterministic_apply]
              exact (schedule.definition73GrowingHistoryStepKernel_map_truncation_le_dirac
                hpath presentations index epsilon before history) s
            _ = _ := Measure.deterministic_comp_eq_map beforeMeasurable
        exact removeLast.trans (ih before oldBound)

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule

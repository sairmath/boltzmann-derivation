module

public import Boltzmann.Molecule.Definition73GrowingHistoryStepKernel
public import Mathlib.Data.List.TakeDrop

/-!
# Independent finite recursion on growing output histories

Locked source: arXiv:2408.07818v3, Definition 7.3 and the finite local
construction in Proposition 7.5, printed pages 64--67. Starting with the
actual bottom boundary and an empty output history, iterate the genuine
changing-carrier growing steps up to a bounded atom count. This definition
does not use a projection of the whole-history construction.

The exact correspondence compares this independently defined recursion
with the actual whole-history fold stopped at the SAME prefix length.
The initial full history is arbitrary: its bottom block is the input to
the growing recursion, and no future seed is read by a visited local step.
At the terminal count, the inverse terminal equivalence reconstructs the
literal complete history boundary fold at the actual bottom seed.

All stored event times and bottom phases, including empty ends, are retained.
No completed-future marginal is asserted, and zero fibers are not normalized.
No Markov, chronology, physical realization, independent output product,
global Delta identification, or joint-measure assertion is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace RawIncidence.Definition73AtomLinearization

variable {M : RawIncidence} {d : ℕ}

/-- Independent bounded recursion: the empty history is deterministic, and
each successor composes the actual next changing-carrier history step. -/
def definition73GrowingHistoryPrefixKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    (count : ℕ) → count ≤ M.atomCount →
      Kernel (Definition73BottomEndPhaseConfiguration d M)
        (Definition73GrowingHistoryPrefix d M count)
  | 0, _ => Kernel.deterministic
      (fun bottom ↦ (bottom, fun index : Fin 0 ↦ Fin.elim0 index))
      (measurable_id.prodMk measurable_const)
  | count + 1, hcount =>
      schedule.definition73GrowingHistoryStepKernel hpath presentations
        ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) hcount⟩ epsilon ∘ₖ
          definition73GrowingHistoryPrefixKernel schedule hpath presentations epsilon count
            (Nat.le_trans (Nat.le_succ count) hcount)

/-- The zero-step law retains the supplied bottom and has no atom output
coordinate, including when the molecule has no atoms at all. -/
theorem definition73GrowingHistoryPrefixKernel_zero
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (hzero : 0 ≤ M.atomCount) :
    schedule.definition73GrowingHistoryPrefixKernel (d := d) hpath presentations epsilon 0 hzero =
      Kernel.deterministic
        (fun bottom ↦ (bottom, fun index : Fin 0 ↦ Fin.elim0 index))
        (measurable_id.prodMk measurable_const) := rfl

/-- Each actual successor is appended by composition on the left, so the
earlier prefix acts first and the new local step acts last. -/
theorem definition73GrowingHistoryPrefixKernel_succ
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (count : ℕ) (hcount : count + 1 ≤ M.atomCount) :
    schedule.definition73GrowingHistoryPrefixKernel (d := d)
        hpath presentations epsilon (count + 1) hcount =
      schedule.definition73GrowingHistoryStepKernel hpath presentations
        ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) hcount⟩ epsilon ∘ₖ
          schedule.definition73GrowingHistoryPrefixKernel hpath presentations epsilon count
            (Nat.le_trans (Nat.le_succ count) hcount) := rfl

/-- Actual s-finiteness propagates through the changing-carrier recursion;
no constant mass or Markov property of a local step is required. -/
theorem isSFiniteKernel_definition73GrowingHistoryPrefixKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (count : ℕ) (hcount : count ≤ M.atomCount) :
    IsSFiniteKernel (schedule.definition73GrowingHistoryPrefixKernel
      (d := d) hpath presentations epsilon count hcount) := by
  revert hcount
  induction count with
  | zero =>
    intro hcount
    rw [schedule.definition73GrowingHistoryPrefixKernel_zero hpath presentations epsilon hcount]
    infer_instance
  | succ count ih =>
    intro hcount
    rw [schedule.definition73GrowingHistoryPrefixKernel_succ]
    letI := ih (Nat.le_trans (Nat.le_succ count) hcount)
    letI := schedule.isSFiniteKernel_definition73GrowingHistoryStepKernel
      (d := d) hpath presentations
      ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) hcount⟩ epsilon
    infer_instance

private theorem actualHistoryPrefixFold_succ
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (count : ℕ) (hcount : count + 1 ≤ M.atomCount) :
    definition73ForwardKernelComposition
        (((List.ofFn schedule.atomAt).map fun atom ↦
          definition73AtomOutputHistoryKernel (d := d) hpath presentations atom epsilon).take
            (count + 1)) =
      definition73AtomOutputHistoryKernel hpath presentations
        (schedule.atomAt ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) hcount⟩) epsilon ∘ₖ
          definition73ForwardKernelComposition
            (((List.ofFn schedule.atomAt).map fun atom ↦
              definition73AtomOutputHistoryKernel hpath presentations atom epsilon).take count) := by
  let kernels := (List.ofFn schedule.atomAt).map fun atom ↦
    definition73AtomOutputHistoryKernel (d := d) hpath presentations atom epsilon
  have hlength : count < kernels.length := by
    simpa only [kernels, List.length_map, List.length_ofFn] using
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self count) hcount)
  have htake : kernels.take count ++ [kernels[count]] = kernels.take (count + 1) :=
    List.take_concat_get' kernels count hlength
  have hget : kernels[count] = definition73AtomOutputHistoryKernel hpath presentations
      (schedule.atomAt ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) hcount⟩) epsilon := by
    simp [kernels]
  change definition73ForwardKernelComposition (kernels.take (count + 1)) = _
  rw [← htake, definition73ForwardKernelComposition_append_singleton, hget]

/-- Exact stopped-prefix correspondence for every initial full history.
Only the fold stopped at this same count is projected; no transition after
this prefix is run or erased. All arbitrary future seeds are harmless. -/
theorem definition73ActualHistoryPrefix_map_eq_growing
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (count : ℕ) (hcount : count ≤ M.atomCount) :
    (definition73ForwardKernelComposition
      (((List.ofFn schedule.atomAt).map fun atom ↦
        definition73AtomOutputHistoryKernel (d := d) hpath presentations atom epsilon).take
          count)).map (schedule.definition73GrowingHistoryPrefixProjection hcount) =
      (schedule.definition73GrowingHistoryPrefixKernel
        hpath presentations epsilon count hcount).comap Prod.fst measurable_fst := by
  revert hcount
  induction count with
  | zero =>
    intro hcount
    rw [List.take_zero, definition73ForwardKernelComposition_nil,
      schedule.definition73GrowingHistoryPrefixKernel_zero]
    apply Kernel.ext
    intro history
    rw [Kernel.map_apply _ (schedule.measurable_definition73GrowingHistoryPrefixProjection hcount),
      Kernel.id_apply, Measure.map_dirac'
        (schedule.measurable_definition73GrowingHistoryPrefixProjection hcount),
      Kernel.comap_apply, Kernel.deterministic_apply]
    apply congrArg Measure.dirac
    apply Prod.ext
    · rfl
    · funext index
      exact Fin.elim0 index
  | succ count ih =>
    intro hcount
    have hprevious : count ≤ M.atomCount := Nat.le_trans (Nat.le_succ count) hcount
    let index : Fin M.atomCount :=
      ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) hcount⟩
    rw [actualHistoryPrefixFold_succ schedule hpath presentations epsilon count hcount,
      schedule.definition73GrowingHistoryPrefixKernel_succ, Kernel.map_comp,
      schedule.definition73AtomOutputHistoryKernel_map_growingPrefix
        hpath presentations index epsilon,
      ← Kernel.comp_map _ _ (schedule.measurable_definition73GrowingHistoryPrefixProjection hprevious),
      ih hprevious]
    apply Kernel.ext
    intro history
    rfl

/-- At the complete count, inverse terminal coordinates recover the literal
full history-boundary fold at the actual charted bottom seed. This right
side is the finite-composition definition of the existing history boundary,
without importing a second scratch copy of its shared dependencies. -/
theorem definition73GrowingHistoryPrefixKernel_terminal_map_inverse
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    (schedule.definition73GrowingHistoryPrefixKernel (d := d)
        hpath presentations epsilon M.atomCount (Nat.le_refl _)).map
          schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm =
      (definition73ForwardKernelComposition
        ((List.ofFn schedule.atomAt).map fun atom ↦
          definition73AtomOutputHistoryKernel hpath presentations atom epsilon)).comap
            (fun bottom ↦ definition73AtomOutputHistoryMeasurableEquiv hpath presentations
              (definition73BottomSeed bottom))
            ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).measurable.comp
              measurable_definition73BottomSeed) := by
  apply Kernel.ext
  intro bottom
  let initial := definition73AtomOutputHistoryMeasurableEquiv (d := d) hpath presentations
    (definition73BottomSeed bottom)
  have hbottom : initial.1 = bottom :=
    definition73BottomEndPhaseRestriction_bottomSeed bottom
  have htransport := congrArg
    (fun kernel : Kernel
        (Definition73BottomEndPhaseConfiguration d M ×
          (M.Atom → Definition73LocalPhaseTimeOutput d))
        (Definition73GrowingHistoryPrefix d M M.atomCount) ↦ kernel initial)
    (schedule.definition73ActualHistoryPrefix_map_eq_growing
      hpath presentations epsilon M.atomCount (Nat.le_refl _))
  have htake :
      (((List.ofFn schedule.atomAt).map fun atom ↦
        definition73AtomOutputHistoryKernel (d := d) hpath presentations atom epsilon).take
          M.atomCount) =
      ((List.ofFn schedule.atomAt).map fun atom ↦
        definition73AtomOutputHistoryKernel hpath presentations atom epsilon) :=
    List.take_of_length_le (by simp)
  rw [Kernel.map_apply _
      (schedule.measurable_definition73GrowingHistoryPrefixProjection (Nat.le_refl _)),
    Kernel.comap_apply, htake, hbottom] at htransport
  rw [Kernel.map_apply _ schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm.measurable,
    Kernel.comap_apply, ← htransport,
    Measure.map_map schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm.measurable
      (schedule.measurable_definition73GrowingHistoryPrefixProjection (Nat.le_refl _))]
  have hinverse : schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm ∘
      schedule.definition73GrowingHistoryPrefixProjection (d := d) (Nat.le_refl _) = id :=
    funext fun history ↦
      schedule.definition73GrowingHistoryTerminalMeasurableEquiv_reconstruct history
  rw [hinverse, Measure.map_id]

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule

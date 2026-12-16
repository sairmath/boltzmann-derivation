module

public import Boltzmann.Molecule.Definition73ScheduledPrefixAgreement
public import Boltzmann.Molecule.Definition73RawAtomStateKernel
public import Mathlib.Data.List.Induction
public import Mathlib.Data.List.TakeDrop
public import Mathlib.Data.Nat.Init

/-!
# Definition 7.3: actual full-schedule independence of unprocessed seeds

Locked source: arXiv:2408.07818v3, Definition 7.3, Remark 7.4 and
Proposition 7.5's descendant-first construction, printed pages 64--67.
The actual raw state kernels execute the literal atom enumeration in its
existing forward order. Backward induction on the remaining list proves
that prefix-agreeing states yield the same complete final-state measure.

The induction compares the actual next local output fibers, which read
only agreeing inputs. The same output establishes successor prefix
agreement; it does not make the entire intermediate states equal. At the
complete prefix, the exact edge partition and atom enumeration do give
whole-state equality. No local independence or whole-state kernel equality
is supplied as a hypothesis.

At the initial prefix, the only agreement required is on every actual
bottom end, including empty ends. All other initial edge phases and all
initial atom times are arbitrary seeds. The conclusion identifies the full
final-state measures, preserving zero or infinite masses without any
Markov or normalization assumption. It applies to one fixed schedule and
presentation family. No fixed-state compatibility, schedule independence,
global associated Delta measure or Proposition 7.5 conclusion is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem forwardKernelComposition_cons
    {State : Type*} [MeasurableSpace State]
    (first : Kernel State State) (rest : List (Kernel State State)) :
    definition73ForwardKernelComposition (first :: rest) =
      definition73ForwardKernelComposition rest ∘ₖ first := by
  induction rest using List.reverseRecOn with
  | nil => simp [definition73ForwardKernelComposition]
  | append_singleton rest last ih =>
      change definition73ForwardKernelComposition ((first :: rest) ++ [last]) =
        definition73ForwardKernelComposition (rest ++ [last]) ∘ₖ first
      simp only [definition73ForwardKernelComposition_append_singleton,
        ih, Kernel.comp_assoc]

namespace RawIncidence.Definition73AtomLinearization

variable {M : RawIncidence} {d : ℕ}

/-- Prefix-agreeing states give identical final-state measures after the
literal remaining schedule. The varying prefix relation is discharged by
the actual next input readers and the same-output state updates. -/
theorem definition73RawScheduledSuffixKernel_eq_of_prefixAgreement
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (count : ℕ) (hcount : count ≤ M.atomCount)
    {first second : Definition73AllEdgeRealAssociatedVariables d M}
    (hagrees : schedule.Definition73PrefixAgreement presentations count first second) :
    definition73ForwardKernelComposition
        (((List.ofFn schedule.atomAt).drop count).map fun atom ↦
          (presentations atom).definition73RawAtomStateKernel epsilon) first =
      definition73ForwardKernelComposition
        (((List.ofFn schedule.atomAt).drop count).map fun atom ↦
          (presentations atom).definition73RawAtomStateKernel epsilon) second := by
  let atoms : List M.Atom := List.ofFn schedule.atomAt
  let suffix (k : ℕ) : Kernel (Definition73AllEdgeRealAssociatedVariables d M)
      (Definition73AllEdgeRealAssociatedVariables d M) :=
    definition73ForwardKernelComposition ((atoms.drop k).map fun atom ↦
      (presentations atom).definition73RawAtomStateKernel epsilon)
  change suffix count first = suffix count second
  refine Nat.decreasingInduction
    (motive := fun k _ ↦
      ∀ first second : Definition73AllEdgeRealAssociatedVariables d M,
        schedule.Definition73PrefixAgreement presentations k first second →
          suffix k first = suffix k second)
    ?_ ?_ hcount first second hagrees
  · intro k hk ih first second hagrees
    let index : Fin M.atomCount := ⟨k, hk⟩
    let presentation := presentations (schedule.atomAt index)
    have hlength : k < atoms.length := by simpa only [atoms, List.length_ofFn] using hk
    have hget : atoms[k] = schedule.atomAt index := by simp [atoms, index]
    have hsuffix : suffix k = suffix (k + 1) ∘ₖ
        presentation.definition73RawAtomStateKernel epsilon := by
      dsimp only [suffix]
      rw [List.drop_eq_getElem_cons hlength, List.map_cons,
        forwardKernelComposition_cons, hget]
    have hupdate_first : Measurable (fun output : Definition73LocalPhaseTimeOutput d ↦
        presentation.updateAllEdgePhaseTimeState first output) :=
      presentation.measurable_updateAllEdgePhaseTimeState.comp
        (measurable_const.prodMk measurable_id)
    have hupdate_second : Measurable (fun output : Definition73LocalPhaseTimeOutput d ↦
        presentation.updateAllEdgePhaseTimeState second output) :=
      presentation.measurable_updateAllEdgePhaseTimeState.comp
        (measurable_const.prodMk measurable_id)
    have hlocal := schedule.rawAtomPhaseTimeKernel_eq_of_definition73PrefixAgreement
      hpath presentations index epsilon hagrees
    simp only [hsuffix]
    apply Measure.ext
    intro set hset
    rw [Kernel.comp_apply' _ _ _ hset, Kernel.comp_apply' _ _ _ hset,
      presentation.definition73RawAtomStateKernel_apply epsilon first,
      presentation.definition73RawAtomStateKernel_apply epsilon second,
      lintegral_map (Kernel.measurable_coe (suffix (k + 1)) hset) hupdate_first,
      lintegral_map (Kernel.measurable_coe (suffix (k + 1)) hset) hupdate_second,
      hlocal]
    apply lintegral_congr
    intro output
    exact congrArg (fun measure : Measure (Definition73AllEdgeRealAssociatedVariables d M) ↦
      measure set)
      (ih (presentation.updateAllEdgePhaseTimeState first output)
        (presentation.updateAllEdgePhaseTimeState second output)
        (schedule.definition73PrefixAgreement_update_succ
          hpath presentations index hagrees output))
  · intro first second hagrees
    exact congrArg (suffix M.atomCount)
      (schedule.eq_of_definition73PrefixAgreement_complete hpath presentations hagrees)

/-- The actual complete raw scheduled final-state measure depends only on
the phases at all bottom ends, including empty ones. Every other initial
phase and every initial atom-time value is an arbitrary overwritten seed. -/
theorem definition73RawScheduledKernel_apply_eq_of_bottomEndAgreement
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    {first second : Definition73AllEdgeRealAssociatedVariables d M}
    (hbottom : ∀ bottom : M.BottomEnd, first.1 bottom.1 = second.1 bottom.1) :
    definition73ForwardKernelComposition
        ((List.ofFn schedule.atomAt).map fun atom ↦
          (presentations atom).definition73RawAtomStateKernel epsilon) first =
      definition73ForwardKernelComposition
        ((List.ofFn schedule.atomAt).map fun atom ↦
          (presentations atom).definition73RawAtomStateKernel epsilon) second := by
  simpa only [List.drop_zero] using
    schedule.definition73RawScheduledSuffixKernel_eq_of_prefixAgreement
      hpath presentations epsilon 0 (Nat.zero_le _)
      ((schedule.definition73PrefixAgreement_zero_iff presentations first second).mpr hbottom)

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule

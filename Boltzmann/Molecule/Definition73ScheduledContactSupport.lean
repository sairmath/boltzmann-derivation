module

public import Boltzmann.Molecule.Definition73RegularContactSupport
public import Boltzmann.Molecule.Definition73RawBottomBoundaryKernel
public import Mathlib.Data.List.TakeDrop

/-!
# Definition 7.3: exact regular-contact support of the literal schedule

Locked source: arXiv:2408.07818v3, Definition 7.3, equations (7.3)--(7.5),
and the descendant-first construction used in Proposition 7.5.

Once an actual atom has been processed, every later scheduled write leaves
its own incoming pair, outgoing pair, and stored time unchanged. Distinct
atoms have disjoint top-output supports; any overlap between the processed
input and a later output would make the later writer a child and contradict
the actual schedule order. Thus the existing literal regular-contact state
set is preserved pointwise by every subsequent write.

Induction on the actual forward prefix combines this exact noninterference
with the actual next-step almost-everywhere contact support. The completed
raw schedule is supported on the intersection of all its atoms' existing
regular-contact sets. The same holds for the actual bottom-boundary kernel
by its explicit seed/composition bridge. No support or invariance assumption
is supplied, and no atomwise product measure is substituted for composition.

All real diameters, dimensions, seed values, original atom kinds and
literal shared-edge coordinates are retained. Zero fibers satisfy support
vacuously: no contact existence, nonzero mass, mass-one normalization, or
physical grazing-null assertion follows. The results impose no chronological
window and do not identify the global Delta or a physical indicator.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace RawIncidence.Definition73AtomLinearization

variable {M : RawIncidence} {d : ℕ}

/-- Every later scheduled write preserves exactly the already processed
atom's regular-contact membership. The incoming, outgoing, and time readers
are all protected by the actual shared-edge support and parent order. -/
theorem mem_definition73RegularContactStateSet_update_of_index_lt
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {reader writer : M.Atom}
    (horder : schedule.indexOf reader < schedule.indexOf writer)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (output : Definition73LocalPhaseTimeOutput d) :
    (presentations writer).updateAllEdgePhaseTimeState state output ∈
        (presentations reader).definition73RegularContactStateSet epsilon ↔
      state ∈ (presentations reader).definition73RegularContactStateSet epsilon := by
  have hne : writer ≠ reader := by
    intro heq
    subst writer
    exact (lt_irrefl (schedule.indexOf reader)) horder
  have hnotParent : ¬ M.Parent reader writer := by
    intro hparent
    exact (lt_asymm horder) (schedule.indexOf_lt_of_parent hparent)
  have hincoming := RawIncidence.definition73IncomingPhasePair_updateState_of_not_parent
    hpath presentations hnotParent state output
  have hcoordinates := RawIncidence.definition73KernelOutputCoordinates_updateState_of_ne
    hpath presentations hne state output
  have houtgoing :
      (presentations reader).outgoingPhasePair
          ((presentations writer).updateAllEdgePhaseTimeState state output).1 =
        (presentations reader).outgoingPhasePair state.1 :=
    congrArg Prod.fst hcoordinates
  have htime :
      ((presentations writer).updateAllEdgePhaseTimeState state output).2 reader =
        state.2 reader := congrArg Prod.snd hcoordinates
  simp only [RawIncidence.Definition73AtomBranchPresentation.definition73RegularContactStateSet,
    Set.mem_ofPred_eq, hincoming, houtgoing, htime]

private theorem ae_mem_regularContactStateSet_after_later_step
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {reader writer : M.Atom}
    (horder : schedule.indexOf reader < schedule.indexOf writer)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hstate : state ∈ (presentations reader).definition73RegularContactStateSet epsilon) :
    ∀ᵐ final ∂(presentations writer).definition73RawAtomStateKernel epsilon state,
      final ∈ (presentations reader).definition73RegularContactStateSet epsilon := by
  have hupdate : Measurable (fun output : Definition73LocalPhaseTimeOutput d ↦
      (presentations writer).updateAllEdgePhaseTimeState state output) :=
    (presentations writer).measurable_updateAllEdgePhaseTimeState.comp
      (measurable_const.prodMk measurable_id)
  rw [(presentations writer).definition73RawAtomStateKernel_apply]
  apply (ae_map_iff hupdate.aemeasurable
    ((presentations reader).measurableSet_definition73RegularContactStateSet epsilon)).mpr
  exact Filter.Eventually.of_forall (fun output ↦
    (schedule.mem_definition73RegularContactStateSet_update_of_index_lt
      hpath presentations horder epsilon state output).mpr hstate)

/-- In the actual forward prefix, every atom whose literal schedule index
has already been executed satisfies its own final-state regular-contact
equations almost everywhere. The prefix contains the first `count` kernels
of the original ordered list, with no replacement by independent factors. -/
theorem ae_definition73RawScheduledPrefixKernel_contact
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (count : ℕ) (hcount : count ≤ M.atomCount)
    (initial : Definition73AllEdgeRealAssociatedVariables d M)
    (atom : M.Atom) (hprocessed : (schedule.indexOf atom).val < count) :
    ∀ᵐ final ∂definition73ForwardKernelComposition
        (((List.ofFn schedule.atomAt).map fun current ↦
          (presentations current).definition73RawAtomStateKernel epsilon).take count) initial,
      final ∈ (presentations atom).definition73RegularContactStateSet epsilon := by
  let kernels : List (Kernel (Definition73AllEdgeRealAssociatedVariables d M)
      (Definition73AllEdgeRealAssociatedVariables d M)) :=
    (List.ofFn schedule.atomAt).map fun current ↦
      (presentations current).definition73RawAtomStateKernel epsilon
  suffices hprefix : ∀ k : ℕ, k ≤ M.atomCount → ∀ current : M.Atom,
      (schedule.indexOf current).val < k →
        ∀ᵐ final ∂definition73ForwardKernelComposition (kernels.take k) initial,
          final ∈ (presentations current).definition73RegularContactStateSet epsilon from
    hprefix count hcount atom hprocessed
  intro k
  induction k with
  | zero =>
      intro _ current hcurrent
      exact (Nat.not_lt_zero _ hcurrent).elim
  | succ k ih =>
      intro hk current hcurrent
      have hklt : k < M.atomCount := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk
      let index : Fin M.atomCount := ⟨k, hklt⟩
      have hlength : k < kernels.length := by
        simpa only [kernels, List.length_map, List.length_ofFn] using hklt
      have htake : kernels.take k ++ [kernels[k]] = kernels.take (k + 1) :=
        List.take_concat_get' kernels k hlength
      have hget : kernels[k] =
          (presentations (schedule.atomAt index)).definition73RawAtomStateKernel epsilon := by
        simp [kernels, index]
      rw [← htake, definition73ForwardKernelComposition_append_singleton, hget]
      apply Kernel.ae_comp_of_ae_ae
        ((presentations current).measurableSet_definition73RegularContactStateSet epsilon)
      by_cases hlast : current = schedule.atomAt index
      · subst current
        exact Filter.Eventually.of_forall (fun middle ↦
          (schedule.ae_definition73RawAtomStateKernel_self_support
            hpath presentations epsilon (schedule.atomAt index) middle).mono
              (fun _ hfinal ↦ hfinal.2))
      · have hindex_ne : (schedule.indexOf current).val ≠ k := by
          intro heq
          apply hlast
          apply schedule.indexOf_injective
          apply Fin.ext
          simpa only [schedule.indexOf_atomAt, index] using heq
        have hbefore : (schedule.indexOf current).val < k := by omega
        have horder : schedule.indexOf current < schedule.indexOf (schedule.atomAt index) := by
          change (schedule.indexOf current).val <
            (schedule.indexOf (schedule.atomAt index)).val
          simpa only [schedule.indexOf_atomAt, index] using hbefore
        filter_upwards [ih (Nat.le_of_lt hklt) current hbefore] with middle hmiddle
        exact schedule.ae_mem_regularContactStateSet_after_later_step
          hpath presentations horder epsilon middle hmiddle

/-- The actual complete raw scheduled kernel is almost everywhere on all
of its atoms' literal regular-contact loci simultaneously. This is a support
statement for the genuine composed measure, including its zero fibers. -/
theorem ae_definition73RawScheduledKernel_contact
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (initial : Definition73AllEdgeRealAssociatedVariables d M) :
    ∀ᵐ final ∂definition73ForwardKernelComposition
        ((List.ofFn schedule.atomAt).map fun atom ↦
          (presentations atom).definition73RawAtomStateKernel epsilon) initial,
      ∀ atom : M.Atom, final ∈ (presentations atom).definition73RegularContactStateSet epsilon := by
  apply ae_all_iff.mpr
  intro atom
  have hprefix := schedule.ae_definition73RawScheduledPrefixKernel_contact
    hpath presentations epsilon M.atomCount le_rfl initial atom (schedule.indexOf atom).isLt
  have htake :
      (((List.ofFn schedule.atomAt).map fun current ↦
        (presentations current).definition73RawAtomStateKernel (d := d) epsilon).take M.atomCount) =
      ((List.ofFn schedule.atomAt).map fun current ↦
        (presentations current).definition73RawAtomStateKernel epsilon) := by
    apply List.take_of_length_le
    simp only [List.length_map, List.length_ofFn, le_refl]
  rw [htake] at hprefix
  exact hprefix

/-- The genuine raw bottom-boundary kernel inherits simultaneous contact
support through its actual seed/composition identity. No boundary-mass or
seed-positivity premise is introduced, and empty bottom ends are retained. -/
theorem ae_definition73RawBottomBoundaryKernel_contact
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    ∀ᵐ final ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom,
      ∀ atom : M.Atom, final ∈ (presentations atom).definition73RegularContactStateSet epsilon := by
  rw [schedule.definition73RawBottomBoundaryKernel_apply]
  exact schedule.ae_definition73RawScheduledKernel_contact hpath presentations epsilon
    (definition73BottomSeed bottom)

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule

module

public import Boltzmann.Molecule.FixedClockVectorAtomKernel
public import Boltzmann.Molecule.Definition73ScheduledContactSupport

/-!
# All original O copies on the exact fixed-clock vector schedule

This is the finite descendant-first composition of the actual vector-only
atom kernels, with the original signed clocks supplied as parameters.
Definition 7.3, printed pages 64--65, distinguishes these vector equations
from the radial and incoming-flux factors; no regular-contact restriction
is inserted here.

An O step establishes its own two ordered full-phase copies. Every later
step preserves them by literal shared-edge noninterference and the actual
schedule order. The prefix induction below follows the existing forward
kernel composition, not a product of independent atom fibers. Initial
all-edge states and real diameters are arbitrary. Empty atom schedules and
original empty ends are retained.

This supplies support for this exact finite vector-only kernel. It does
not identify the whole Delta operator or an arbitrary fixed-end fiber,
and it does not derive C normals, radial equations or strict contact.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.FixedClockVectorScheduleSupport

open Classical MeasureTheory ProbabilityTheory
open FixedClockVectorAtomKernel
open scoped ProbabilityTheory

noncomputable section

private theorem ae_fixedClockVectorPrefix_overlapCopies
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (times : M.Atom → ℝ) (count : ℕ) (hcount : count ≤ M.atomCount)
    (initial : Definition73AllEdgeRealAssociatedVariables d M)
    (atom : M.Atom) (kind : M.atomKind atom = .O)
    (hprocessed : (schedule.indexOf atom).val < count) :
    ∀ᵐ final ∂definition73ForwardKernelComposition
        (((List.ofFn schedule.atomAt).map
          (fixedClockVectorAtomKernel presentations epsilon times)).take count) initial,
      (presentations atom).outgoingPhasePair final.1 =
        (presentations atom).incomingPhasePair final.1 := by
  let kernels : List (Kernel (Definition73AllEdgeRealAssociatedVariables d M)
      (Definition73AllEdgeRealAssociatedVariables d M)) :=
    (List.ofFn schedule.atomAt).map (fixedClockVectorAtomKernel presentations epsilon times)
  suffices hprefix : ∀ k : ℕ, k ≤ M.atomCount → ∀ current : M.Atom,
      M.atomKind current = .O → (schedule.indexOf current).val < k →
        ∀ᵐ final ∂definition73ForwardKernelComposition (kernels.take k) initial,
          (presentations current).outgoingPhasePair final.1 =
            (presentations current).incomingPhasePair final.1 from
    hprefix count hcount atom kind hprocessed
  intro k
  induction k with
  | zero =>
      intro _ current _ hcurrent
      exact (Nat.not_lt_zero _ hcurrent).elim
  | succ k ih =>
      intro hk current hkind hcurrent
      have hklt : k < M.atomCount := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk
      let index : Fin M.atomCount := ⟨k, hklt⟩
      have hlength : k < kernels.length := by
        simpa only [kernels, List.length_map, List.length_ofFn] using hklt
      have htake : kernels.take k ++ [kernels[k]] = kernels.take (k + 1) :=
        List.take_concat_get' kernels k hlength
      have hget : kernels[k] =
          fixedClockVectorAtomKernel presentations epsilon times (schedule.atomAt index) := by
        simp [kernels, index]
      rw [← htake, definition73ForwardKernelComposition_append_singleton, hget]
      apply Kernel.ae_comp_of_ae_ae
        (measurableSet_eq_fun
          ((presentations current).measurable_outgoingPhasePair.comp measurable_fst)
          ((presentations current).measurable_incomingPhasePair.comp measurable_fst))
      by_cases hlast : current = schedule.atomAt index
      · subst current
        exact Filter.Eventually.of_forall (fun middle ↦
          ae_fixedClockVectorAtomKernel_self_overlapCopies schedule hpath presentations
            epsilon times (schedule.atomAt index) hkind middle)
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
        filter_upwards [ih (Nat.le_of_lt hklt) current hkind hbefore] with middle hmiddle
        exact ae_fixedClockVectorAtomKernel_overlapCopies_of_index_lt
          schedule hpath presentations horder epsilon times middle hmiddle

/-- The complete literal vector-only schedule satisfies BOTH ordered
full-phase copies at ALL original O-atoms on one almost-everywhere set.
There is no initial-state support or fixed-clock sign assumption. -/
theorem ae_fixedClockVectorSchedule_overlapCopies
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (times : M.Atom → ℝ)
    (initial : Definition73AllEdgeRealAssociatedVariables d M) :
    ∀ᵐ final ∂definition73ForwardKernelComposition
        ((List.ofFn schedule.atomAt).map
          (fixedClockVectorAtomKernel presentations epsilon times)) initial,
      ∀ atom : M.Atom, M.atomKind atom = .O →
        (presentations atom).outgoingPhasePair final.1 =
          (presentations atom).incomingPhasePair final.1 := by
  apply ae_all_iff.mpr
  intro atom
  by_cases kind : M.atomKind atom = .O
  · have hprefix := ae_fixedClockVectorPrefix_overlapCopies schedule hpath presentations
      epsilon times M.atomCount le_rfl initial atom kind (schedule.indexOf atom).isLt
    have takeAll :
        (((List.ofFn schedule.atomAt).map
          (fixedClockVectorAtomKernel (d := d) presentations epsilon times)).take M.atomCount) =
        ((List.ofFn schedule.atomAt).map
          (fixedClockVectorAtomKernel presentations epsilon times)) := by
      apply List.take_of_length_le
      simp only [List.length_map, List.length_ofFn, le_refl]
    rw [takeAll] at hprefix
    exact hprefix.mono (fun _ equation _ ↦ equation)
  · exact Filter.Eventually.of_forall (fun _ impossible ↦ (kind impossible).elim)

end

end Boltzmann.Molecule.FixedClockVectorScheduleSupport

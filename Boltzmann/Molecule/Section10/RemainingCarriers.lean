module

public import Boltzmann.Molecule.Cutting.ToyUpSigma
public import Boltzmann.Molecule.Cutting.ToyCutExecution

/-!
# Remark 10.7: original atoms cannot return after cutting

Locked source: arXiv:2408.07818v3, Remark 10.7, printed page 99.
The existing UP relation tests `degreeIn state.remaining`; its chosen cut
is removed from that same original carrier. The lemmas below extend the
existing one-step exclusion to arbitrary continuations and recorded runs.

The last equivalence concerns the existing actual molecule executor, not a
new transition system. It identifies its final atoms with precisely the
original atoms outside every supplied cut, through the composed original
atom maps. It may be applied after either existing cut output: retaining the
fixed side after freeing a set, or retaining the free side after fixing its
complement. Output degrees are always degrees of that actual output; no
equality of free-side and fixed-side boundary degrees is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Every legal continuation keeps a subset of the original current atoms.
No termination, fullness, or physical realization premise is needed. -/
theorem UpReaches.section10_remaining_subset {state final : M.UpState}
    (reach : M.UpReaches state final) : final.remaining ⊆ state.remaining := by
  induction reach using Relation.ReflTransGen.head_induction_on with
  | refl => exact Finset.Subset.refl _
  | head next _ ih =>
      obtain ⟨cut, step⟩ := next
      exact ih.trans step.remaining_subset

/-- Previously removed original atoms stay absent at every reachable state. -/
theorem UpReaches.section10_disjoint_remaining {state final : M.UpState}
    (reach : M.UpReaches state final) {removed : Finset M.Atom}
    (absent : Disjoint removed state.remaining) : Disjoint removed final.remaining :=
  Finset.disjoint_left.mpr fun _ member survives =>
    Finset.disjoint_left.mp absent member (reach.section10_remaining_subset survives)

private theorem reach_invariant {state final : M.UpState}
    (reach : M.UpReaches state final) (invariant : M.UpInvariant state) :
    M.UpInvariant final := by
  induction reach using Relation.ReflTransGen.head_induction_on with
  | refl => exact invariant
  | head next _ ih =>
      obtain ⟨cut, step⟩ := next
      exact ih (step.upInvariant invariant)

/-- A cut and any later legal cut are disjoint on the literal original atom
carrier. Administrative empty cuts are included. -/
theorem UpStep.section10_disjoint_later_cut
    {state next later final : M.UpState} {cut laterCut : Finset M.Atom}
    (step : M.UpStep state cut next) (invariant : M.UpInvariant state)
    (reach : M.UpReaches next later) (laterStep : M.UpStep later laterCut final) :
    Disjoint cut laterCut := by
  apply Finset.disjoint_left.mpr
  intro atom inCut inLater
  have inNext := reach.section10_remaining_subset
    (toyUpStep_cut_subset laterStep (reach_invariant reach (step.upInvariant invariant)) inLater)
  exact step.notMem_remaining_of_mem_cut inCut inNext

private theorem run_cuts_subset {state final : M.UpState}
    {steps : List (M.UpState × Finset M.Atom)}
    (run : M.ToyUpRun state steps final) (invariant : M.UpInvariant state) :
    ∀ entry ∈ steps, entry.2 ⊆ state.remaining := by
  induction run with
  | nil => simp
  | cons step _ ih =>
      intro entry member
      rcases List.mem_cons.mp member with rfl | member
      · exact toyUpStep_cut_subset step invariant
      · exact (ih (step.upInvariant invariant) entry member).trans step.remaining_subset

/-- Every original atom is cut at most once in any actual recorded UP run.
The existing recording contains the actual `UpStep` witnesses, even though
its historical name has a `Toy` prefix. No C-only premise is required. -/
theorem ToyUpRun.section10_pairwise_disjoint_cuts {state final : M.UpState}
    {steps : List (M.UpState × Finset M.Atom)}
    (run : M.ToyUpRun state steps final) (invariant : M.UpInvariant state) :
    (steps.map Prod.snd).Pairwise Disjoint := by
  induction run with
  | nil => exact List.Pairwise.nil
  | cons step tail ih =>
      rw [List.map_cons, List.pairwise_cons]
      refine ⟨?_, ih (step.upInvariant invariant)⟩
      intro laterCut member
      obtain ⟨entry, inSteps, rfl⟩ := List.mem_map.mp member
      apply Finset.disjoint_left.mpr
      intro atom inCut inLater
      exact step.notMem_remaining_of_mem_cut inCut
        (run_cuts_subset tail (step.upInvariant invariant) entry inSteps inLater)

/-- Counted traces obey the same remaining-carrier convention, independently
of their recorded number of four-pieces. -/
theorem UpTrace.section10_remaining_subset {state final : M.UpState} {count : ℕ}
    (trace : M.UpTrace state final count) : final.remaining ⊆ state.remaining := by
  induction trace with
  | nil => exact Finset.Subset.refl _
  | consFour step _ _ ih => exact ih.trans step.remaining_subset
  | consOther step _ _ ih => exact ih.trans step.remaining_subset

end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- Exact original atom carrier of the final actual remainder, after an
arbitrary list of cuts. Repeated or overlapping requests remove an atom
only at its first occurrence. This uses the actual output atom equivalences,
and includes empty initial carriers and the empty cutting sequence. -/
def section10CutExecutionRemainingAtoms (data : MoleculeData) (wf : data.WellFormed)
    (cuts : List (Finset data.incidence.Atom)) :
    (data.toyCutExecution wf cuts).2.incidence.Atom ≃
      {atom : data.incidence.Atom // ∀ cut ∈ cuts, atom ∉ cut} := by
  classical
  cases cuts with
  | nil =>
      rw [toyCutExecution]
      exact (Equiv.subtypeUnivEquiv (p := fun atom : data.incidence.Atom =>
        ∀ cut ∈ ([] : List (Finset data.incidence.Atom)), atom ∉ cut)
        (fun _ => by simp)).symm
  | cons cut rest =>
      let next := data.toyCutOutput wf cut false
      let atoms := data.toyCutOutputAtoms wf cut false
      let remainingCuts := rest.map (data.toyCutRemainingSelection wf cut)
      let after := next.section10CutExecutionRemainingAtoms
        (data.toyCutOutput_wellFormed wf cut false) remainingCuts
      rw [toyCutExecution]
      refine after.trans ?_
      refine
        { toFun := fun a => ⟨(atoms a.1).1, ?_⟩
          invFun := fun a => ⟨atoms.symm ⟨a.1, ?_⟩, ?_⟩
          left_inv := ?_
          right_inv := ?_ }
      · intro selected member
        rcases List.mem_cons.mp member with equal | member
        · simpa only [equal] using of_decide_eq_false (atoms a.1).2
        · intro inSelected
          exact a.2 _ (List.mem_map.mpr ⟨selected, member, rfl⟩)
            ((data.mem_toyCutRemainingSelection wf cut selected a.1).mpr inSelected)
      · exact decide_eq_false (a.2 cut (List.mem_cons_self))
      · intro selected member
        obtain ⟨original, inRest, equal⟩ := List.mem_map.mp member
        rw [← equal]
        intro inSelected
        have inOriginal := (data.mem_toyCutRemainingSelection wf cut original _).mp inSelected
        change (atoms (atoms.symm _)).1 ∈ original at inOriginal
        rw [atoms.apply_symm_apply] at inOriginal
        exact a.2 original (List.mem_cons_of_mem _ inRest) inOriginal
      · intro a
        apply Subtype.ext
        exact atoms.symm_apply_apply a.1
      · intro a
        apply Subtype.ext
        change (atoms (atoms.symm _)).1 = a.1
        rw [atoms.apply_symm_apply]
termination_by cuts.length
decreasing_by simp

end
end Boltzmann.Molecule.MoleculeData

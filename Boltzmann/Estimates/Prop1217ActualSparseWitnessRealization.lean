module

public import Boltzmann.Estimates.Prop1217ActualSparseWitnessMaximum

/-!
# Realize a selected finite family of actual good steps in bounded slots

A set of at most k genuine good steps supplies original finite clause
witnesses. Enumerate those step identities once, put one witness into each
corresponding slot, and leave the remaining slots empty. The resulting
code is admissible on the SAME physical state and counts at least the
selected steps. No sparse-code existence premise is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- Actual good steps with cardinality at most k produce a genuine
admissible k-slot witness code, retaining their literal identities. -/
theorem q1217_actual_sparse_witness_realization {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (T : M.proposition1217Tally) (k : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (selected : Finset T.steps.toFinset) (fits : selected.card ≤ k)
    (good : ∀ step ∈ selected, M.IsGoodPiece step.val.1 step.val.2
      (q1217_actual_tally_splittingData (q1217PhysicalStateData D state) T)) :
    ∃ code : q1217ActualSparseWitnessCode T k,
      q1217SparseWitnessAdmissible D T code state ∧ selected.card ≤ q1217SparseWitnessCount code := by
  have witnesses (step : selected) : ∃ witness : q1217GoodWitness M,
      q1217GoodWitnessValid step.val.val.1 step.val.val.2
        (q1217_actual_tally_splittingData (q1217PhysicalStateData D state) T) witness :=
    q1217_good_exists_witness _ _ _ (good step.val step.property)
  choose witness witnessValid using witnesses
  let enumeration := selected.equivFin
  let atIndex (index : Fin selected.card) : selected := enumeration.symm index
  let code : q1217ActualSparseWitnessCode T k := fun slot =>
    if inside : slot.val < selected.card then
      some ((atIndex ⟨slot.val, inside⟩).val, witness (atIndex ⟨slot.val, inside⟩)) else none
  have occupied (slot : Fin k) (inside : slot.val < selected.card) :
      code slot = some ((atIndex ⟨slot.val, inside⟩).val, witness (atIndex ⟨slot.val, inside⟩)) := by
    simp only [code, dite_eq_left inside]
  have admissible : q1217SparseWitnessAdmissible D T code state := by
    constructor
    · intro i j step first second firstSlot secondSlot
      by_cases firstInside : i.val < selected.card
      · by_cases secondInside : j.val < selected.card
        · have firstStep := congrArg Prod.fst (Option.some.inj ((occupied i firstInside).symm.trans firstSlot))
          have secondStep := congrArg Prod.fst (Option.some.inj ((occupied j secondInside).symm.trans secondSlot))
          have same : atIndex ⟨i.val, firstInside⟩ = atIndex ⟨j.val, secondInside⟩ :=
            Subtype.ext (firstStep.trans secondStep.symm)
          exact Fin.ext (congrArg (fun index : Fin selected.card => index.val) (enumeration.symm.injective same))
        · simp only [code, dite_eq_right secondInside] at secondSlot
          cases secondSlot
      · simp only [code, dite_eq_right firstInside] at firstSlot
        cases firstSlot
    · intro slot step actual selectedSlot
      by_cases inside : slot.val < selected.card
      · have equal := Option.some.inj ((occupied slot inside).symm.trans selectedSlot)
        have stepEqual := congrArg Prod.fst equal
        have witnessEqual := congrArg Prod.snd equal
        dsimp only [Prod.fst, Prod.snd] at stepEqual witnessEqual
        rw [← stepEqual, ← witnessEqual]
        exact witnessValid (atIndex ⟨slot.val, inside⟩)
      · simp only [code, dite_eq_right inside] at selectedSlot
        cases selectedSlot
  let slots := Finset.univ.filter (fun slot : Fin k => code slot ≠ none)
  let embedding : selected → slots := fun step =>
    ⟨⟨(enumeration step).val, (enumeration step).isLt.trans_le fits⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [occupied _ (enumeration step).isLt]
        exact Option.some_ne_none _⟩⟩
  have injective : Function.Injective embedding := by
    intro first second same
    apply enumeration.injective
    apply Fin.ext
    exact congrArg (fun slot : slots => slot.val.val) same
  have count := Fintype.card_le_of_injective embedding injective
  refine ⟨code, admissible, ?_⟩
  change selected.card ≤ slots.card
  simpa only [Fintype.card_coe] using count

end Boltzmann.HardSphere

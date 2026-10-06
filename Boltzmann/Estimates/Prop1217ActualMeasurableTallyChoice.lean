module

public import Boltzmann.Estimates.Prop1217ActualFiniteTallies
public import Boltzmann.Estimates.Prop1217FiniteMeasurableMaximum

/-!
# A measurable choice among actual complete cutting sequences

One actual seed cutting fixes the start set and certifies that its finite
family is nonempty. Enumerate ALL actual complete tallies with this same
start, score each by its proved measurable original gain, and choose the
least maximizing code. The chosen tally keeps its own genuine history
and dominates every source-produced tally with the same start.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private noncomputable def tallyEquiv (M : RawIncidence) :
    M.proposition1217Tally ≃ Fin (@Fintype.card M.proposition1217Tally (q1217ActualTallyFintype M)) :=
  @Fintype.equivFin M.proposition1217Tally (q1217ActualTallyFintype M)

private noncomputable def codes (M : RawIncidence) (seed : M.proposition1217Tally) :
    Finset (Fin (@Fintype.card M.proposition1217Tally (q1217ActualTallyFintype M))) :=
  Finset.univ.filter fun code => ((tallyEquiv M).symm code).start = seed.start

private theorem codes_nonempty (M : RawIncidence) (seed : M.proposition1217Tally) :
    (codes M seed).Nonempty := by
  refine ⟨tallyEquiv M seed, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  rw [Equiv.symm_apply_apply]

private noncomputable def score (M : RawIncidence) {d : ℕ} (D : M.SplittingData d)
    (code : Fin (@Fintype.card M.proposition1217Tally (q1217ActualTallyFintype M)))
    (state : Definition73AllEdgeRealAssociatedVariables d M) : ℝ :=
  let T := (tallyEquiv M).symm code
  proposition1217Gain d
    (T.goodCount (q1217_actual_tally_splittingData (q1217PhysicalStateData D state) T)) T.fourCount

/-- The actual least-maximal-gain code gives a finite Definition 8.9
splitting, using a fixed original family of actual complete tallies. -/
noncomputable def q1217ActualMaximumSplitting (M : RawIncidence) {d : ℕ} (D : M.SplittingData d)
    (seed : M.proposition1217Tally) : Splitting (Definition73AllEdgeRealAssociatedVariables d M) where
  numCases := @Fintype.card M.proposition1217Tally (q1217ActualTallyFintype M)
  subCase := q1217FiniteMaximumCode (codes M seed) (codes_nonempty M seed) (score M D)

/-- Decode the selected code to the actual tally itself. -/
noncomputable def q1217ActualMaximumTally (M : RawIncidence) {d : ℕ} (D : M.SplittingData d)
    (seed : M.proposition1217Tally) (state : Definition73AllEdgeRealAssociatedVariables d M) :
    M.proposition1217Tally :=
  (tallyEquiv M).symm ((q1217ActualMaximumSplitting M D seed).subCase state)

/-- The selected actual tally has the original start and at least the
original gain of every complete tally with that start. -/
theorem q1217_actual_maximum_tally_spec (M : RawIncidence) {d : ℕ} (D : M.SplittingData d)
    (seed : M.proposition1217Tally) (state : Definition73AllEdgeRealAssociatedVariables d M) :
    let selected := q1217ActualMaximumTally M D seed state
    selected.start = seed.start ∧
      ∀ T : M.proposition1217Tally, T.start = seed.start →
        proposition1217Gain d
          (T.goodCount (q1217_actual_tally_splittingData (q1217PhysicalStateData D state) T)) T.fourCount ≤
        proposition1217Gain d
          (selected.goodCount (q1217_actual_tally_splittingData (q1217PhysicalStateData D state) selected)) selected.fourCount := by
  intro selected
  have maximum := q1217_finite_maximum_code_spec (codes M seed) (codes_nonempty M seed) (score M D) state
  refine ⟨(Finset.mem_filter.mp maximum.1).2, ?_⟩
  intro T sameStart
  have member : tallyEquiv M T ∈ codes M seed := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Equiv.symm_apply_apply]
    exact sameStart
  have gain := maximum.2 (tallyEquiv M T) member
  dsimp only [score] at gain
  rw [Equiv.symm_apply_apply] at gain
  exact gain

/-- Measurability is derived from the original actual good events and
the deterministic finite maximum; no selectable-family oracle is used. -/
theorem q1217_actual_maximum_splitting_measurable (M : RawIncidence) {d : ℕ} (D : M.SplittingData d)
    (seed : M.proposition1217Tally) : Measurable (q1217ActualMaximumSplitting M D seed).subCase := by
  exact q1217_finite_maximum_code_measurable (codes M seed) (codes_nonempty M seed) (score M D)
    (fun code => q1217_actual_gain_measurable M D ((tallyEquiv M).symm code))

end Boltzmann.HardSphere

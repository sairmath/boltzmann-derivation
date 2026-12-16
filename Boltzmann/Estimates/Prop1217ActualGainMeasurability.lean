module

public import Boltzmann.Estimates.Prop1217ActualGoodEventMeasurability

/-!
# Measurable actual good counts and cutting gains

Count the original good events on the literal finite step list of a
fixed actual tally. Its original gain is then a measurable real function
on the unchanged physical phase and clock carrier. These facts support
finite measurable choices among actual complete cutting sequences.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- The SAME actual tally's good count is a finite sum of measurable
original good-piece indicators, including its generated prior-cut history. -/
theorem q1217_actual_good_count_measurable (M : RawIncidence) {d : ℕ} (D : M.SplittingData d)
    (T : M.proposition1217Tally) :
    Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
      (T.goodCount (q1217_actual_tally_splittingData (q1217PhysicalStateData D state) T) : ℝ)) := by
  have counts (steps : List (Finset M.Atom × Finset M.Atom)) :
      Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
        (steps.countP (fun sa => decide
          (M.IsGoodPiece sa.1 sa.2 (q1217_actual_tally_splittingData (q1217PhysicalStateData D state) T))) : ℝ)) := by
    induction steps with
    | nil => simpa only [List.countP_nil, Nat.cast_zero] using (measurable_const : Measurable (fun _ : Definition73AllEdgeRealAssociatedVariables d M => (0 : ℝ)))
    | cons sa rest ih =>
        have event := q1217_actual_good_event_measurable M D T sa.1 sa.2
        have indicator : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
            if M.IsGoodPiece sa.1 sa.2 (q1217_actual_tally_splittingData (q1217PhysicalStateData D state) T)
              then (1 : ℝ) else 0) := Measurable.ite event measurable_const measurable_const
        convert ih.add indicator using 1
        ext state
        simp [List.countP_cons]
  exact counts T.steps

/-- The exact original gain of a fixed actual complete cutting is
measurable; neither a good count nor a gain bound is an input. -/
theorem q1217_actual_gain_measurable (M : RawIncidence) {d : ℕ} (D : M.SplittingData d)
    (T : M.proposition1217Tally) :
    Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
      proposition1217Gain d
        (T.goodCount (q1217_actual_tally_splittingData (q1217PhysicalStateData D state) T)) T.fourCount) := by
  exact ((q1217_actual_good_count_measurable M D T).const_mul (upsilon d / 2)).sub_const
    ((d : ℝ) * (T.fourCount : ℝ))

end Boltzmann.HardSphere

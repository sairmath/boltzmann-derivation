module

public import Boltzmann.Molecule.Cutting.Section15StrongTests
public import Boltzmann.Molecule.Cutting.ToyGoodnessSplitting

/-!
# Exact strong-degeneracy indicator splitting of the same input

Source: Definition 12.4 and Proposition 15.1. The finite cells separately
fix every original position and velocity comparison. They are measurable,
partition every original reader point, and recover the same Q by a finite
indicator sum. A false bit gives a single support-wide far inequality;
it is not a pointwise disjunction with witnesses depending on the point.
The original integrated carrier is retained using its existing full-input
reader equivalence. No physical realization or good-output conclusion is
included as a field or assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

def section15StrongProfile (orientation : M.BondOrientationWellFormed)
    (d : ℕ) (epsilon : ℝ) (z : Definition73AllEdgeRealAssociatedVariables d M) :
    M.Section15StrongTest orientation → Bool :=
  fun test => decide (M.section15StrongTestHolds orientation d epsilon test z)

def section15StrongCell (orientation : M.BondOrientationWellFormed)
    (d : ℕ) (epsilon : ℝ) (profile : M.Section15StrongTest orientation → Bool) :
    Set (Definition73AllEdgeRealAssociatedVariables d M) :=
  {z | M.section15StrongProfile orientation d epsilon z = profile}

theorem section15StrongCell_test_iff (orientation : M.BondOrientationWellFormed)
    {d : ℕ} {epsilon : ℝ} {profile : M.Section15StrongTest orientation → Bool}
    {z : Definition73AllEdgeRealAssociatedVariables d M}
    (member : z ∈ M.section15StrongCell orientation d epsilon profile)
    (test : M.Section15StrongTest orientation) :
    M.section15StrongTestHolds orientation d epsilon test z ↔ profile test = true := by
  have equal := congrFun member test
  simpa only [section15StrongProfile, decide_eq_true_eq] using
    (congrArg (fun bit : Bool => bit = true) equal).to_iff

/-- The same chosen coordinate is far on the entire cell, even for an
empty cell; no unsupported nonempty-support premise is introduced. -/
theorem section15StrongCell_test_far (orientation : M.BondOrientationWellFormed)
    {d : ℕ} {epsilon : ℝ} {profile : M.Section15StrongTest orientation → Bool}
    (test : M.Section15StrongTest orientation) (negative : profile test = false) :
    ∀ z ∈ M.section15StrongCell orientation d epsilon profile,
      Real.rpow epsilon (1 - initialLinkUpsilon d) ≤
        M.section15StrongTestDistance orientation test z := by
  intro z member
  apply le_of_lt
  apply lt_of_not_ge
  intro near
  have positive := (M.section15StrongCell_test_iff orientation member test).mp near
  rw [negative] at positive
  cases positive

theorem section15StrongCell_unique (orientation : M.BondOrientationWellFormed)
    (d : ℕ) (epsilon : ℝ) (z : Definition73AllEdgeRealAssociatedVariables d M) :
    ∃! profile : M.Section15StrongTest orientation → Bool,
      z ∈ M.section15StrongCell orientation d epsilon profile :=
  ⟨M.section15StrongProfile orientation d epsilon z, rfl, fun _ equal => equal.symm⟩

theorem section15StrongTestDistance_measurable (orientation : M.BondOrientationWellFormed)
    (d : ℕ) (test : M.Section15StrongTest orientation) :
    Measurable (M.section15StrongTestDistance orientation (d := d) test) := by
  have phase (edge : M.Edge) : Measurable
      (fun z : Definition73AllEdgeRealAssociatedVariables d M => z.1 edge) :=
    (measurable_pi_apply edge).comp measurable_fst
  unfold section15StrongTestDistance
  split
  · exact (phase _).fst.dist (phase _).fst
  · exact (phase _).snd.dist (phase _).snd

theorem section15StrongTestHolds_measurableSet (orientation : M.BondOrientationWellFormed)
    (d : ℕ) (epsilon : ℝ) (test : M.Section15StrongTest orientation) :
    MeasurableSet {z | M.section15StrongTestHolds orientation d epsilon test z} :=
  measurableSet_le (M.section15StrongTestDistance_measurable orientation d test) measurable_const

theorem section15StrongCell_measurableSet (orientation : M.BondOrientationWellFormed)
    (d : ℕ) (epsilon : ℝ) (profile : M.Section15StrongTest orientation → Bool) :
    MeasurableSet (M.section15StrongCell orientation d epsilon profile) := by
  have cell : M.section15StrongCell orientation d epsilon profile =
      ⋂ test, {z | M.section15StrongProfile orientation d epsilon z test = profile test} := by
    ext z
    simp only [section15StrongCell, Set.mem_ofPred_eq, Set.mem_iInter, funext_iff]
  rw [cell]
  apply MeasurableSet.iInter
  intro test
  cases chosen : profile test with
  | false =>
    change MeasurableSet {z | decide (M.section15StrongTestHolds orientation d epsilon test z) = false}
    convert (M.section15StrongTestHolds_measurableSet orientation d epsilon test).compl using 1
    ext z
    exact decide_eq_false_iff_not
  | true =>
    simpa [section15StrongProfile] using
      M.section15StrongTestHolds_measurableSet orientation d epsilon test

theorem section15StrongCell_sum_indicator (orientation : M.BondOrientationWellFormed)
    (d : ℕ) (epsilon : ℝ) (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) :
    ∑ profile : M.Section15StrongTest orientation → Bool,
      (M.section15StrongCell orientation d epsilon profile).indicator Q = Q := by
  funext z
  rw [Finset.sum_apply, Finset.sum_eq_single (M.section15StrongProfile orientation d epsilon z)]
  · apply Set.indicator_of_mem
    rfl
  · intro profile _ different
    exact Set.indicator_of_notMem (fun member => different member.symm) Q
  · simp

theorem section15StrongCell_support_subset (orientation : M.BondOrientationWellFormed)
    (d : ℕ) (epsilon : ℝ) (profile : M.Section15StrongTest orientation → Bool)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) :
    Function.support ((M.section15StrongCell orientation d epsilon profile).indicator Q) ⊆
      M.section15StrongCell orientation d epsilon profile := Set.support_indicator_subset

def section15StrongInputCell (full : M.IsFull) (orientation : M.BondOrientationWellFormed)
    (d : ℕ) (epsilon : ℝ) (profile : M.Section15StrongTest orientation → Bool) :
    Set (Definition73RealAssociatedVariables d M) :=
  (M.toyFullRealAssociatedReaderEquiv full d) ⁻¹'
    M.section15StrongCell orientation d epsilon profile

theorem section15StrongInputCell_measurableSet (full : M.IsFull)
    (orientation : M.BondOrientationWellFormed) (d : ℕ) (epsilon : ℝ)
    (profile : M.Section15StrongTest orientation → Bool) :
    MeasurableSet (M.section15StrongInputCell full orientation d epsilon profile) :=
  (M.section15StrongCell_measurableSet orientation d epsilon profile).preimage
    (M.toyFullRealAssociatedReaderEquiv full d).measurable

theorem section15StrongInputCell_sum_indicator (full : M.IsFull)
    (orientation : M.BondOrientationWellFormed) (d : ℕ) (epsilon : ℝ)
    (Q : Definition73RealAssociatedVariables d M → ℝ) :
    ∑ profile : M.Section15StrongTest orientation → Bool,
      (M.section15StrongInputCell full orientation d epsilon profile).indicator Q = Q := by
  funext z
  rw [Finset.sum_apply, Finset.sum_eq_single
    (M.section15StrongProfile orientation d epsilon ((M.toyFullRealAssociatedReaderEquiv full d) z))]
  · apply Set.indicator_of_mem
    rfl
  · intro profile _ different
    exact Set.indicator_of_notMem (fun member => different member.symm) Q
  · simp

end
end Boltzmann.Molecule.RawIncidence

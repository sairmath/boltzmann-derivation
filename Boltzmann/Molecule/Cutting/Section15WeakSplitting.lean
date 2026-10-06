module

public import Boltzmann.Molecule.Cutting.Section15WeakDegeneracy
public import Boltzmann.Molecule.Cutting.ToyGoodnessSplitting

/-!
# Section 15: the finite, measurable weak-degeneracy splitting

Definition 15.9 (page 184) first identifies every weak atom and adjacent
pair by inserting indicators. These are actual cells in the original
reader coordinates, with a unique cell at every point. Pullback by the
existing full-molecule reader equivalence partitions the same input Q on
its integrated carrier. Nothing is assumed about the support of Q.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- The profile determined by one original phase/time configuration. -/
def section15WeakProfile (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} (d : ℕ) (epsilon : ℝ)
    (z : Definition73AllEdgeRealAssociatedVariables d M) :
    M.Section15WeakTest orientation A → Bool :=
  fun test => decide (M.section15WeakTestHolds orientation d epsilon test z)

/-- An actual indicator cell, including empty and inconsistent profiles. -/
def section15WeakCell (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} (d : ℕ) (epsilon : ℝ)
    (profile : M.Section15WeakTest orientation A → Bool) :
    Set (Definition73AllEdgeRealAssociatedVariables d M) :=
  {z | M.section15WeakProfile orientation d epsilon z = profile}

theorem section15WeakCell_test_iff (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} {d : ℕ} {epsilon : ℝ}
    {profile : M.Section15WeakTest orientation A → Bool}
    {z : Definition73AllEdgeRealAssociatedVariables d M}
    (hz : z ∈ M.section15WeakCell orientation d epsilon profile)
    (test : M.Section15WeakTest orientation A) :
    M.section15WeakTestHolds orientation d epsilon test z ↔ profile test = true := by
  have h := congrFun hz test
  simpa only [section15WeakProfile, decide_eq_true_eq] using
    (congrArg (fun b : Bool => b = true) h).to_iff

theorem section15WeakCell_unique (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} (d : ℕ) (epsilon : ℝ)
    (z : Definition73AllEdgeRealAssociatedVariables d M) :
    ∃! profile : M.Section15WeakTest orientation A → Bool,
      z ∈ M.section15WeakCell orientation d epsilon profile :=
  ⟨M.section15WeakProfile orientation d epsilon z, rfl, fun _ h => h.symm⟩

theorem section15WeakTestHolds_measurableSet (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} (d : ℕ) (epsilon : ℝ)
    (test : M.Section15WeakTest orientation A) :
    MeasurableSet {z | M.section15WeakTestHolds orientation d epsilon test z} := by
  cases test with
  | inl pair =>
    have velocity (e : M.Edge) : Measurable
        (fun z : Definition73AllEdgeRealAssociatedVariables d M => (z.1 e).2) :=
      ((measurable_pi_apply e).comp measurable_fst).snd
    change MeasurableSet {z | _ ∧ dist _ _ ≤ _}
    exact (MeasurableSet.const _).inter
      (measurableSet_le ((velocity _).dist (velocity _)) measurable_const)
  | inr bond =>
    have time (a : M.Atom) : Measurable
        (fun z : Definition73AllEdgeRealAssociatedVariables d M => z.2 a) :=
      (measurable_pi_apply a).comp measurable_snd
    exact measurableSet_le ((time _).sub (time _)).abs measurable_const

theorem section15WeakCell_measurableSet (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} (d : ℕ) (epsilon : ℝ)
    (profile : M.Section15WeakTest orientation A → Bool) :
    MeasurableSet (M.section15WeakCell orientation d epsilon profile) := by
  have cell : M.section15WeakCell orientation d epsilon profile =
      ⋂ test, {z | M.section15WeakProfile orientation d epsilon z test = profile test} := by
    ext z
    simp only [section15WeakCell, Set.mem_ofPred_eq, Set.mem_iInter, funext_iff]
  rw [cell]
  apply MeasurableSet.iInter
  intro test
  cases h : profile test with
  | false =>
    change MeasurableSet {z | decide (M.section15WeakTestHolds orientation d epsilon test z) = false}
    convert (M.section15WeakTestHolds_measurableSet orientation d epsilon test).compl using 1
    ext z
    exact decide_eq_false_iff_not
  | true =>
    simpa [section15WeakProfile] using
      M.section15WeakTestHolds_measurableSet orientation d epsilon test

/-- The actual profile cells give an exact finite decomposition of Q. -/
theorem section15WeakCell_sum_indicator (orientation : M.BondOrientationWellFormed)
    (A : Finset M.Atom) (d : ℕ) (epsilon : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) :
    ∑ profile : M.Section15WeakTest orientation A → Bool,
      (M.section15WeakCell orientation d epsilon profile).indicator Q = Q := by
  funext z
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single (M.section15WeakProfile orientation d epsilon z)]
  · apply Set.indicator_of_mem
    rfl
  · intro profile _ hne
    exact Set.indicator_of_notMem (fun hz => hne hz.symm) Q
  · simp

/-- Every selected branch keeps its actual profile throughout its support. -/
theorem section15WeakCell_support_subset (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} (d : ℕ) (epsilon : ℝ)
    (profile : M.Section15WeakTest orientation A → Bool)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) :
    Function.support ((M.section15WeakCell orientation d epsilon profile).indicator Q) ⊆
      M.section15WeakCell orientation d epsilon profile := Set.support_indicator_subset

/-- Actual input branches on the original integrated real carrier. -/
def section15WeakInputCell (full : M.IsFull) (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} (d : ℕ) (epsilon : ℝ)
    (profile : M.Section15WeakTest orientation A → Bool) :
    Set (Definition73RealAssociatedVariables d M) :=
  (M.toyFullRealAssociatedReaderEquiv full d) ⁻¹'
    M.section15WeakCell orientation d epsilon profile

theorem section15WeakInputCell_measurableSet (full : M.IsFull)
    (orientation : M.BondOrientationWellFormed) {A : Finset M.Atom}
    (d : ℕ) (epsilon : ℝ) (profile : M.Section15WeakTest orientation A → Bool) :
    MeasurableSet (M.section15WeakInputCell full orientation d epsilon profile) :=
  (M.section15WeakCell_measurableSet orientation d epsilon profile).preimage
    (M.toyFullRealAssociatedReaderEquiv full d).measurable

/-- The same input Q is recovered, not a surrogate error function. -/
theorem section15WeakInputCell_sum_indicator (full : M.IsFull)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (d : ℕ) (epsilon : ℝ) (Q : Definition73RealAssociatedVariables d M → ℝ) :
    ∑ profile : M.Section15WeakTest orientation A → Bool,
      (M.section15WeakInputCell full orientation d epsilon profile).indicator Q = Q := by
  funext z
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single
    (M.section15WeakProfile orientation d epsilon ((M.toyFullRealAssociatedReaderEquiv full d) z))]
  · apply Set.indicator_of_mem
    rfl
  · intro profile _ hne
    exact Set.indicator_of_notMem (fun hz => hne hz.symm) Q
  · simp

end
end Boltzmann.Molecule.RawIncidence

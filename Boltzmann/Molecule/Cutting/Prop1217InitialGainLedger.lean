module

public import Boltzmann.Molecule.Cutting.InitialGainAllocation
public import Boltzmann.Molecule.Cutting.Prop1217Proof

/-!
# Original gain payments along the actual Proposition 12.17 tally

Use the existing run's linked surviving states, selected pieces and
exhaustion. Each original mark pays the unique piece containing its
original port; empty ends remain separate. The exact original scalar
factors over this same tally. No new tally, fibre bound, good count or
analytic premise is postulated.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.InitialGainAllocation

open Classical RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

variable {data : MoleculeData}

/-- The existing actual cut order prevents payment of an original gain
at two steps, using its original unique bottom port. -/
theorem q1217_payments_pairwise_disjoint (gain : InitialGainSet data)
    (wf : data.WellFormed) (run : data.incidence.proposition1217Run) :
    run.steps.Pairwise fun first second =>
      Disjoint (onAtoms gain first.2) (onAtoms gain second.2) :=
  (q1217_run_pairwise_disjoint run).imp fun apart => disjoint_onAtoms gain wf apart

/-- Every atom-bearing gain in the starting molecule is assigned to an
actual step of the SAME complete tally. -/
theorem q1217_payment_has_step (gain : InitialGainSet data)
    (tally : data.incidence.proposition1217Tally)
    (bottom : data.incidence.BottomEnd) (member : bottom ∈ onAtoms gain tally.start) :
    ∃ step ∈ tally.steps, bottom ∈ onAtoms gain step.2 := by
  obtain ⟨marked, port, owner, inside⟩ := (mem_onAtoms gain tally.start bottom).mp member
  obtain ⟨step, belongs, atStep⟩ := q1217_exists_step_of_mem tally inside
  exact ⟨step, belongs, (mem_onAtoms gain step.2 bottom).mpr ⟨marked, port, owner, atStep⟩⟩

private theorem steps_weight (gain : InitialGainSet data) (wf : data.WellFormed)
    (d : ℕ) (epsilon : ℝ) :
    ∀ (steps : List (Finset data.incidence.Atom × Finset data.incidence.Atom))
      (start : Finset data.incidence.Atom),
      (steps.IsChain fun s t => t.1 = s.1 \ s.2) →
      (∀ step ∈ steps, step.2 ⊆ step.1) →
      (∀ step ∈ steps.head?, step.1 = start) →
      weight d epsilon (onAtoms gain start) =
        (steps.map fun step => weight d epsilon (onAtoms gain step.2)).prod *
          weight d epsilon (onAtoms gain (data.incidence.proposition1217Remaining start steps)) := by
  intro steps
  induction steps with
  | nil =>
      intro start _ _ _
      simp only [List.map_nil, List.prod_nil, one_mul]
      rfl
  | cons step rest ih =>
      intro start chain sub head
      have same : step.1 = start := head step (by simp)
      have subset : step.2 ⊆ start := same ▸ sub step List.mem_cons_self
      obtain ⟨link, tail⟩ := List.isChain_cons.mp chain
      have restSub : ∀ next ∈ rest, next.2 ⊆ next.1 :=
        fun next member => sub next (List.mem_cons_of_mem _ member)
      have restHead : ∀ next ∈ rest.head?, next.1 = start \ step.2 := by
        intro next member
        rw [link next member, same]
      have remainder := ih (start \ step.2) tail restSub restHead
      rw [weight_cut gain wf d epsilon subset, remainder]
      simp only [List.map_cons, List.prod_cons, mul_assoc]
      rfl

/-- Exact factor split along the actual surviving-state chain, including
unpaid marks in its actual remainder. -/
theorem q1217_run_factor (gain : InitialGainSet data) (wf : data.WellFormed)
    (d : ℕ) (epsilon : ℝ) (run : data.incidence.proposition1217Run) :
    weight d epsilon (onAtoms gain run.start) =
      (run.steps.map fun step => weight d epsilon (onAtoms gain step.2)).prod *
        weight d epsilon (onAtoms gain run.remaining) :=
  steps_weight gain wf d epsilon run.steps run.start run.chain run.piece_subset run.head

/-- Exhaustion discharges the remainder; no mark is lost or paid twice. -/
theorem q1217_tally_factor (gain : InitialGainSet data) (wf : data.WellFormed)
    (d : ℕ) (epsilon : ℝ) (tally : data.incidence.proposition1217Tally) :
    weight d epsilon (onAtoms gain tally.start) =
      (tally.steps.map fun step => weight d epsilon (onAtoms gain step.2)).prod := by
  have factor := q1217_run_factor gain wf d epsilon tally.toproposition1217Run
  change weight d epsilon (onAtoms gain tally.start) =
    (tally.steps.map fun step => weight d epsilon (onAtoms gain step.2)).prod *
      weight d epsilon (onAtoms gain (data.incidence.proposition1217Remaining tally.start tally.steps)) at factor
  rw [tally.complete] at factor
  simpa [onAtoms, AtAtoms, weight] using factor

/-- The original whole-source gain scalar equals the product of the
separate empty-end scalar and the actual tally's piece scalars. -/
theorem q1217_whole_tally_factor (gain : InitialGainSet data) (wf : data.WellFormed)
    (d : ℕ) (epsilon : ℝ) (tally : data.incidence.proposition1217Tally)
    (whole : tally.start = Finset.univ) :
    gain.factor d epsilon = weight d epsilon (onEmpty gain) *
      (tally.steps.map fun step => weight d epsilon (onAtoms gain step.2)).prod := by
  rw [factor_eq_empty_mul_atoms gain wf d epsilon, ← whole, q1217_tally_factor gain wf]

/-- A paid actual Three/Four piece has the corrected goodness and its
literal allocated scalar supplies one gain. No arbitrary component
integral bound is used in this cutting statement. -/
theorem q1217_paid_piece_good_gain (gain : InitialGainSet data)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (tally : data.incidence.proposition1217Tally)
    (step : Finset data.incidence.Atom × Finset data.incidence.Atom)
    (shape : data.incidence.PieceIsThree step.1 step.2 ∨
      data.incidence.PieceIsFour step.1 step.2)
    (bottom : data.incidence.BottomEnd) (paid : bottom ∈ onAtoms gain step.2)
    {epsilon : ℝ} (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (_actual : step ∈ tally.steps) :
    InitialGainGoodness.Piece.IsGood gain D step.1 step.2 ∧
      weight d epsilon (onAtoms gain step.2) ≤ initialLinkFarFactor d epsilon := by
  have marked := (hasGainAt_iff_nonempty gain step.2).mpr ⟨bottom, paid⟩
  exact ⟨Or.inr ⟨shape, marked⟩, atom_good_gain gain d positive small marked⟩

end
end Boltzmann.Molecule.InitialGainAllocation

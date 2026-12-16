module

public import Boltzmann.Molecule.Cutting.Prop132UpperLoopPendingCharge

/-!
# Original P2 charged to the same complete actual upper Run

The fixed original P2 edges are pending at loop entry and exhausted at
its actual empty-upper end. Their literal completion counts telescope.
The crowded-terminal threshold and actual chargeable-label loss bound
therefore pay P2 with the same Run's Four and 33A counts.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

private theorem sum_pending_bound (source : M.proposition1217UD)
    (edges : Finset M.Atom) (steps : List (Finset M.Atom × Finset M.Atom)) {A : ℝ}
    (bound : ∀ sa ∈ steps,
      ((M.proposition132PendingTwoConnections source edges sa.1 \
        M.proposition132PendingTwoConnections source edges (sa.1 \ sa.2)).card : ℝ) ≤
          A * (M.proposition132BrokenAtCut source sa.1 sa.2 ∩
            M.proposition132ChargeableLabels source sa.1).card) :
    ((steps.map (fun sa => (M.proposition132PendingTwoConnections source edges sa.1 \
      M.proposition132PendingTwoConnections source edges (sa.1 \ sa.2)).card)).sum : ℝ) ≤
      A * ((steps.map (fun sa => (M.proposition132BrokenAtCut source sa.1 sa.2 ∩
        M.proposition132ChargeableLabels source sa.1).card)).sum : ℝ) := by
  induction steps with
  | nil => simp
  | cons sa rest ih =>
      have first := bound sa List.mem_cons_self
      have tail := ih (fun x member => bound x (List.mem_cons_of_mem _ member))
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
      exact add_le_add first tail

/-- Every original P2 edge is completed on this actual upper Run and paid
by its actual Four and 33A outputs at the original crowded threshold. -/
theorem p132_upper_loop_outside_two_bound
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {source U V : M.proposition1217UD}
    (R : M.proposition1217Run) (start : R.start = U.state) (remaining : R.remaining = V.state)
    (trace : M.proposition132UpperLoopTrace source U R.steps V)
    (sourceCanonical : M.proposition1217IsCanonicalUD hbond source)
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    (subset : U.state ⊆ source.state)
    (upper : U.upper = source.upper ∩ U.state) (lower : U.lower = source.lower ∩ U.state)
    (finalUpper : V.upper = source.upper ∩ V.state) (empty : V.upper = ∅)
    {A : ℝ} (nonnegative : 0 ≤ A)
    (terminal : ∀ e : M.Edge, M.SegmentIntact U.state e →
      ((M.proposition132LowerTwoConnections source ∩ M.segmentAtoms e).card : ℝ) < A) :
    let broken := M.proposition132CrossingLabels source \ M.proposition132IntactLabels source U.state
    let outside := M.proposition132LowerTwoConnections source \
      (M.proposition132InternalTwoConnections source broken ∪ M.proposition132BoundaryTwoConnections source broken)
    (outside.card : ℝ) ≤ 2 * A * ((R.fourCount : ℝ) + R.thirtyThreeACount) := by
  classical
  intro broken outside
  have initial := p132_outside_two_pending_at_entry source U.state
  change M.proposition132PendingTwoConnections source outside U.state = outside at initial
  have final := p132_pending_two_empty_of_intact_empty source outside
    (p132_intact_labels_empty_of_upper_empty finalUpper empty)
  have count := p132_run_pending_two_accounting source outside R
  rw [start, remaining, initial, final, Finset.card_empty, Nat.add_zero] at count
  have originalEdges : outside ⊆ M.proposition132LowerTwoConnections source := Finset.sdiff_subset
  have localBound := trace.pending_loss_bound path acyclic regular noTwo top bottom
    sourceCanonical originalEdges terminal canonical (Finset.Subset.refl _) upper lower
  have weighted := sum_pending_bound source outside R.steps localBound
  rw [count] at weighted
  have labels := p132_upper_loop_chargeable_sum_bound path acyclic regular noTwo top bottom
    R trace sourceCanonical canonical subset upper lower
  have realLabels : ((R.steps.map (fun sa =>
      (M.proposition132BrokenAtCut source sa.1 sa.2 ∩ M.proposition132ChargeableLabels source sa.1).card)).sum : ℝ) ≤
        2 * ((R.fourCount : ℝ) + R.thirtyThreeACount) := by exact_mod_cast labels
  calc
    (outside.card : ℝ) ≤ A * ((R.steps.map (fun sa =>
      (M.proposition132BrokenAtCut source sa.1 sa.2 ∩ M.proposition132ChargeableLabels source sa.1).card)).sum : ℝ) := weighted
    _ ≤ A * (2 * ((R.fourCount : ℝ) + R.thirtyThreeACount)) :=
      mul_le_mul_of_nonneg_left realLabels nonnegative
    _ = 2 * A * ((R.fourCount : ℝ) + R.thirtyThreeACount) := by ring

end Boltzmann.Molecule.RawIncidence

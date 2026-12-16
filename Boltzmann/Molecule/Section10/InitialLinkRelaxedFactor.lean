module

public import Boltzmann.Molecule.InitialLinkFactor

/-!
# The relaxed initial-link factor in Proposition 10.1

Source: equations (5.72), (10.1)--(10.2), printed pages 54 and 95--96
of the locked arXiv:2408.07818v3 paper. Only the distance threshold is
relaxed. In particular the far value remains `epsilon ^ upsilon`.
The overlapping equality case retains the established explicit convention.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10

noncomputable section

/-- The new geometric threshold in equation (10.2). -/
def initialLinkRelaxedThreshold (d : ℕ) (epsilon : ℝ) : ℝ :=
  epsilon ^ (1 - initialLinkUpsilon d)

/-- Equation (10.2), with the ORIGINAL far value from equation (5.72). -/
def initialLinkRelaxedFactor (convention : InitialLinkBoundaryConvention)
    (d : ℕ) (epsilon separation : ℝ) : ℝ :=
  if separation < initialLinkRelaxedThreshold d epsilon then 1
  else if initialLinkRelaxedThreshold d epsilon < separation then
    initialLinkFarFactor d epsilon
  else match convention with
    | .near => 1
    | .far => initialLinkFarFactor d epsilon

@[simp] theorem initialLinkRelaxedFactor_of_lt
    (convention : InitialLinkBoundaryConvention) {d : ℕ}
    {epsilon separation : ℝ}
    (near : separation < initialLinkRelaxedThreshold d epsilon) :
    initialLinkRelaxedFactor convention d epsilon separation = 1 := by
  simp [initialLinkRelaxedFactor, near]

@[simp] theorem initialLinkRelaxedFactor_of_gt
    (convention : InitialLinkBoundaryConvention) {d : ℕ}
    {epsilon separation : ℝ}
    (far : initialLinkRelaxedThreshold d epsilon < separation) :
    initialLinkRelaxedFactor convention d epsilon separation =
      initialLinkFarFactor d epsilon := by
  simp [initialLinkRelaxedFactor, far, not_lt_of_ge far.le]

@[simp] theorem initialLinkRelaxedFactor_boundary_near (d : ℕ) (epsilon : ℝ) :
    initialLinkRelaxedFactor .near d epsilon (initialLinkRelaxedThreshold d epsilon) =
      1 := by
  simp [initialLinkRelaxedFactor]

@[simp] theorem initialLinkRelaxedFactor_boundary_far (d : ℕ) (epsilon : ℝ) :
    initialLinkRelaxedFactor .far d epsilon (initialLinkRelaxedThreshold d epsilon) =
      initialLinkFarFactor d epsilon := by
  simp [initialLinkRelaxedFactor]

/-- Away from threshold equality the selected value is independent of the
boundary convention. No equality with both printed values is asserted. -/
theorem initialLinkRelaxedFactor_boundary_independent
    (first second : InitialLinkBoundaryConvention) {d : ℕ}
    {epsilon separation : ℝ}
    (away : separation ≠ initialLinkRelaxedThreshold d epsilon) :
    initialLinkRelaxedFactor first d epsilon separation =
      initialLinkRelaxedFactor second d epsilon separation := by
  rcases lt_or_gt_of_ne away with near | far
  · rw [initialLinkRelaxedFactor_of_lt first near,
      initialLinkRelaxedFactor_of_lt second near]
  · rw [initialLinkRelaxedFactor_of_gt first far,
      initialLinkRelaxedFactor_of_gt second far]

theorem initialLinkRelaxedFactor_pos
    (convention : InitialLinkBoundaryConvention) {d : ℕ}
    {epsilon separation : ℝ} (positive : 0 < epsilon) :
    0 < initialLinkRelaxedFactor convention d epsilon separation := by
  unfold initialLinkRelaxedFactor
  split_ifs
  · exact zero_lt_one
  · exact initialLinkFarFactor_pos positive
  · cases convention <;> simp [initialLinkFarFactor_pos positive]

/-- The lower bound is uniform in the equality convention. This is the
bound needed on replacement edges between consecutive close components. -/
theorem initialLinkFarFactor_le_relaxed
    (convention : InitialLinkBoundaryConvention) {d : ℕ}
    {epsilon separation : ℝ} (nonnegative : 0 ≤ epsilon)
    (small : epsilon ≤ 1) :
    initialLinkFarFactor d epsilon ≤
      initialLinkRelaxedFactor convention d epsilon separation := by
  have farBound : initialLinkFarFactor d epsilon ≤ 1 :=
    Real.rpow_le_one nonnegative small (initialLinkUpsilon_pos d).le
  unfold initialLinkRelaxedFactor
  split_ifs
  · exact farBound
  · exact le_rfl
  · cases convention <;> simp [farBound]

theorem initialLinkRelaxedFactor_le_one
    (convention : InitialLinkBoundaryConvention) {d : ℕ}
    {epsilon separation : ℝ} (nonnegative : 0 ≤ epsilon)
    (small : epsilon ≤ 1) :
    initialLinkRelaxedFactor convention d epsilon separation ≤ 1 := by
  have farBound : initialLinkFarFactor d epsilon ≤ 1 :=
    Real.rpow_le_one nonnegative small (initialLinkUpsilon_pos d).le
  unfold initialLinkRelaxedFactor
  split_ifs
  · exact le_rfl
  · exact farBound
  · cases convention <;> simp [farBound]

/-- Relaxing the threshold increases a single factor when the old threshold
is strictly below the new one. This includes both boundary choices. -/
theorem initialLinkDistanceFactor_le_relaxed
    (oldBoundary newBoundary : InitialLinkBoundaryConvention) {d : ℕ}
    {epsilon separation : ℝ} (nonnegative : 0 ≤ epsilon)
    (small : epsilon ≤ 1)
    (gap : epsilon < initialLinkRelaxedThreshold d epsilon) :
    initialLinkDistanceFactor oldBoundary d epsilon separation ≤
      initialLinkRelaxedFactor newBoundary d epsilon separation := by
  by_cases near : separation ≤ epsilon
  · rw [initialLinkRelaxedFactor_of_lt newBoundary (near.trans_lt gap)]
    rcases initialLinkDistanceFactor_satisfies_printed_relation
      oldBoundary d epsilon separation with old | old
    · exact old.2.le
    · rw [old.2]
      exact Real.rpow_le_one nonnegative small (initialLinkUpsilon_pos d).le
  · rw [initialLinkDistanceFactor_of_gt oldBoundary (lt_of_not_ge near)]
    exact initialLinkFarFactor_le_relaxed newBoundary nonnegative small

end

end Boltzmann.Molecule.Section10

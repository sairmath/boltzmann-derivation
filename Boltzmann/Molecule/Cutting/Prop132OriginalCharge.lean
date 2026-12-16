module

public import Boltzmann.Molecule.Cutting.Prop132OutsideTwoCharge
public import Boltzmann.Molecule.Cutting.Prop132PreprocessingLabels

/-!
# Original equation (13.3) on the actual 2CONNUP execution

The original crowded L1, its actual cleanup and the complete original
upper loop are linked by their literal states. M1, P1 and P2 charges then
refer to the same original graph and the same Run. The exception count
is the actual crowded-cut length plus actual upper Four outputs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Equation (13.3), with the original crowded L1 and actual exception
count, derived from the chronological execution rather than supplied as
an output premise. -/
theorem p132_original_upper_equation133
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {source U V : M.proposition1217UD}
    (sourceCanonical : M.proposition1217IsCanonicalUD hbond source)
    {A : ℝ} (threshold : 2 ≤ A)
    {actions : List (M.Edge × M.Atom)} {W : Finset M.Atom}
    (crowded : M.proposition132CrowdedTrace (M.proposition132LowerTwoConnections source)
      A source.state actions W)
    {cuts : List M.Atom} (cleanup : M.Section15MaintrDegreeTwoRun W W cuts U.state)
    (R : M.proposition1217Run) (start : R.start = U.state) (remaining : R.remaining = V.state)
    (trace : M.proposition132UpperLoopTrace source U R.steps V)
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    (subset : U.state ⊆ source.state)
    (upper : U.upper = source.upper ∩ U.state) (lower : U.lower = source.lower ∩ U.state)
    (finalUpper : V.upper = source.upper ∩ V.state) (empty : V.upper = ∅)
    (terminal : ∀ e : M.Edge, M.SegmentIntact U.state e →
      ((M.proposition132LowerTwoConnections source ∩ M.segmentAtoms e).card : ℝ) < A) :
    let L1 := M.proposition1218StageThreeUpperCrossingSegments source (actions.map Prod.snd).toFinset
    let P1 := M.proposition132BoundaryTwoConnections source L1
    let P2 := M.proposition132LowerTwoConnections source \ (M.proposition132InternalTwoConnections source L1 ∪ P1)
    (1 / 2 : ℝ) * max ((P1.card : ℝ) - L1.card)
        (max ((M.proposition132LowerOneConnections source).card : ℝ) (A⁻¹ * (P2.card : ℝ))) -
      ((actions.length : ℝ) + R.fourCount) ≤ (R.thirtyThreeACount : ℝ) := by
  classical
  intro L1 P1 P2
  have actualLabels := p132_preprocessing_broken_labels_eq path acyclic regular noTwo top bottom
    (proposition1218StageOneInvariant_of_canonical sourceCanonical) crowded cleanup
  have pair := p132_upper_loop_one_boundary_bounds path acyclic regular noTwo top bottom R start remaining
    trace sourceCanonical canonical subset upper lower finalUpper empty
  have positive : 0 < A := by linarith
  have outside := p132_upper_loop_outside_two_bound path acyclic regular noTwo top bottom R start remaining
    trace sourceCanonical canonical subset upper lower finalUpper empty positive.le terminal
  change _ ∧ _ at pair
  change (_ : ℝ) ≤ _ at outside
  rw [← actualLabels] at pair outside
  have oneBound : ((M.proposition132LowerOneConnections source).card : ℝ) ≤
      2 * ((R.fourCount : ℝ) + R.thirtyThreeACount) + L1.card := by exact_mod_cast pair.1
  have boundaryBound : (P1.card : ℝ) ≤
      2 * ((R.fourCount : ℝ) + R.thirtyThreeACount) + L1.card := by exact_mod_cast pair.2
  have labelData := p132_crowded_selected_broken_labels path noTwo top sourceCanonical.1.2.2.2.2 threshold crowded
  have labelBound : (L1.card : ℝ) ≤ 2 * (actions.length : ℝ) := by
    have two := labelData.2.2
    rw [labelData.1] at two
    exact_mod_cast two
  have outsideBound : A⁻¹ * (P2.card : ℝ) ≤ 2 * ((R.fourCount : ℝ) + R.thirtyThreeACount) := by
    have divided : (P2.card : ℝ) / A ≤ 2 * ((R.fourCount : ℝ) + R.thirtyThreeACount) :=
      (div_le_iff₀ positive).mpr (by nlinarith [outside])
    simpa only [div_eq_mul_inv, mul_comm] using divided
  have maximum : max ((P1.card : ℝ) - L1.card)
      (max ((M.proposition132LowerOneConnections source).card : ℝ) (A⁻¹ * (P2.card : ℝ))) ≤
        2 * ((R.thirtyThreeACount : ℝ) + ((actions.length : ℝ) + R.fourCount)) := by
    apply max_le
    · linarith [Nat.cast_nonneg (α := ℝ) actions.length]
    · apply max_le
      · linarith
      · linarith [Nat.cast_nonneg (α := ℝ) actions.length]
  linarith

end Boltzmann.Molecule.RawIncidence

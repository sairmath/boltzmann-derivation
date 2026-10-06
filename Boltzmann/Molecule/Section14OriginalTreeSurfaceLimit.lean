module

public import Boltzmann.Molecule.Section14OriginalTreeSurfacePositions

/-!
# Proposition 14.4: the original zero-radius input product

The proved finite-tree diameter bound gives the zero-radius limit at every
original bottom end. The original input product converges assuming only
spatial continuity of its factors; all velocities are unchanged exactly.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical MeasureTheory
open scoped ENNReal BigOperators Topology
noncomputable section

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)
  (allDescendants : M.data.incidence.descendantsOf
    (M.section14RootAtom uniqueRoot connected hasAtom) = Finset.univ)
  (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
  (schedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)
  (presentations : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)

variable {d : ℕ}

local notation "B" => (M.section14RootBoundary uniqueRoot connected hasAtom)
local notation "Lines" => Definition73LinePhaseConfiguration d M.data.incidence
local notation "Parameters" => ℝ × (HardSphere.CollisionNormal d × Velocity d)

/-- Every original bottom phase of the surface expression tends to its
literal zero-radius value, using the proved diameter displacement bound. -/
theorem section14OriginalTreeSurfaceRealization_bottom_limit
    (count : ℕ) (bound : count ≤ M.data.incidence.atomCount) (base : Lines)
    (parameters : Fin count → Parameters) (edge : (B).data.incidence.BottomEnd) :
    Filter.Tendsto (fun epsilon : ℝ =>
      ((M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations epsilon count bound base parameters).1.2.1 edge))
      (nhds 0)
      (nhds ((M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations 0 count bound base parameters).1.2.1 edge)) := by
  let bottom := fun epsilon : ℝ => (M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations epsilon count bound base parameters).1.2.1 edge
  have positionBound (epsilon : ℝ) : ‖(bottom epsilon).1 - (bottom 0).1‖ ≤ (count : ℝ) * |epsilon| := by
    have near : ∀ line, ‖(base line).1 - (base line).1‖ ≤ (0 : ℝ) := by intro line; simp
    simpa only [sub_zero, zero_add] using
      (M.section14OriginalTreeSurfaceRealization_position_bound uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations epsilon 0 count bound base base (fun _ => rfl) 0 near parameters).2.1 edge
  have scale : Filter.Tendsto (fun epsilon : ℝ => (count : ℝ) * |epsilon|) (nhds 0) (nhds 0) := by
    have continuous : Continuous (fun epsilon : ℝ => (count : ℝ) * |epsilon|) := by fun_prop
    simpa only [abs_zero, mul_zero] using continuous.tendsto (0 : ℝ)
  have position : Filter.Tendsto (fun epsilon : ℝ => (bottom epsilon).1) (nhds 0) (nhds (bottom 0).1) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) positionBound scale)
  have velocityEq : (fun epsilon : ℝ => (bottom epsilon).2) = fun _ : ℝ => (bottom 0).2 := by
    funext epsilon
    exact (M.section14OriginalTreeSurfaceRealization_velocity_clock_flux uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations epsilon 0 count bound base base (fun _ => rfl) parameters).2.1 edge
  have velocity : Filter.Tendsto (fun epsilon : ℝ => (bottom epsilon).2) (nhds 0) (nhds (bottom 0).2) := by
    rw [velocityEq]
    exact tendsto_const_nhds
  exact position.prodMk_nhds velocity

/-- For the original individual inputs, spatial continuity alone suffices
for the surface product to tend to its zero-radius value: every velocity
is identical at all diameters. No velocity continuity is imposed. -/
theorem section14OriginalTreeSurfaceRealization_inputProduct_limit
    (count : ℕ) (bound : count ≤ M.data.incidence.atomCount) (base : Lines)
    (parameters : Fin count → Parameters)
    (h : (B).data.incidence.BottomEnd → PhasePoint d → ℝ)
    (spatial : ∀ edge velocity, Continuous (fun position : Position d => h edge (position, velocity))) :
    Filter.Tendsto (fun epsilon : ℝ =>
      ∏ edge, ENNReal.ofReal |h edge ((M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations epsilon count bound base parameters).1.2.1 edge)|)
      (nhds 0)
      (nhds (∏ edge, ENNReal.ofReal |h edge ((M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations 0 count bound base parameters).1.2.1 edge)|)) := by
  have realProduct : Filter.Tendsto (fun epsilon : ℝ =>
      ∏ edge, |h edge ((M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations epsilon count bound base parameters).1.2.1 edge)|)
      (nhds 0)
      (nhds (∏ edge, |h edge ((M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations 0 count bound base parameters).1.2.1 edge)|)) := by
    apply tendsto_finsetProd
    intro edge _
    let bottom := fun epsilon : ℝ => (M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations epsilon count bound base parameters).1.2.1 edge
    have pointwise (epsilon : ℝ) : h edge (bottom epsilon) = h edge ((bottom epsilon).1, (bottom 0).2) := by
      apply congrArg (h edge)
      exact Prod.ext rfl ((M.section14OriginalTreeSurfaceRealization_velocity_clock_flux uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations epsilon 0 count bound base base (fun _ => rfl) parameters).2.1 edge)
    have limit := (spatial edge (bottom 0).2).continuousAt.tendsto.comp
      ((continuous_fst.tendsto _).comp (M.section14OriginalTreeSurfaceRealization_bottom_limit uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations count bound base parameters edge))
    have same : (fun epsilon : ℝ => |h edge (bottom epsilon)|) =
        fun epsilon : ℝ => |h edge ((bottom epsilon).1, (bottom 0).2)| := funext (fun epsilon => congrArg abs (pointwise epsilon))
    rw [same]
    exact limit.abs
  simpa only [ENNReal.ofReal_prod_of_nonneg (fun _ _ => abs_nonneg _)] using ENNReal.tendsto_ofReal realProduct

end
end Boltzmann.Molecule.LabeledMolecule

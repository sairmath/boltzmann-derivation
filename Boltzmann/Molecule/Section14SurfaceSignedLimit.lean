module

public import Boltzmann.Molecule.Section14ZeroTreeInputSource
public import Boltzmann.Molecule.Section14OriginalTreeSurfaceLimit

/-! # Equations (14.18) and (14.22): the literal signed surface source tends to its zero-radius source -/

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
local notation "B" => M.section14RootBoundary uniqueRoot connected hasAtom
local notation "Parameters" => ℝ × (HardSphere.CollisionNormal d × Velocity d)

/-- The literal original signed surface expression at diameter epsilon,
retaining the entire original D_t and all original bottom inputs. This
only names the integrand of the existing surface formula. -/
def section14TreeSurfaceInputSource (epsilon : ℝ) (tau : PositiveLayerWidth) (time : ℝ)
    (h : (B).data.incidence.BottomEnd → PhasePoint d → ℝ) (rootPhase : PhasePoint d)
    (parameters : Fin M.data.incidence.atomCount → Parameters) : ℝ :=
  let realized := M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations epsilon M.data.incidence.atomCount le_rfl (fun _ => rootPhase) parameters
  let clocks := section14SignedAngularAtomTimes schedule (fun index => (parameters index).1)
  realized.2.toReal * (if clocks ∈ definition73RealAssociatedTimeDomain (B).data.layers tau ∧
    ∀ atom, clocks atom < time then ∏ edge, h edge (realized.1.2.1 edge) else 0)

/-- At zero diameter this is exactly the existing original (14.18) source. -/
theorem section14TreeSurfaceInputSource_zero (tau : PositiveLayerWidth) (time : ℝ)
    (h : (B).data.incidence.BottomEnd → PhasePoint d → ℝ) (rootPhase : PhasePoint d) :
    M.section14TreeSurfaceInputSource uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations 0 tau time h rootPhase =
    M.section14ZeroTreeInputSource uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations tau time h rootPhase := rfl

/-- Spatial continuity of the inputs yields pointwise convergence of the
actual signed whole surface source at every root and angular tuple. The
velocities, total flux and complete clock-domain indicator are unchanged. -/
theorem section14TreeSurfaceInputSource_limit (tau : PositiveLayerWidth) (time : ℝ)
    (h : (B).data.incidence.BottomEnd → PhasePoint d → ℝ)
    (spatial : ∀ edge velocity, Continuous (fun position : Position d => h edge (position, velocity)))
    (rootPhase : PhasePoint d) (parameters : Fin M.data.incidence.atomCount → Parameters) :
    Filter.Tendsto (fun epsilon : ℝ => M.section14TreeSurfaceInputSource uniqueRoot connected hasAtom
      allDescendants rhoZero schedule presentations epsilon tau time h rootPhase parameters)
      (nhds 0) (nhds (M.section14ZeroTreeInputSource uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations tau time h rootPhase parameters)) := by
  let realized := fun epsilon : ℝ => M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom
    allDescendants rhoZero schedule presentations epsilon M.data.incidence.atomCount le_rfl (fun _ => rootPhase) parameters
  have same (epsilon : ℝ) := M.section14OriginalTreeSurfaceRealization_velocity_clock_flux uniqueRoot connected hasAtom
    allDescendants rhoZero schedule presentations epsilon 0 M.data.incidence.atomCount le_rfl
      (fun _ => rootPhase) (fun _ => rootPhase) (fun _ => rfl) parameters
  have productLimit : Filter.Tendsto (fun epsilon : ℝ => ∏ edge, h edge ((realized epsilon).1.2.1 edge))
      (nhds 0) (nhds (∏ edge, h edge ((realized 0).1.2.1 edge))) := by
    apply tendsto_finsetProd
    intro edge _
    have position := (continuous_fst.tendsto _).comp
      (M.section14OriginalTreeSurfaceRealization_bottom_limit uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations M.data.incidence.atomCount le_rfl (fun _ => rootPhase) parameters edge)
    have equal : (fun epsilon : ℝ => h edge ((realized epsilon).1.2.1 edge)) =
        fun epsilon : ℝ => h edge (((realized epsilon).1.2.1 edge).1, ((realized 0).1.2.1 edge).2) := by
      funext epsilon
      exact congrArg (h edge) (Prod.ext rfl ((same epsilon).2.1 edge))
    rw [equal]
    exact (spatial edge ((realized 0).1.2.1 edge).2).continuousAt.tendsto.comp position
  let clocks := section14SignedAngularAtomTimes schedule (fun index => (parameters index).1)
  by_cases inside : clocks ∈ definition73RealAssociatedTimeDomain (B).data.layers tau ∧ ∀ atom, clocks atom < time
  · have equal : (fun epsilon : ℝ => M.section14TreeSurfaceInputSource uniqueRoot connected hasAtom
        allDescendants rhoZero schedule presentations epsilon tau time h rootPhase parameters) =
        fun epsilon : ℝ => (realized 0).2.toReal * ∏ edge, h edge ((realized epsilon).1.2.1 edge) := by
      funext epsilon
      change (realized epsilon).2.toReal * (if _ then _ else 0) = _
      rw [ite_eq_left inside]
      exact congrArg (fun flux : ℝ≥0∞ => flux.toReal * ∏ edge, h edge ((realized epsilon).1.2.1 edge))
        (same epsilon).2.2.2
    rw [equal]
    change Filter.Tendsto _ _ (nhds ((realized 0).2.toReal * (if _ then _ else 0)))
    rw [ite_eq_left inside]
    exact tendsto_const_nhds.mul productLimit
  · have equal : (fun epsilon : ℝ => M.section14TreeSurfaceInputSource uniqueRoot connected hasAtom
        allDescendants rhoZero schedule presentations epsilon tau time h rootPhase parameters) = fun _ => 0 := by
      funext epsilon
      change (realized epsilon).2.toReal * (if _ then _ else 0) = _
      rw [ite_eq_right inside, mul_zero]
    rw [equal]
    change Filter.Tendsto _ _ (nhds ((realized 0).2.toReal * (if _ then _ else 0)))
    rw [ite_eq_right inside, mul_zero]
    exact tendsto_const_nhds

end
end Boltzmann.Molecule.LabeledMolecule

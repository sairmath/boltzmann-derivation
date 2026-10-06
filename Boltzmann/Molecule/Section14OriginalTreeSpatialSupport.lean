module

public import Boltzmann.Molecule.Section14RetainedSpatialSupport
public import Boltzmann.Molecule.Section14OriginalTreeCoordinates

/-!
# Section 14: original root spatial support from the original whole D

The actual root-boundary convention supplies its literal fixed top.
Original one-layer membership in D supplies the clock bound, including
all original parent constraints. The retained source then transfers the
input root-bottom localization and velocity cutoff to the transported
root phase for EVERY supplied root input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

open Classical MeasureTheory RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)

local notation "B" => (M.section14RootBoundary uniqueRoot connected hasAtom)

/-- Actual original clock, velocity and bottom-support restrictions force
zero retained mass outside the derived transported root ball. The root
reader and all regular contacts are produced by the existing source. -/
theorem section14_originalTree_retained_zero_outside_spatial_ball {d : ℕ}
    (schedule : (B).data.incidence.Definition73AtomLinearization)
    (presentations : (B).data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (he : 0 < epsilon) (z : PhasePoint d)
    (tau : PositiveLayerWidth) (layer : ℕ)
    (singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).1 = layer)
    {R : ℝ} (nonnegativeR : 0 ≤ R) (query spatialRadius : ℝ) (center : Position d)
    (Q : Definition73AllEdgeRealAssociatedVariables d (B).data.incidence → ℝ≥0∞)
    (supported : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain (B).data.layers tau ∧
      (∀ edge, ‖(state.1 edge).2‖ ≤ R) ∧
      ‖(state.1 ((B).wellFormed.lineEndWellFormed.bottomEndOf (M.section14RootLine uniqueRoot)).1).1 - center‖ ≤ spatialRadius)
    (outside : (2 * (((layer : ℝ) + 1) * (tau.1 : ℝ)) * M.data.incidence.atomCount + |query|) * R + spatialRadius <
      ‖(Kinetic.freeTransport query z).1 - center‖) :
    (∫⁻ state, Q state ∂retainedFixedTopKernel schedule (B).wellFormed.linePathWellFormed presentations epsilon (fun _ => z)) = 0 := by
  let path := (B).wellFormed.linePathWellFormed
  let rootLine := M.section14RootLine uniqueRoot
  let rootTop := path.lineEnds.topEndOf rootLine
  have fixed : rootTop.1 ∈ (B).data.incidence.fixedEndEdges :=
    ((B).data.incidence.mem_fixedEndEdges _).mpr
      ((M.section14RootBoundary_fixed_iff uniqueRoot connected hasAtom rootTop.1).mpr
        (M.section14RootBoundary_root_top uniqueRoot connected hasAtom))
  let root : FixedTopEdge (B).data.incidence := ⟨rootTop, fixed⟩
  have lineRead : (B).data.incidence.lineOfEdge root.1.1 = rootLine := path.lineEnds.lineOfEdge_topEndOf rootLine
  apply section14_retained_integral_zero_outside_spatial_ball schedule path presentations he (fun _ => z) root
    (T := ((layer : ℝ) + 1) * (tau.1 : ℝ)) (by positivity) nonnegativeR query spatialRadius center Q ?_ outside
  intro state nonzero
  obtain ⟨domain, velocities, bottom⟩ := supported state nonzero
  refine ⟨?_, velocities, ?_⟩
  · intro atom
    have clock := domain.1 atom
    change (((M.data.layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ) < state.2 atom ∧
      state.2 atom < ((M.data.layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ) at clock
    rw [singleLayer atom] at clock
    apply abs_le.mpr
    have positive : 0 < (tau.1 : ℝ) := tau.2
    have nonnegative : (0 : ℝ) ≤ layer := Nat.cast_nonneg layer
    constructor <;> nlinarith [clock.1, clock.2]
  · exact (congrArg (fun line : (B).data.incidence.Line =>
      ‖(state.1 (path.lineEnds.bottomEndOf line).1).1 - center‖) lineRead).le.trans bottom

end

end Boltzmann.Molecule.LabeledMolecule

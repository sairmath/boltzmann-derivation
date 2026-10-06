module

public import Boltzmann.Molecule.Definition73IntermediateAnchorKernel
public import Boltzmann.Molecule.Definition73EveryEdgeGrowingFrontier

/-!
# Disintegration at any literal original edge phase

Every original edge is already proved to occur as the genuine frontier
of its own line at a combinatorially selected bounded count. That selection
is made BEFORE any phase/time state, using only the original molecule,
schedule and presentations. The genuine intermediate anchored kernel then
gives a full joint disintegration of the existing regular raw measure at
that original edge. Neither an edge marginal nor a source equality is assumed.

All original phases, bottom labels and times remain in the raw output.
The supplied edge includes atom-free lines and terminal edges. The kernel
construction retains arbitrary radius/dimension, and its joint source law
uses the same positive radius/dimension needed for contact reversal.

This is one-edge disintegration, not independence of several selected edges,
not a normalized conditional probability, not an arbitrary originally-fixed
fiber formula, and not the global free/fixed cut identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalEdgeAnchor

open Classical MeasureTheory ProbabilityTheory IntermediateAnchorKernel
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- A bounded count chosen from the original combinatorial frontier theorem,
independently of every associated phase/time state. -/
def originalEdgeFrontierCount
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (edge : M.Edge) : ℕ :=
  Classical.choose
    (schedule.definition73ScheduledFrontierEdges_exists_originalEdge hpath presentations edge)

theorem originalEdgeFrontierCount_le
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (edge : M.Edge) :
    originalEdgeFrontierCount schedule hpath presentations edge ≤ M.atomCount :=
  Classical.choose (Classical.choose_spec
    (schedule.definition73ScheduledFrontierEdges_exists_originalEdge hpath presentations edge))

/-- The selected frontier is the literal original edge on its own line,
not a renamed edge or a phase equality assumed on support. -/
theorem originalEdgeFrontierCount_spec
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (edge : M.Edge) :
    schedule.definition73ScheduledFrontierEdges hpath presentations
      (originalEdgeFrontierCount schedule hpath presentations edge)
      (originalEdgeFrontierCount_le schedule hpath presentations edge)
      (M.lineOfEdge edge) = edge :=
  Classical.choose_spec (Classical.choose_spec
    (schedule.definition73ScheduledFrontierEdges_exists_originalEdge hpath presentations edge))

/-- Constructed raw-state fiber at a supplied phase of a literal original
edge, via that edge's actual frontier and native spectator-volume block. -/
def originalEdgeAnchoredRawKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (edge : M.Edge) :
    Kernel (PhasePoint d) (Definition73AllEdgeRealAssociatedVariables d M) :=
  anchoredRawKernel schedule hpath presentations epsilon
    (originalEdgeFrontierCount schedule hpath presentations edge)
    (originalEdgeFrontierCount_le schedule hpath presentations edge)
    (M.lineOfEdge edge)

theorem isSFiniteKernel_originalEdgeAnchoredRawKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (edge : M.Edge) :
    IsSFiniteKernel (originalEdgeAnchoredRawKernel (d := d)
      schedule hpath presentations epsilon edge) :=
  isSFiniteKernel_anchoredRawKernel schedule hpath presentations epsilon _ _ _

/-- Full joint identity for the EXISTING regular raw measure and ANY
original edge phase, retaining the entire original raw state. -/
theorem regularJointMeasure_originalEdge_joint
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) (edge : M.Edge) :
    (schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon).map
      (fun state : Definition73AllEdgeRealAssociatedVariables d M => (state.1 edge, state)) =
      (volume : Measure (PhasePoint d)) ⊗ₘ
        originalEdgeAnchoredRawKernel schedule hpath presentations epsilon edge := by
  have actual := regularJointMeasure_anchor_joint_eq_anchoredRawKernel
    schedule hpath presentations hd he
    (originalEdgeFrontierCount schedule hpath presentations edge)
    (originalEdgeFrontierCount_le schedule hpath presentations edge)
    (M.lineOfEdge edge)
  rw [originalEdgeFrontierCount_spec] at actual
  exact actual

/-- The SAME arbitrary joint test of an original edge phase and every raw
coordinate has the genuine unnormalized one-edge fiber formula. -/
theorem lintegral_regularJointMeasure_originalEdge
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) (edge : M.Edge)
    {Q : PhasePoint d × Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ state, Q (state.1 edge, state)
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ phase : PhasePoint d, ∫⁻ state, Q (phase, state)
        ∂originalEdgeAnchoredRawKernel schedule hpath presentations epsilon edge phase := by
  have actual := lintegral_regularJointMeasure_eq_anchoredRawKernel
    schedule hpath presentations hd he
    (originalEdgeFrontierCount schedule hpath presentations edge)
    (originalEdgeFrontierCount_le schedule hpath presentations edge)
    (M.lineOfEdge edge) hQ
  rw [originalEdgeFrontierCount_spec] at actual
  exact actual

end

end Boltzmann.Molecule.OriginalEdgeAnchor

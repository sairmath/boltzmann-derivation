module

public import Boltzmann.Molecule.Section14FirstLayerIntegral

/-!
# Signed and absolute Q_M normalization at the physical root phase

At the physical observation phase z, the original single-layer root phase
is transported back by ell*tau. The proved retained clock change turns it
into the first-layer phase transported back by tau, exactly as in (14.2).
The same identity holds for |Q_M|, needed by the subleading estimate.
These are actual retained integrals; prescribed physical IN is separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory RetainedFixedTopDisintegration
noncomputable section

/-- Taking the absolute value of the original complete-domain Q_M is
exactly replacement of every original input factor by its absolute value. -/
theorem MoleculeData.section14InputQ_abs {d : ℕ} (data : MoleculeData)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    |data.section14InputQ tau g state| = data.section14InputQ tau (fun phase => |g phase|) state := by
  unfold section14InputQ
  split_ifs
  · exact Finset.abs_prod _ _
  · exact abs_zero

/-- The actual signed retained integral at the original physical root
reduces to the first-layer integral at freeTransport(-tau,z). No fixed-root
exceptional set or source identity premise is introduced. -/
theorem LabeledMolecule.section14FirstLayer_retainedRootIntegral (M : LabeledMolecule)
    (noLinks : M.data.incidence.linkCount = 0)
    (singleLayer : M.data.layers.bounds.ellLo = M.data.layers.bounds.ellHi)
    (schedule : M.data.incidence.Definition73AtomLinearization)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (root : PhasePoint d) :
    (∫ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
        (M.section14FirstLayer noLinks).data.section14InputQ tau g state
          ∂retainedFixedTopKernel schedule M.wellFormed.linePathWellFormed presentations epsilon
            (fun _ => Kinetic.freeTransport (-(tau.val : ℝ)) root)) =
      ∫ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
        M.data.section14InputQ tau g state
          ∂retainedFixedTopKernel schedule M.wellFormed.linePathWellFormed presentations epsilon
            (fun _ => Kinetic.freeTransport (-((M.data.layers.bounds.ellLo : ℝ) * (tau.val : ℝ))) root) := by
  have shifted : (fun _ : FixedTopEdge M.data.incidence => Kinetic.freeTransport
        (((M.data.layers.bounds.ellLo : ℝ) - 1) * (tau.val : ℝ))
          (Kinetic.freeTransport (-((M.data.layers.bounds.ellLo : ℝ) * (tau.val : ℝ))) root)) =
      (fun _ : FixedTopEdge M.data.incidence => Kinetic.freeTransport (-(tau.val : ℝ)) root) := by
    funext edge
    rw [← Kinetic.freeTransport_add]
    congr 1
    ring
  have actual := M.section14FirstLayer_retainedInputIntegral noLinks singleLayer schedule presentations
    epsilon tau g (fun _ => Kinetic.freeTransport (-((M.data.layers.bounds.ellLo : ℝ) * (tau.val : ℝ))) root)
  rw [shifted] at actual
  exact actual

/-- The absolute retained input required in the subleading part of (14.2)
has the identical every-root layer normalization. -/
theorem LabeledMolecule.section14FirstLayer_retainedAbsoluteRootIntegral (M : LabeledMolecule)
    (noLinks : M.data.incidence.linkCount = 0)
    (singleLayer : M.data.layers.bounds.ellLo = M.data.layers.bounds.ellHi)
    (schedule : M.data.incidence.Definition73AtomLinearization)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (root : PhasePoint d) :
    (∫ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
        |(M.section14FirstLayer noLinks).data.section14InputQ tau g state|
          ∂retainedFixedTopKernel schedule M.wellFormed.linePathWellFormed presentations epsilon
            (fun _ => Kinetic.freeTransport (-(tau.val : ℝ)) root)) =
      ∫ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
        |M.data.section14InputQ tau g state|
          ∂retainedFixedTopKernel schedule M.wellFormed.linePathWellFormed presentations epsilon
            (fun _ => Kinetic.freeTransport (-((M.data.layers.bounds.ellLo : ℝ) * (tau.val : ℝ))) root) := by
  simpa only [MoleculeData.section14InputQ_abs] using
    M.section14FirstLayer_retainedRootIntegral noLinks singleLayer schedule presentations epsilon tau
      (fun phase => |g phase|) root

end
end Boltzmann.Molecule

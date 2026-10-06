module

public import Boltzmann.Molecule.Section14RetainedClockSource
public import Boltzmann.Molecule.Section14FirstLayerNormalization
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The actual retained integral after the first-layer change in (14.2)

Combine the proved every-fixed-top source transport with the actual Q_M
and strict-domain normalization. The existing retained signed integral of
the original single-layer molecule equals the integral of the constructed
first-layer molecule at the correctly transported fixed phase. This is
the paper's layer-reduction step, not the separate prescribed-IN identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

open Classical MeasureTheory RetainedFixedTopDisintegration

noncomputable section

/-- The actual signed retained Q_M integral reduces to the first layer
at every supplied fixed top tuple, with the explicit phase shear and no
Jacobian or multiplicity factor. The original scalar prefactor and overlap
sign are unchanged because all incidence and atom kinds are retained. -/
theorem section14FirstLayer_retainedInputIntegral (M : LabeledMolecule)
    (noLinks : M.data.incidence.linkCount = 0)
    (singleLayer : M.data.layers.bounds.ellLo = M.data.layers.bounds.ellHi)
    (schedule : M.data.incidence.Definition73AtomLinearization)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (fixed : FixedTopPhase d M.data.incidence) :
    (∫ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
        (M.section14FirstLayer noLinks).data.section14InputQ tau g state
          ∂retainedFixedTopKernel schedule M.wellFormed.linePathWellFormed presentations epsilon
            (fun edge => Kinetic.freeTransport
              (((M.data.layers.bounds.ellLo : ℝ) - 1) * (tau.val : ℝ)) (fixed edge))) =
      ∫ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
        M.data.section14InputQ tau g state
          ∂retainedFixedTopKernel schedule M.wellFormed.linePathWellFormed presentations epsilon fixed := by
  let origin : ℝ := ((M.data.layers.bounds.ellLo : ℝ) - 1) * (tau.val : ℝ)
  let shifted : FixedTopPhase d M.data.incidence :=
    fun edge => Kinetic.freeTransport origin (fixed edge)
  have fixedBack : (fun edge => Kinetic.freeTransport (-origin) (shifted edge)) = fixed := by
    funext edge
    dsimp only [shifted]
    rw [← Kinetic.freeTransport_add, neg_add_cancel, Kinetic.freeTransport_zero]
  have source := section14_retainedFixedTopKernel_clockOrigin schedule
    M.wellFormed.linePathWellFormed presentations epsilon origin shifted
  rw [fixedBack] at source
  have inputs (state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence) :
      (M.section14FirstLayer noLinks).data.section14InputQ tau g state =
        M.data.section14InputQ tau g (definition73AllEdgeClockOriginMeasurableEquiv origin state) := by
    have actual := M.section14FirstLayer_inputQ noLinks singleLayer tau g
      (definition73AllEdgeClockOriginMeasurableEquiv origin state)
    simpa only [origin, MeasurableEquiv.symm_apply_apply] using actual
  calc
    _ = ∫ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
        M.data.section14InputQ tau g (definition73AllEdgeClockOriginMeasurableEquiv origin state)
          ∂retainedFixedTopKernel schedule M.wellFormed.linePathWellFormed presentations epsilon shifted :=
      integral_congr_ae (Filter.Eventually.of_forall inputs)
    _ = _ := by rw [← integral_map_equiv, source]

end
end Boltzmann.Molecule.LabeledMolecule

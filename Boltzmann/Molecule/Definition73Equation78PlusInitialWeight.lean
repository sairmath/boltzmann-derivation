module

public import Boltzmann.Molecule.Definition73Equation78PlusInput
public import Boltzmann.Molecule.Definition73RegularClockCoordinates

/-!
# The approved plus bottom weight recovers the original input at layer one

The original regular, error and truncation families start at layer one.
There the existing clock chart is the identity, and the already proved
plus-phase/line reindexing identifies the entire weight with the original
absoluteAssociatedInputQ. The exact initial-link factor is retained.
No claim of initial-link invariance for a nonzero origin is made.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory
open scoped NNReal
noncomputable section

variable {d : ℕ} {data : MoleculeData}
  {wellFormed : data.WellFormed} {epsilon : ℝ}

/-- At the original lowest layer, all bottom factors equal the existing
absolute input via the genuine bottom-end/line and label equivalences. -/
theorem definition73Equation78PlusBottomWeight_eq_absoluteAssociatedInputQ
    (lowest : data.layers.bounds.ellLo = 1)
    (positive : 0 < epsilon)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence) :
    definition73Equation78PlusBottomWeight (lowest.symm.le) labels tau fA initialLinks bottom =
      absoluteAssociatedInputQ (lowest.symm.le) labels tau fA initialLinks
        (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
          wellFormed.lineEndWellFormed labels d bottom) := by
  rw [absoluteAssociatedInputQ_eq_initialLink_mul_product_abs positive]
  unfold definition73Equation78PlusBottomWeight
  congr 1
  rw [← wellFormed.lineEndWellFormed.lineEquivBottomEnd.prod_comp]
  apply Fintype.prod_congr
  intro line
  rw [definition73LineEquivBottomEnd_apply,
    definition73BottomEndStartTime_bottomEndOf (lowest.symm.le)
      wellFormed.lineEndWellFormed tau line]
  unfold associatedInputShiftedPhase
  rw [definition73BottomEndToNormalizedConfigurationMeasurableEquiv_apply,
    Definition73ProofCompatiblePlusCertificate.spatialShiftDuration_eq_startTime
      ⟨lowest⟩ (lowest.symm.le) tau line]
  rfl

/-- The physical clock chart at the original first layer is exactly the
identity, so the WHOLE plus weight equals the original absolute input. -/
theorem definition73Equation78Plus_initialWeight_eq_absoluteAssociatedInputQ
    (lowest : data.layers.bounds.ellLo = 1)
    (positive : 0 < epsilon)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (initial : Boltzmann.Configuration d data.incidence.lineCount) :
    definition73Equation78PlusBottomWeight (lowest.symm.le) labels tau fA initialLinks
      (definition73BottomClockOriginMeasurableEquiv
        (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))
        ((definition73BottomEndToNormalizedConfigurationMeasurableEquiv
          wellFormed.lineEndWellFormed labels d).symm initial)) =
      absoluteAssociatedInputQ (lowest.symm.le) labels tau fA initialLinks initial := by
  have origin : ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ) = 0 := by
    rw [lowest]
    norm_num
  have clock (bottom : Definition73BottomEndPhaseConfiguration d data.incidence) :
      definition73BottomClockOriginMeasurableEquiv 0 bottom = bottom := by
    funext edge
    change Boltzmann.Kinetic.freeTransport (-0) (bottom edge) = bottom edge
    rw [neg_zero, Boltzmann.Kinetic.freeTransport_zero]
  rw [origin, clock,
    definition73Equation78PlusBottomWeight_eq_absoluteAssociatedInputQ lowest positive,
    MeasurableEquiv.apply_symm_apply]

end
end Boltzmann.Molecule

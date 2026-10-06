module

public import Boltzmann.Molecule.Section14ZeroOrderPhysicalIntegral

/-!
# The zero-order term on the original source's external root labels

Read the proved physical integral through the unchanged realization
interface used by (3.16). The original one-based singleton root label and
the original layer index are retained in the free term of (14.6).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open scoped NNReal

variable {parameters : MoleculeData.Definition320TParameters} {M : LabeledMolecule}
  (exactT : MoleculeData.ExactIsTRepresentative parameters M)
  (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
  (atoms : M.data.incidence.atomCount = 0)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  {tau : PositiveLayerWidth} {fA : ApproximateOneParticleDensity d}
  (realization : AssociatedIntegralRealization d epsilon tau fA M)
  (rootLabels : M.labels.rootLabelSet M.data.layers = {1})

include exactT rhoZero atoms hd positive

/-- The original source realization's signed zero-order summand equals
the previous-layer density at the inverse one-layer free phase. -/
theorem section14_zeroOrder_signedSourceTerm (phase : PhasePoint d) :
    realization.signed rootLabels (singletonOneConfiguration phase) =
      fA (((parameters.ell - 1 : ℕ) : ℝ≥0) * tau.val)
        (Kinetic.freeTransport (-(tau.val : ℝ)) phase) := by
  exact (section14_zeroOrder_physicalIntegral exactT rhoZero atoms realization hd positive phase).trans
    (by rw [exactT.1])

/-- The original source realization's unsigned zero-order summand is
the absolute value of exactly the same free input. -/
theorem section14_zeroOrder_absoluteSourceTerm (phase : PhasePoint d) :
    realization.absolute rootLabels (singletonOneConfiguration phase) =
      |fA (((parameters.ell - 1 : ℕ) : ℝ≥0) * tau.val)
        (Kinetic.freeTransport (-(tau.val : ℝ)) phase)| := by
  exact (section14_zeroOrder_absolutePhysicalIntegral exactT rhoZero atoms realization hd positive phase).trans
    (by rw [exactT.1])

end Boltzmann.Molecule

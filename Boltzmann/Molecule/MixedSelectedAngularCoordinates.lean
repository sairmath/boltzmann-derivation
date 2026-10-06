module

public import Boltzmann.Molecule.ActualMixedSelectedSpine
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Finite angular coordinates for the actual mixed selected spine

Only the existing independent selected-angle carrier is reindexed. Selected
C/O steps prepend one coordinate; kept steps leave the remaining chart alone.
The dependent current-state native kernels are not reordered or modified.
The empty carrier is the existing PUnit Dirac law, not an angular mass factor.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedSelectedAngularCoordinates

open Classical MeasureTheory
open ActualProfileCutTree ActualMixedSelectedSpine ActualNormalThreeAngularChart
open scoped ENNReal

noncomputable section

private instance sigmaFinite_angularMeasure (d : ℕ) : SigmaFinite (angularMeasure d) := by
  unfold angularMeasure
  infer_instance

/-- A head-first finite chart for the SAME independent selected C/O angles.
No positivity, nonempty selection, or inhabited collision sphere is required. -/
def angularCoordinates {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (selection : Selection tree) (d : ℕ) :
    Angles selection d ≃ᵐ (Fin (selectedCount selection) → AngularVariables d) :=
  match selection with
  | .leaf _ _ =>
      MeasurableEquiv.ofUniqueOfUnique PUnit (Fin 0 → AngularVariables d)
  | .normalKeep _ _ _ next => angularCoordinates next d
  | .normalSelect _ _ _ next =>
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (AngularVariables d))
        (angularCoordinates next d)).trans
        (MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (selectedCount next + 1) => AngularVariables d) 0).symm
  | .sameSideTwo _ _ _ _ next => angularCoordinates next d
  | .mixedTwo _ _ _ _ _ _ _ _ _ next => angularCoordinates next d
  | .collisionKeep _ _ _ _ _ next => angularCoordinates next d
  | .collisionSelect _ _ _ _ _ next =>
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (AngularVariables d))
        (angularCoordinates next d)).trans
        (MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (selectedCount next + 1) => AngularVariables d) 0).symm

/-- The actual recursive selected-angle law becomes the finite product of
the original unnormalized angular measures, with scalar one. -/
theorem measurePreserving_angularCoordinates
    {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (selection : Selection tree) (d : ℕ) :
    MeasurePreserving (angularCoordinates selection d)
      (selectedAngleMeasure selection d)
      (Measure.pi (fun _ : Fin (selectedCount selection) => angularMeasure d)) := by
  induction selection with
  | leaf data wf =>
      change MeasurePreserving
        (MeasurableEquiv.ofUniqueOfUnique PUnit (Fin 0 → AngularVariables d))
        (Measure.dirac PUnit.unit)
        (Measure.pi (fun _ : Fin 0 => angularMeasure d))
      refine ⟨MeasurableEquiv.measurable _, ?_⟩
      rw [Measure.map_dirac' (MeasurableEquiv.measurable _)]
      exact (Measure.pi_of_empty _ _).symm
  | normalKeep _ _ _ next ih => exact ih
  | normalSelect _ _ _ next ih =>
      exact ((measurePreserving_piFinSuccAbove
        (fun _ : Fin (selectedCount next + 1) => angularMeasure d) 0).symm).comp
          ((MeasurePreserving.id (angularMeasure d)).prod ih)
  | sameSideTwo _ _ _ _ next ih => exact ih
  | mixedTwo _ _ _ _ _ _ _ _ _ next ih => exact ih
  | collisionKeep _ _ _ _ _ next ih => exact ih
  | collisionSelect _ _ _ _ _ next ih =>
      exact ((measurePreserving_piFinSuccAbove
        (fun _ : Fin (selectedCount next + 1) => angularMeasure d) 0).symm).comp
          ((MeasurePreserving.id (angularMeasure d)).prod ih)

/-- Literal pushforward identity for the existing selected-angle measure. -/
theorem map_angularCoordinates
    {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (selection : Selection tree) (d : ℕ) :
    Measure.map (angularCoordinates selection d) (selectedAngleMeasure selection d) =
      Measure.pi (fun _ : Fin (selectedCount selection) => angularMeasure d) :=
  (measurePreserving_angularCoordinates selection d).map_eq

/-- Reindex the SAME complete integrand, leaving every current-state kept
kernel inside that integrand unchanged. A measurable equivalence needs no
extra measurability hypothesis on the nonnegative test. -/
theorem lintegral_selectedAngleMeasure_eq_pi
    {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (selection : Selection tree) (d : ℕ) (F : Angles selection d → ℝ≥0∞) :
    (∫⁻ theta, F theta ∂selectedAngleMeasure selection d) =
      ∫⁻ coordinates, F ((angularCoordinates selection d).symm coordinates)
        ∂Measure.pi (fun _ : Fin (selectedCount selection) => angularMeasure d) :=
  (measurePreserving_angularCoordinates selection d).symm.lintegral_map_equiv F

end

end Boltzmann.Molecule.MixedSelectedAngularCoordinates

module

public import Boltzmann.Molecule.ActualTerminalNamedAngularSource
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Actual named angular tuples with normals outermost

Regroup the independent finite angular product on the SAME actual selected
terminal names into normals, signed clocks and partner velocities. Existing
Pi/product measurable equivalences and their measure-preserving laws supply
the exact unnormalized measure identity, including empty selections.

Only independent angular coordinates are regrouped. No current-state kept
kernel is permuted, no sphere marginal is forgotten or normalized, and no
support, velocity-image or product-volume estimate is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNamedAngularProduct

open Classical MeasureTheory
open ActualProfileCutTree ActualMixedSelectedSpine ActualMixedSelectedTerminalMap
open ActualNormalThreeAngularChart
open scoped ENNReal

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}

/-- Split the actual named tuple into the SAME normals, clocks and partner
velocities. The index is not replaced by a cardinality-chosen finite type. -/
def namedAngularProduct (selection : Selection tree) (d : ℕ) :
    (↥(selectedTerminalComponents selection) → AngularVariables d) ≃ᵐ
      (↥(selectedTerminalComponents selection) → HardSphere.CollisionNormal d) ×
        ((↥(selectedTerminalComponents selection) → ℝ) ×
          (↥(selectedTerminalComponents selection) → Velocity d)) := by
  let I := ↥(selectedTerminalComponents selection)
  let T := I → ℝ
  let N := I → HardSphere.CollisionNormal d
  let V := I → Velocity d
  exact (MeasurableEquiv.arrowProdEquivProdArrow
      ℝ (HardSphere.CollisionNormal d × Velocity d) I).trans
    (((MeasurableEquiv.refl T).prodCongr
      (MeasurableEquiv.arrowProdEquivProdArrow
        (HardSphere.CollisionNormal d) (Velocity d) I)).trans
      ((MeasurableEquiv.prodAssoc : (T × N) × V ≃ᵐ T × (N × V)).symm.trans
        (((MeasurableEquiv.prodComm : T × N ≃ᵐ N × T).prodCongr
          (MeasurableEquiv.refl V)).trans
            (MeasurableEquiv.prodAssoc : (N × T) × V ≃ᵐ N × (T × V)))))

theorem namedAngularProduct_apply (selection : Selection tree) (d : ℕ)
    (named : ↥(selectedTerminalComponents selection) → AngularVariables d) :
    namedAngularProduct selection d named =
      (fun terminal => (named terminal).2.1,
        (fun terminal => (named terminal).1, fun terminal => (named terminal).2.2)) := rfl

/-- Recombination reads all three supplied coordinates at the identical
actual terminal, including every original signed clock. -/
theorem namedAngularProduct_symm_apply (selection : Selection tree) (d : ℕ)
    (omega : ↥(selectedTerminalComponents selection) → HardSphere.CollisionNormal d)
    (time : ↥(selectedTerminalComponents selection) → ℝ)
    (velocity : ↥(selectedTerminalComponents selection) → Velocity d)
    (terminal : ↥(selectedTerminalComponents selection)) :
    (namedAngularProduct selection d).symm (omega, (time, velocity)) terminal =
      (time terminal, (omega terminal, velocity terminal)) := rfl

/-- Exact unnormalized finite-product transport; no positive-dimension,
nonempty-selection or inhabited-sphere premise is needed. -/
theorem measurePreserving_namedAngularProduct (selection : Selection tree) (d : ℕ) :
    MeasurePreserving (namedAngularProduct selection d)
      (Measure.pi (fun _ : ↥(selectedTerminalComponents selection) => angularMeasure d))
      ((Measure.pi (fun _ : ↥(selectedTerminalComponents selection) =>
          HardSphere.collisionSphereMeasure d)).prod
        ((Measure.pi (fun _ : ↥(selectedTerminalComponents selection) =>
            (volume : Measure ℝ))).prod
          (Measure.pi (fun _ : ↥(selectedTerminalComponents selection) =>
            (volume : Measure (Velocity d)))))) := by
  let I := ↥(selectedTerminalComponents selection)
  let T := I → ℝ
  let N := I → HardSphere.CollisionNormal d
  let V := I → Velocity d
  let timeMeasure : Measure T := Measure.pi (fun _ : I => (volume : Measure ℝ))
  let normalMeasure : Measure N :=
    Measure.pi (fun _ : I => HardSphere.collisionSphereMeasure d)
  let velocityMeasure : Measure V :=
    Measure.pi (fun _ : I => (volume : Measure (Velocity d)))
  letI : SigmaFinite ((HardSphere.collisionSphereMeasure d).prod
      (volume : Measure (Velocity d))) := by infer_instance
  letI : ∀ _ : I, SigmaFinite ((HardSphere.collisionSphereMeasure d).prod
      (volume : Measure (Velocity d))) := fun _ => inferInstance
  letI : SigmaFinite timeMeasure := by dsimp only [timeMeasure]; infer_instance
  letI : SigmaFinite normalMeasure := by dsimp only [normalMeasure]; infer_instance
  letI : SigmaFinite velocityMeasure := by dsimp only [velocityMeasure]; infer_instance
  have splitTime := measurePreserving_arrowProdEquivProdArrow
    ℝ (HardSphere.CollisionNormal d × Velocity d) I
    (fun _ : I => (volume : Measure ℝ))
    (fun _ : I => (HardSphere.collisionSphereMeasure d).prod
      (volume : Measure (Velocity d)))
  have splitNormal := (MeasurePreserving.id timeMeasure).prod
    (measurePreserving_arrowProdEquivProdArrow
      (HardSphere.CollisionNormal d) (Velocity d) I
      (fun _ : I => HardSphere.collisionSphereMeasure d)
      (fun _ : I => (volume : Measure (Velocity d))))
  have unassociate := MeasurePreserving.symm
    (MeasurableEquiv.prodAssoc : (T × N) × V ≃ᵐ T × (N × V))
    (measurePreserving_prodAssoc timeMeasure normalMeasure velocityMeasure)
  have swap := (Measure.measurePreserving_swap
    (μ := timeMeasure) (ν := normalMeasure)).prod
      (MeasurePreserving.id velocityMeasure)
  have associate := measurePreserving_prodAssoc normalMeasure timeMeasure velocityMeasure
  have result := associate.comp (swap.comp (unassociate.comp (splitNormal.comp splitTime)))
  refine result.congr (namedAngularProduct selection d).measurable ?_
  exact Filter.Eventually.of_forall (fun _ => rfl)

theorem map_namedAngularProduct (selection : Selection tree) (d : ℕ) :
    Measure.map (namedAngularProduct selection d)
      (Measure.pi (fun _ : ↥(selectedTerminalComponents selection) => angularMeasure d)) =
      (Measure.pi (fun _ : ↥(selectedTerminalComponents selection) =>
        HardSphere.collisionSphereMeasure d)).prod
        ((Measure.pi (fun _ : ↥(selectedTerminalComponents selection) =>
            (volume : Measure ℝ))).prod
          (Measure.pi (fun _ : ↥(selectedTerminalComponents selection) =>
            (volume : Measure (Velocity d))))) :=
  (measurePreserving_namedAngularProduct selection d).map_eq

/-- Tonelli on the exact finite named product: normals first, then all
clocks, then all partner velocities. F remains the complete integrand. -/
theorem lintegral_namedAngularProduct (selection : Selection tree) (d : ℕ)
    (F : (↥(selectedTerminalComponents selection) → AngularVariables d) → ℝ≥0∞)
    (hF : Measurable F) :
    (∫⁻ named, F named
      ∂Measure.pi (fun _ : ↥(selectedTerminalComponents selection) => angularMeasure d)) =
      ∫⁻ omega, ∫⁻ time, ∫⁻ velocity,
        F (fun terminal => (time terminal, (omega terminal, velocity terminal)))
          ∂Measure.pi (fun _ : ↥(selectedTerminalComponents selection) =>
            (volume : Measure (Velocity d)))
          ∂Measure.pi (fun _ : ↥(selectedTerminalComponents selection) =>
            (volume : Measure ℝ))
          ∂Measure.pi (fun _ : ↥(selectedTerminalComponents selection) =>
            HardSphere.collisionSphereMeasure d) := by
  rw [(measurePreserving_namedAngularProduct selection d).symm.lintegral_map_equiv F]
  rw [lintegral_prod (fun z => F ((namedAngularProduct selection d).symm z))
    (hF.comp (namedAngularProduct selection d).symm.measurable).aemeasurable]
  apply lintegral_congr
  intro omega
  rw [lintegral_prod (fun z => F ((namedAngularProduct selection d).symm (omega, z)))
    ((hF.comp (namedAngularProduct selection d).symm.measurable).comp
      (measurable_const.prodMk measurable_id)).aemeasurable]
  rfl

end

end Boltzmann.Molecule.ActualNamedAngularProduct

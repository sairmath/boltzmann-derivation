module

public import Boltzmann.Molecule.JointEventResidualTransport
public import Boltzmann.Molecule.WeightedResidualEventComposition
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# One exact event substitution in a finite dependent native product

The reverse-schedule coordinate substitutions of Proposition 7.5 and
Proposition 8.14 retain every other block as a parameter. The native
finite-Pi subtype chart, followed by singleton collapse, places precisely
the chosen original coordinate last. Its measure-preserving property and the
proved joint-event Tonelli lemma lift each exact section law to that SAME
finite product, weight and actual image event.

The coordinate carriers may differ with the original index. An empty
parameter product is retained when there is only one coordinate. Section
laws and joint image measurability are explicit inputs to this analytic
implication, not asserted actual causal laws. No Jacobian is recomputed,
no product-event assumption is made, and no global source law is claimed.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.PiCoordinateEventTransport

open MeasureTheory Set
open WeightedResidualEventComposition JointEventResidualTransport
open scoped ENNReal

noncomputable section

private theorem map_conjugate_restrict_withDensity
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (mu : Measure X) (nu : Measure Y) (chart : X ≃ᵐ Y)
    (preserving : MeasurePreserving chart mu nu)
    (step : Y → Y) (event : Set X) (weight : Y → ℝ≥0∞)
    (hStep : Measurable step) (hWeight : Measurable weight)
    (law : Measure.map step ((nu.restrict (chart '' event)).withDensity weight) =
      nu.restrict (step '' (chart '' event))) :
    Measure.map (fun x => chart.symm (step (chart x)))
        ((mu.restrict event).withDensity (fun x => weight (chart x))) =
      mu.restrict ((fun x => chart.symm (step (chart x))) '' event) := by
  have forward : Measure.map chart
      ((mu.restrict event).withDensity (fun x => weight (chart x))) =
        (nu.restrict (chart '' event)).withDensity weight := by
    simpa only [MeasurableEquiv.apply_symm_apply] using
      (map_equiv_restrict_withDensity mu nu chart preserving event
        (fun x => weight (chart x)) (hWeight.comp chart.measurable))
  have backward : Measure.map chart.symm (nu.restrict (step '' (chart '' event))) =
      mu.restrict (chart.symm '' (step '' (chart '' event))) := by
    have identity := chart.symm.restrict_map nu (chart.symm '' (step '' (chart '' event)))
    rw [chart.symm.injective.preimage_image,
      (MeasurePreserving.symm chart preserving).map_eq] at identity
    exact identity.symm
  calc
    _ = Measure.map chart.symm (Measure.map step (Measure.map chart
        ((mu.restrict event).withDensity (fun x => weight (chart x))))) := by
      rw [Measure.map_map hStep chart.measurable,
        Measure.map_map chart.symm.measurable (hStep.comp chart.measurable)]
      rfl
    _ = Measure.map chart.symm (nu.restrict (step '' (chart '' event))) := by
      rw [forward, law]
    _ = mu.restrict (chart.symm '' (step '' (chart '' event))) := backward
    _ = _ := by simp only [Set.image_image]

/-- Split off precisely the given original index. The parameter coordinates
retain their original indices, not a cardinality-only replacement carrier. -/
def coordinateMeasurableEquiv
    {n : ℕ} (E : Fin n → Type*) [∀ j, MeasurableSpace (E j)] (i : Fin n) :
    (∀ j, E j) ≃ᵐ ((∀ j : {j : Fin n // j ≠ i}, E j.val) × E i) := by
  letI : Unique {j : Fin n // ¬j ≠ i} :=
    { default := ⟨i, fun different => different rfl⟩
      uniq := fun j => Subtype.ext (not_not.mp j.property) }
  exact (MeasurableEquiv.piEquivPiSubtypeProd E (fun j => j ≠ i)).trans
    ((MeasurableEquiv.refl (∀ j : {j : Fin n // j ≠ i}, E j.val)).prodCongr
      (MeasurableEquiv.piUnique (fun j : {j : Fin n // ¬j ≠ i} => E j.val)))

/-- Every other coordinate and the chosen coordinate are literal readers
of the original dependent tuple. -/
theorem coordinateMeasurableEquiv_apply
    {n : ℕ} (E : Fin n → Type*) [∀ j, MeasurableSpace (E j)] (i : Fin n)
    (coordinates : ∀ j, E j) :
    coordinateMeasurableEquiv E i coordinates =
      ((fun j : {j : Fin n // j ≠ i} => coordinates j.val), coordinates i) := by
  rfl

/-- Native finite-Pi transport at one literal index. The other coordinates
are untouched parameters, so even coupled event sections retain their exact
parameter-dependent images and the SAME joint weight. -/
theorem map_pi_coordinate_restrict_withDensity_of_sections
    {n : ℕ} (E : Fin n → Type*) [∀ j, MeasurableSpace (E j)]
    (mu : ∀ j, Measure (E j)) [∀ j, SigmaFinite (mu j)] (i : Fin n) :
    let chart := coordinateMeasurableEquiv E i
    ∀ (phi : (∀ j : {j : Fin n // j ≠ i}, E j.val) → E i → E i)
      (weight : (∀ j : {j : Fin n // j ≠ i}, E j.val) × E i → ℝ≥0∞)
      (event : Set (∀ j, E j)),
      Measurable (fun pair : (∀ j : {j : Fin n // j ≠ i}, E j.val) × E i =>
        phi pair.1 pair.2) →
      MeasurableSet event → Measurable weight →
      MeasurableSet ((fun pair : (∀ j : {j : Fin n // j ≠ i}, E j.val) × E i =>
        (pair.1, phi pair.1 pair.2)) '' (chart '' event)) →
      (∀ parameter : ∀ j : {j : Fin n // j ≠ i}, E j.val,
        Measure.map (phi parameter)
            (((mu i).restrict {value : E i | (parameter, value) ∈ chart '' event}).withDensity
              (fun value => weight (parameter, value))) =
          (mu i).restrict (phi parameter ''
            {value : E i | (parameter, value) ∈ chart '' event})) →
      Measure.map (fun coordinates =>
          chart.symm ((chart coordinates).1, phi (chart coordinates).1 (chart coordinates).2))
        (((Measure.pi mu).restrict event).withDensity (fun coordinates => weight (chart coordinates))) =
      (Measure.pi mu).restrict ((fun coordinates =>
        chart.symm ((chart coordinates).1, phi (chart coordinates).1 (chart coordinates).2)) '' event) := by
  dsimp only
  intro phi weight event hPhi hEvent hWeight hImage sectionLaw
  let chart := coordinateMeasurableEquiv E i
  let parameterMeasure : Measure (∀ j : {j : Fin n // j ≠ i}, E j.val) :=
    Measure.pi (fun j : {j : Fin n // j ≠ i} => mu j.val)
  let step := fun pair : (∀ j : {j : Fin n // j ≠ i}, E j.val) × E i =>
    (pair.1, phi pair.1 pair.2)
  have preserving : MeasurePreserving chart (Measure.pi mu)
      (parameterMeasure.prod (mu i)) := by
    letI : Unique {j : Fin n // ¬j ≠ i} :=
      { default := ⟨i, fun different => different rfl⟩
        uniq := fun j => Subtype.ext (not_not.mp j.property) }
    have singleton : MeasurePreserving
        (MeasurableEquiv.piUnique (fun j : {j : Fin n // ¬j ≠ i} => E j.val))
        (Measure.pi (fun j : {j : Fin n // ¬j ≠ i} => mu j.val)) (mu i) :=
      measurePreserving_piUnique (fun j : {j : Fin n // ¬j ≠ i} => mu j.val)
    exact ((MeasurePreserving.id parameterMeasure).prod singleton).comp
      (measurePreserving_piEquivPiSubtypeProd mu (fun j => j ≠ i))
  have pairLaw : Measure.map step
      (((parameterMeasure.prod (mu i)).restrict (chart '' event)).withDensity weight) =
        (parameterMeasure.prod (mu i)).restrict (step '' (chart '' event)) :=
    map_joint_restrict_withDensity_of_section parameterMeasure (mu i) (mu i)
      phi (chart '' event) weight hPhi (chart.measurableSet_image.mpr hEvent)
        hWeight hImage sectionLaw
  exact map_conjugate_restrict_withDensity (Measure.pi mu)
    (parameterMeasure.prod (mu i)) chart preserving step event weight
      (measurable_fst.prodMk hPhi) hWeight pairLaw

end

end Boltzmann.Molecule.PiCoordinateEventTransport

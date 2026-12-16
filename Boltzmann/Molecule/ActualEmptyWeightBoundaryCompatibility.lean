module

public import Boltzmann.Molecule.Definition91ActualEmptyEndAmbientMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Boundary convention independence for the actual empty-source weight


Locked Proposition9.2(3), (9.18)--(9.19), printed77--78, with the
empty-source identity (9.8). The two printed clauses overlap exactly on
the positive-radius position sphere. Its original phase volume is zero.
The actual empty source equals the original ambient volume, so assigning
either weight to that boundary gives the SAME weighted observable almost
everywhere, the same integrability, and the same normalized integral.

No regularity or boundedness of Q is needed for this equality. No
positive-dimension restriction is added: the radius is nonzero even in
dimension zero. This is exclusively the genuine empty-edge source, not
an ambient null-set restriction to a singular collision source. The
epsilon normalization and the original star/time coordinates are kept.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualEmptyWeightBoundaryCompatibility

open Classical MeasureTheory

noncomputable section

attribute [local instance 900] Fintype.ofFinite

/-- Either boundary convention in (9.18) gives the same actual empty-source
weighted observable, integrability and normalized signed integral. -/
theorem ae_eq_integrable_iff_and_integral_eq
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (edge : M.Edge) (only : ∀ other : M.Edge, other = edge)
    (empty : M.edgeForm edge = .emptyEnd) (zero : M.atomCount = 0)
    {epsilon : ℝ} (he : 0 < epsilon) (upsilon : ℝ) (center : Position d)
    (Q : Definition73RealAssociatedVariables d M → ℝ) :
    let full := ActualEmptyEndSource.isFull edge only empty
    let source := schedule.definition73FullRegularAssociatedMeasure
      full hpath presentations epsilon
    let star : Definition73StarEdge M :=
      ⟨edge, (M.mem_starEdges edge).mpr (Or.inr (Or.inr empty))⟩
    let nearClosed := fun input : Definition73RealAssociatedVariables d M =>
      (if ‖(input.1 star).1 - center‖ ≤ epsilon ^ (1 - upsilon)
        then 1 else epsilon ^ upsilon) * Q input
    let nearOpen := fun input : Definition73RealAssociatedVariables d M =>
      (if ‖(input.1 star).1 - center‖ < epsilon ^ (1 - upsilon)
        then 1 else epsilon ^ upsilon) * Q input
    nearClosed =ᵐ[source] nearOpen ∧
      (Integrable nearClosed source ↔ Integrable nearOpen source) ∧
      schedule.definition73FullRegularAssociatedIntegral full hpath presentations epsilon nearClosed =
        schedule.definition73FullRegularAssociatedIntegral full hpath presentations epsilon nearOpen := by
  let full := ActualEmptyEndSource.isFull edge only empty
  let source := schedule.definition73FullRegularAssociatedMeasure
    (d := d) full hpath presentations epsilon
  let star : Definition73StarEdge M :=
    ⟨edge, (M.mem_starEdges edge).mpr (Or.inr (Or.inr empty))⟩
  let radius := epsilon ^ (1 - upsilon)
  have radiusPositive : 0 < radius := Real.rpow_pos_of_pos he _
  have positionOutside : ∀ᵐ position : Position d ∂volume,
      ‖position - center‖ ≠ radius := by
    have outside := measure_eq_zero_iff_ae_notMem.mp
      (Measure.addHaar_sphere_of_ne_zero (volume : Measure (Position d)) center radiusPositive.ne')
    simpa only [Metric.mem_sphere, dist_eq_norm] using outside
  have phaseOutside : ∀ᵐ phase : PhasePoint d ∂volume,
      ‖phase.1 - center‖ ≠ radius :=
    Measure.quasiMeasurePreserving_fst.ae positionOutside
  have configurationOutside : ∀ᵐ phases : Definition73StarPhaseConfiguration d M ∂volume,
      ‖(phases star).1 - center‖ ≠ radius :=
    (Measure.quasiMeasurePreserving_eval
      (fun _ : Definition73StarEdge M => (volume : Measure (PhasePoint d))) star).ae phaseOutside
  have ambientOutside : ∀ᵐ input ∂definition73RealAssociatedLebesgueVolume d M,
      ‖(input.1 star).1 - center‖ ≠ radius :=
    Measure.quasiMeasurePreserving_fst.ae configurationOutside
  have sourceEq : source = definition73RealAssociatedLebesgueVolume d M :=
    ActualEmptyEndAmbientMeasure.fullRegularAssociatedMeasure_eq_ambient
      schedule hpath presentations edge only empty zero epsilon
  have sourceOutside : ∀ᵐ input ∂source, ‖(input.1 star).1 - center‖ ≠ radius := by
    rw [sourceEq]
    exact ambientOutside
  dsimp only
  have weights :
      (fun input : Definition73RealAssociatedVariables d M =>
        (if ‖(input.1 star).1 - center‖ ≤ radius then 1 else epsilon ^ upsilon) * Q input) =ᵐ[source]
      (fun input : Definition73RealAssociatedVariables d M =>
        (if ‖(input.1 star).1 - center‖ < radius then 1 else epsilon ^ upsilon) * Q input) := by
    filter_upwards [sourceOutside] with input outside
    simp only [le_iff_lt_or_eq, or_iff_left outside]
  refine ⟨weights, integrable_congr weights, ?_⟩
  change definition73AssociatedEpsilonFactor d M epsilon * (∫ input, _ ∂source) =
    definition73AssociatedEpsilonFactor d M epsilon * (∫ input, _ ∂source)
  exact congrArg (fun value => definition73AssociatedEpsilonFactor d M epsilon * value)
    (integral_congr_ae weights)

end

end Boltzmann.Molecule.ActualEmptyWeightBoundaryCompatibility

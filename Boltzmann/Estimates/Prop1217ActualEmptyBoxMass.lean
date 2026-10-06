module

public import Boltzmann.Estimates.Prop1217ActualPairEmptySameQ
public import Boltzmann.Molecule.ActualEmptyComponentGeometry
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Original normalized phase-box mass of an actual empty component

The whole44 same-Q spectator consumer needs a finite outer majorant on
each literal empty phase coordinate. The canonical singleton empty
restriction supplies the actual unique retained edge and its empty form.
Here those geometric facts, together with source well-formedness, produce
zero atoms and the exact canonical actual-source map to the original
bottom seed. No zero-atom, source-law, mass or finite-mass conclusion is
assumed.

The box keeps the actual edge label and both original phase radii. Its
normalized mass retains the full inverse epsilon power and the two
ordinary closed-ball volumes. This is a mass interface for the outer
norm majorant, not an own-norm estimate, joint-L1 result or gain bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualEmptyBoxMass

open Classical MeasureTheory Boltzmann.Molecule
open ActualNativeFreeSpine ActualPairEmptySameQ
open scoped ENNReal

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

/-- The phase box reads the actual retained edge, keeping every real clock. -/
def phaseBoxStateSet (data : MoleculeData) (d : ℕ)
    (edge : data.incidence.Edge) (center : Position d)
    (positionRadius velocityRadius : ℝ) :
    Set (Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
  (fun state => state.1 edge) ⁻¹'
    (Metric.closedBall center positionRadius ×ˢ
      Metric.closedBall (0 : Velocity d) velocityRadius)

theorem measurableSet_phaseBoxStateSet (data : MoleculeData) (d : ℕ)
    (edge : data.incidence.Edge) (center : Position d)
    (positionRadius velocityRadius : ℝ) :
    MeasurableSet (phaseBoxStateSet data d edge center positionRadius velocityRadius) :=
  (measurableSet_closedBall.prod measurableSet_closedBall).preimage
    ((measurable_pi_apply edge).comp measurable_fst)

private theorem atomCount_eq_zero_of_only_empty_edge
    (data : MoleculeData) (wf : data.WellFormed) (edge : data.incidence.Edge)
    (only : ∀ other : data.incidence.Edge, other = edge)
    (empty : data.incidence.edgeForm edge = .emptyEnd) :
    data.incidence.atomCount = 0 := by
  have noAtoms : IsEmpty data.incidence.Atom := by
    refine ⟨fun atom => ?_⟩
    let pair := data.incidence.bottomPortPair wf.atomsHaveTwoBottomPorts atom
    have incident := RawIncidence.edgeAtAtomOnBottom_portEdge pair.first_mem
    exact (data.incidence.edgeForm_ne_emptyEnd_of_edgeAtAtomOnSide
      wf.linePathWellFormed.emptyEndArity incident)
      ((congrArg data.incidence.edgeForm
        (only (data.incidence.portEdge pair.first))).trans empty)
  have cardinal : Fintype.card data.incidence.Atom = 0 :=
    Fintype.card_eq_zero_iff.mpr noAtoms
  have exactCount : Fintype.card data.incidence.Atom = data.incidence.atomCount :=
    (Fintype.card_congr Identity.equivFin).trans (Fintype.card_fin _)
  exact exactCount.symm.trans cardinal

/-- Exact normalized canonical actual-source mass of the original phase box.
The only geometric inputs are the actual unique edge and its empty form. -/
theorem normalized_actualSource_phase_box_mass
    (data : MoleculeData) (wf : data.WellFormed) (edge : data.incidence.Edge)
    (only : ∀ other : data.incidence.Edge, other = edge)
    (empty : data.incidence.edgeForm edge = .emptyEnd)
    (d : ℕ) (epsilon : ℝ) (center : Position d)
    (positionRadius velocityRadius : ℝ) :
    normalizedActualSource data wf d epsilon
        (phaseBoxStateSet data d edge center positionRadius velocityRadius) =
      ENNReal.ofReal ((epsilon ^ (d - 1))⁻¹) *
        (volume : Measure (Position d)) (Metric.closedBall center positionRadius) *
        (volume : Measure (Velocity d))
          (Metric.closedBall (0 : Velocity d) velocityRadius) := by
  have zero := atomCount_eq_zero_of_only_empty_edge data wf edge only empty
  let seed : PhasePoint d →
      Definition73AllEdgeRealAssociatedVariables d data.incidence :=
    fun phase => definition73BottomSeed (fun _ : data.incidence.BottomEnd => phase)
  let box : Set (PhasePoint d) :=
    Metric.closedBall center positionRadius ×ˢ
      Metric.closedBall (0 : Velocity d) velocityRadius
  have seedMeasurable : Measurable seed :=
    measurable_definition73BottomSeed.comp
      (measurable_pi_lambda _ (fun _ => measurable_id))
  have sourceMap : actualSource data wf d epsilon =
      (volume : Measure (PhasePoint d)).map seed := by
    change (canonicalSchedule wf).definition73ScheduledRegularJointMeasure
      (d := d) (canonicalFamily wf) epsilon = _
    exact ActualEmptyEndSource.scheduledJointMeasure_eq_map_seed
      (canonicalSchedule wf) (canonicalFamily wf) edge only empty zero epsilon
  have readback (phase : PhasePoint d) : (seed phase).1 edge = phase :=
    definition73BottomSeed_bottom (fun _ : data.incidence.BottomEnd => phase)
      ⟨edge, data.incidence.isBottomEnd_of_emptyEnd empty⟩
  have sourceMass :
      actualSource data wf d epsilon
          (phaseBoxStateSet data d edge center positionRadius velocityRadius) =
        (volume : Measure (PhasePoint d)) box := by
    rw [sourceMap, Measure.map_apply seedMeasurable
      (measurableSet_phaseBoxStateSet data d edge center positionRadius velocityRadius)]
    congr 1
    ext phase
    change (seed phase).1 edge ∈ box ↔ phase ∈ box
    rw [readback]
  have boxMass : (volume : Measure (PhasePoint d)) box =
      (volume : Measure (Position d)) (Metric.closedBall center positionRadius) *
        (volume : Measure (Velocity d))
          (Metric.closedBall (0 : Velocity d) velocityRadius) := by
    change ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
      (Metric.closedBall center positionRadius ×ˢ
        Metric.closedBall (0 : Velocity d) velocityRadius) = _
    exact Measure.prod_prod _ _
  change (ENNReal.ofReal
      (definition73AssociatedEpsilonFactor d data.incidence epsilon) •
    actualSource data wf d epsilon)
      (phaseBoxStateSet data d edge center positionRadius velocityRadius) = _
  rw [Measure.smul_apply, smul_eq_mul, sourceMass,
    ActualEmptyEndSource.associatedEpsilonFactor_eq_inv_pow edge only empty zero epsilon,
    boxMass, mul_assoc]

/-- Each original normalized empty box has finite mass, without an added
finite-mass or positivity premise and with its epsilon factor unchanged. -/
theorem normalized_actualSource_phase_box_mass_ne_top
    (data : MoleculeData) (wf : data.WellFormed) (edge : data.incidence.Edge)
    (only : ∀ other : data.incidence.Edge, other = edge)
    (empty : data.incidence.edgeForm edge = .emptyEnd)
    (d : ℕ) (epsilon : ℝ) (center : Position d)
    (positionRadius velocityRadius : ℝ) :
    normalizedActualSource data wf d epsilon
      (phaseBoxStateSet data d edge center positionRadius velocityRadius) ≠ ∞ := by
  rw [normalized_actualSource_phase_box_mass data wf edge only empty
    d epsilon center positionRadius velocityRadius]
  have positionFinite : (volume : Measure (Position d))
      (Metric.closedBall center positionRadius) ≠ ∞ := measure_closedBall_lt_top.ne
  have velocityFinite : (volume : Measure (Velocity d))
      (Metric.closedBall (0 : Velocity d) velocityRadius) ≠ ∞ :=
    measure_closedBall_lt_top.ne
  exact ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top positionFinite) velocityFinite

end

end Boltzmann.Estimates.ActualEmptyBoxMass

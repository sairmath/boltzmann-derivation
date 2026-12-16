module

public import Boltzmann.Molecule.Definition73OriginalEdgeAnchor

/-!
# Native-null phase sets at a literal original edge


The genuine original-edge joint disintegration pulls every native phase-volume
null set back to a null set for the existing scheduled regular raw source.
This applies to any original edge, including atom-free and terminal edges,
while retaining every other original phase and signed time in the raw state.

For positive dimension, position and velocity sphere boundaries are therefore
null for that actual source, for every center and every real radius, including
zero. No source-finiteness premise, several-edge independence, or transfer of
an ambient almost-everywhere statement to a singular source is used. These
are one-edge nullity statements, not a fixed-fiber formula or a result about
relative-position or relative-velocity boundaries on two selected edges.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalEdgePhaseBoundaryNullity

open Classical MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- Native phase-null sets have null pullback at any literal original edge
under the actual regular raw source. The set need not be measurable. -/
theorem originalEdge_phase_null
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) (edge : M.Edge)
    (s : Set (PhasePoint d)) (hs : (volume : Measure (PhasePoint d)) s = 0) :
    schedule.definition73ScheduledRegularJointMeasure presentations epsilon
      {state : Definition73AllEdgeRealAssociatedVariables d M | state.1 edge ∈ s} = 0 := by
  let t : Set (PhasePoint d) := toMeasurable volume s
  have ht : MeasurableSet t := measurableSet_toMeasurable _ _
  have htZero : (volume : Measure (PhasePoint d)) t = 0 := by
    simpa only [t, measure_toMeasurable] using hs
  letI : IsSFiniteKernel (OriginalEdgeAnchor.originalEdgeAnchoredRawKernel (d := d)
      schedule hpath presentations epsilon edge) :=
    OriginalEdgeAnchor.isSFiniteKernel_originalEdgeAnchoredRawKernel
      schedule hpath presentations epsilon edge
  have jointMeasurable : Measurable
      (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
        (state.1 edge, state)) := by fun_prop
  have mappedNull :
      (schedule.definition73ScheduledRegularJointMeasure presentations epsilon).map
          (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
            (state.1 edge, state))
        (t ×ˢ (univ : Set (Definition73AllEdgeRealAssociatedVariables d M))) = 0 := by
    rw [OriginalEdgeAnchor.regularJointMeasure_originalEdge_joint
      schedule hpath presentations hd he edge,
      Measure.compProd_apply_prod ht MeasurableSet.univ]
    exact setLIntegral_measure_zero _ _ htZero
  rw [Measure.map_apply jointMeasurable (ht.prod MeasurableSet.univ)] at mappedNull
  refine measure_mono_null ?_ mappedNull
  intro state hstate
  exact ⟨subset_toMeasurable volume s hstate, mem_univ _⟩

/-- Every prescribed position-sphere boundary at one original edge is null
for the actual source; no positivity assumption on its radius is needed. -/
theorem originalEdge_position_sphere_eq_zero
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) (edge : M.Edge)
    (center : Position d) (radius : ℝ) :
    schedule.definition73ScheduledRegularJointMeasure presentations epsilon
      {state : Definition73AllEdgeRealAssociatedVariables d M |
        ‖(state.1 edge).1 - center‖ = radius} = 0 := by
  letI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have nativeNull : (volume : Measure (PhasePoint d))
      (Metric.sphere center radius ×ˢ (univ : Set (Velocity d))) = 0 := by
    rw [phasePoint_volume_eq_prod, Measure.prod_prod,
      Measure.addHaar_sphere volume center radius, zero_mul]
  simpa only [Set.mem_prod, Metric.mem_sphere, dist_eq_norm, Set.mem_univ, and_true]
    using originalEdge_phase_null schedule hpath presentations hd he edge
      (Metric.sphere center radius ×ˢ (univ : Set (Velocity d))) nativeNull

/-- Every prescribed velocity-sphere boundary at one original edge is null
for the actual source, with all other original variables left unrestricted. -/
theorem originalEdge_velocity_sphere_eq_zero
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) (edge : M.Edge)
    (center : Velocity d) (radius : ℝ) :
    schedule.definition73ScheduledRegularJointMeasure presentations epsilon
      {state : Definition73AllEdgeRealAssociatedVariables d M |
        ‖(state.1 edge).2 - center‖ = radius} = 0 := by
  letI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have nativeNull : (volume : Measure (PhasePoint d))
      ((univ : Set (Position d)) ×ˢ Metric.sphere center radius) = 0 := by
    rw [phasePoint_volume_eq_prod, Measure.prod_prod,
      Measure.addHaar_sphere volume center radius, mul_zero]
  simpa only [Set.mem_prod, Set.mem_univ, Metric.mem_sphere, dist_eq_norm, true_and]
    using originalEdge_phase_null schedule hpath presentations hd he edge
      ((univ : Set (Position d)) ×ˢ Metric.sphere center radius) nativeNull

end

end Boltzmann.Molecule.OriginalEdgePhaseBoundaryNullity

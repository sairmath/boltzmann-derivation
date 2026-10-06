module

public import Boltzmann.Estimates.Prop1217ActualComponentFourMeasurableBound
public import Boltzmann.Estimates.ActualFullCompositeWeakEventGain

/-!
# Actual whole Four three-way gain for measurable raw tests

Actual component geometry supplies fullness, one atom, presentations and
end carriers before analytic inputs. The genuine full-source three-way
bound is transported through the exact all-edge/time chart. It accepts
measurable pointwise-bounded tests, including physical cell restrictions
once their native support is supplied, without an ambient norm trace.
The same legal pair, O exclusions, external center, full real exponents,
threshold, normalization and inverse epsilon factor remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- Actual Four geometry produces a measurable raw native three-way gain,
with source integrability concluded and no source-law premise. -/
theorem q1217_actual_component_four_measurable_event_gain
    (data : MoleculeData) (wf : data.WellFormed)
    (component : data.incidence.MoleculeComponent)
    (schedule : (componentRestrictionData data wf {component}).incidence.Definition73AtomLinearization)
    (shape : (componentRestrictionData data wf {component}).incidence.PieceIsFour
      Finset.univ Finset.univ) :
    let target := componentRestrictionData data wf {component}
    target.incidence.IsFull ∧
    ∃ one : target.incidence.atomCount = 1,
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      ∃ p : target.incidence.Definition73AtomBranchPresentationFamily,
        let edge : Fin 4 → target.incidence.Edge :=
          Fin.append (p atom).bottomEdgeAtSlot (p atom).topEdgeAtSlot
        ∀ (d : ℕ), 2 ≤ d → ∀ (i j : Fin 4), i ≠ j →
          (target.incidence.atomKind atom = .O →
            ({i, j} : Finset (Fin 4)) ≠ {0, 2} ∧ ({i, j} : Finset (Fin 4)) ≠ {1, 3}) →
          ∀ (tau : PositiveLayerWidth) (epsilon : ℝ), 0 < epsilon →
            (let sigma := (collisionSphereMeasure d Set.univ).toReal
             let c := (Estimates.euclideanBallVolumeConstant d).toReal
             let Kv := max ((tau.1 : ℝ) * sigma * c ^ 3)
               ((2 : ℝ) ^ (d + 1) * (tau.1 : ℝ) * sigma * c ^ 2)
             let Kp := ActualFullIndexedPositionPairLogGain.uniformPositionPairLogConstant d (tau.1 : ℝ)
             let Ke := 2 * (tau.1 : ℝ) * sigma * c ^ 3
             epsilon ≤ Real.exp (-(max 3 (max Kv (max Kp Ke))))) →
            ∀ (upsilon : ℝ), 0 < upsilon ∧ upsilon < 1 / 2 →
              ∀ (Cx Cv : ℝ) (centers : target.incidence.Edge → Position d) (xStar : Position d)
                (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ),
                Measurable Q → ∀ (B : ℝ), 0 ≤ B → (∀ state, |Q state| ≤ B) →
                (∀ state, Q state ≠ 0 →
                  state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
                  (∀ original : target.incidence.Edge,
                    ‖(state.1 original).1 - centers original‖ ≤ |Real.log epsilon| ^ Cx ∧
                    ‖(state.1 original).2‖ ≤ |Real.log epsilon| ^ Cv) ∧
                  (‖(state.1 (edge i)).1 - (state.1 (edge j)).1‖ ≤ epsilon ^ (1 - upsilon) ∨
                    ‖(state.1 (edge i)).1 - xStar‖ ≤ epsilon ^ (1 - upsilon) ∨
                    ‖(state.1 (edge i)).2 - (state.1 (edge j)).2‖ ≤ epsilon ^ upsilon)) →
                let Pv := max ((d : ℝ) * (Cx + Cv))
                  (max ((d : ℝ) * (Cx + 2 * Cv)) ((d : ℝ) * Cx + ((d : ℝ) + 2) * Cv)) + 1
                let Pp := (d : ℝ) * (Cx + Cv) + ((d : ℝ) + 1) * max 0 Cv + 2
                let Pe := (2 * (d : ℝ) + 1) * Cv + 1
                let P := max Pv (max Pp Pe)
                Integrable Q (schedule.definition73ScheduledRegularJointMeasure p epsilon) ∧
                  |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                    ∫ state, Q state ∂schedule.definition73ScheduledRegularJointMeasure p epsilon| ≤
                    (epsilon ^ (d - 1))⁻¹ * (epsilon ^ upsilon * B) *
                      |Real.log epsilon| ^ (P + 1) := by
  intro target
  let path := (ComponentRestrictionConstruction.canonicalRestrictionWellFormed wf {component}).linePathWellFormed
  obtain ⟨full, one, p, bottom, _top⟩ :=
    ActualFourComponentFullCarriers.exists_full_family_and_original_carriers data wf component schedule shape
  refine ⟨full, one, p, ?_⟩
  intro edge d hd i j distinct legal tau epsilon he small upsilon hupsilon
    Cx Cv centers xStar Q hQ B hB bounded support
  let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
  let test := fun input => Q (chart input)
  have htest : Measurable test := hQ.comp chart.measurable
  have testBound : ∀ input, |test input| ≤ B := fun input => bounded (chart input)
  have native := ActualFullCompositeWeakEventGain.integrable_and_abs_associatedIntegral_le_composite_weak_event_log
    hd schedule path full p one bottom i j distinct legal target.layers tau he small upsilon hupsilon
    Cx Cv centers xStar test htest B hB testBound (fun input nonzero => support (chart input) nonzero)
  have mapped := schedule.definition73FullRegularAssociatedMeasure_map_allEdge full path p epsilon (d := d)
  have integrable : Integrable Q (schedule.definition73ScheduledRegularJointMeasure p epsilon) := by
    rw [← mapped]
    exact (integrable_map_equiv chart Q).mpr native.1
  have integral : (∫ state, Q state ∂schedule.definition73ScheduledRegularJointMeasure p epsilon) =
      ∫ input, test input ∂schedule.definition73FullRegularAssociatedMeasure full path p epsilon := by
    rw [← mapped, integral_map_equiv chart Q]
  refine ⟨integrable, ?_⟩
  rw [integral]
  exact native.2

end

end Boltzmann.HardSphere

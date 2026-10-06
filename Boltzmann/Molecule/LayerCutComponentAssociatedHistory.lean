module

public import Boltzmann.Molecule.LayerCutAssociatedHistory
public import Boltzmann.Molecule.ComponentRestrictionAssociatedHistory

/-!
# Actual histories after temporal and complete-component restriction

Compose the verified temporal-cut history with the verified component
pullback history. The resulting actual associated reduction follows the
same original particles on the entire closed local layer interval. Empty
lines use the already derived temporal boundary phases.

No target trajectory or history correspondence is supplied as a premise.
The component restriction is the existing structural realization, and all
physical coordinates and closed-history readers are conclusions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
open Boltzmann.HardSphere
open scoped NNReal
noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (layer : AtomLayer data.layers.bounds)
  {target : MoleculeData}
  {components : Finset
    (data.layerCutMoleculeData wellFormed layer).incidence.MoleculeComponent}
  (restriction : ComponentRestrictionRealization
    (data.layerCutMoleculeData wellFormed layer) target components)

/-- The restricted layer follows the original assembly on the decoded
original particles, including both endpoints and every retained empty line. -/
theorem layerCutComponentState_localHistory
    {d : ℕ} (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (labels : NormalizedLineLabeling data.incidence) (lowest : 1 ≤ layer.1)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (cutLabels : NormalizedLineLabeling (data.layerCutMoleculeData wellFormed layer).incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (query : ℝ≥0) (bounded : query ≤ tau.1) (line : target.incidence.Line) :
    let start : ℝ≥0 := ((layer.1 - 1 : ℕ) : ℝ≥0) * tau.1
    let cutState := data.layerCutAssociatedState wellFormed layer state
      (data.layerCutBoundaryPhases wellFormed layer tau state labels)
    let pulled := restriction.pullbackAllEdgeRealAssociatedState cutState
    let shifted := (definition73AllEdgeClockOriginMeasurableEquiv (start : ℝ)).symm pulled
    restriction.targetWellFormed.linePathWellFormed.definition73AssembledTrajectory
        targetLabels shifted.1 shifted.2 query (targetLabels line) =
      wellFormed.linePathWellFormed.definition73AssembledTrajectory labels state.1 state.2
        (query + start)
        (labels ((data.layerCutLineEquivIdentity layer).symm
          (restriction.lineEquiv.symm line).1).1) := by
  dsimp only
  let start : ℝ≥0 := ((layer.1 - 1 : ℕ) : ℝ≥0) * tau.1
  let cutState := data.layerCutAssociatedState wellFormed layer state
    (data.layerCutBoundaryPhases wellFormed layer tau state labels)
  have cutDomain := data.layerCutAssociatedState_timeDomain wellFormed layer tau state
    (data.layerCutBoundaryPhases wellFormed layer tau state labels) domain
  have pulledHistory := restriction.pullbackAllEdgeRealAssociatedState_localHistory
    cutState cutDomain.2 cutLabels targetLabels start query line
  have originalHistory := data.layerCutAssociatedState_localHistory wellFormed layer
    tau state labels lowest domain cutLabels query bounded (restriction.lineEquiv.symm line).1
  have origin : (((layer.1 : ℝ) - 1) * (tau.1 : ℝ)) = (start : ℝ) := by
    simp only [start, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_sub lowest, Nat.cast_one]
  dsimp only at originalHistory
  rw [origin] at originalHistory
  exact pulledHistory.trans originalHistory

/-- Original regular coordinates construct the actual restricted-layer
reduction and its complete closed history on the original decoded lines. -/
theorem exists_layerCutComponentAssociatedHistory
    {d : ℕ} (dimension : 2 ≤ d) {epsilon : ℝ} (diameter : 0 < epsilon)
    (tau : PositiveLayerWidth) (lowest : 1 ≤ layer.1)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (distinct : Function.Injective state.2)
    (cutLabels : NormalizedLineLabeling (data.layerCutMoleculeData wellFormed layer).incidence)
    (targetLabels : NormalizedLineLabeling target.incidence) :
    let start : ℝ≥0 := ((layer.1 - 1 : ℕ) : ℝ≥0) * tau.1
    let cutState := data.layerCutAssociatedState wellFormed layer state
      (data.layerCutBoundaryPhases wellFormed layer tau state labels)
    let pulled := restriction.pullbackAllEdgeRealAssociatedState cutState
    let shifted := (definition73AllEdgeClockOriginMeasurableEquiv (start : ℝ)).symm pulled
    let localGamma := restriction.targetWellFormed.linePathWellFormed.definition73AssembledTrajectory
      targetLabels shifted.1 shifted.2
    ∃ actual : AssociatedTopologicalReduction target epsilon localGamma tau.1,
      actual.lineParticleEquiv = targetLabels ∧ actual.absoluteClockEdgePhase = pulled.1 ∧
        actual.absoluteClockAtomTimes = pulled.2 ∧
      ∀ query ≤ tau.1, ∀ line : target.incidence.Line,
        localGamma query (targetLabels line) =
          wellFormed.linePathWellFormed.definition73AssembledTrajectory labels state.1 state.2
            (query + start)
            (labels ((data.layerCutLineEquivIdentity layer).symm
              (restriction.lineEquiv.symm line).1).1) := by
  dsimp only
  let cutState := data.layerCutAssociatedState wellFormed layer state
    (data.layerCutBoundaryPhases wellFormed layer tau state labels)
  let cutPresentations := restriction.sourceWellFormed.definition73AtomBranchPresentationFamily
  have cutRegular := data.layerCutAssociatedState_regular wellFormed layer state
    (data.layerCutBoundaryPhases wellFormed layer tau state labels)
    presentations regular cutPresentations
  have cutDomain := data.layerCutAssociatedState_timeDomain wellFormed layer tau state
    (data.layerCutBoundaryPhases wellFormed layer tau state labels) domain
  have cutDistinct := data.layerCutAssociatedState_time_injective wellFormed layer state
    (data.layerCutBoundaryPhases wellFormed layer tau state labels) distinct
  obtain ⟨actual, named, phases, times, _⟩ :=
    restriction.exists_pullbackAllEdgeRealAssociatedState_associatedHistory
      dimension diameter tau lowest cutState cutPresentations cutRegular cutDomain
      cutDistinct cutLabels targetLabels
  refine ⟨actual, named, phases, times, ?_⟩
  intro query bounded line
  exact data.layerCutComponentState_localHistory wellFormed layer restriction tau
    state labels lowest domain cutLabels targetLabels query bounded line

end
end Boltzmann.Molecule.MoleculeData

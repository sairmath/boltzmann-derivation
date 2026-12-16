module

public import Boltzmann.Molecule.ComponentRestrictionContactCovariance
public import Boltzmann.Molecule.ComponentRestrictionTimeDomain
public import Boltzmann.Molecule.Definition73AssembledEdgeCellReader
public import Boltzmann.Molecule.Definition73AssembledClockCovariance
public import Boltzmann.Molecule.Definition73ConstructedReductionInitialCoordinates
public import Boltzmann.Molecule.Definition73AllODeletionStateTransport

/-!
# Actual associated histories under complete component restriction

Reuse the existing exact component carriers, contact covariance and strict
time-domain restriction. The incoming time cell of every retained edge is
unchanged. Thus the assembled motion restricts on every original retained
line, including empty lines, at every nonnegative query. A common inverse
clock shift gives the same local-history statement.

The existing general assembly then constructs a genuine associated target
reduction from the original state's regular contacts and strict clocks.
No target trajectory, support equality or target regularity is assumed.
Selecting the components of a particular source piece remains separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ComponentRestrictionRealization
open scoped NNReal
noncomputable section

variable {source target : MoleculeData}
  {components : Finset source.incidence.MoleculeComponent}
  (restriction : ComponentRestrictionRealization source target components)
  {d : ℕ}

/-- Complete component retention preserves both incidence endpoint tests
of each original incoming time cell, with arbitrary real atom clocks. -/
theorem pullbackAllEdgeRealAssociatedState_edgeTimeCell_iff
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (edge : target.incidence.Edge) (query : ℝ≥0) :
    query ∈ definition73EdgeTimeCell
        (restriction.pullbackAllEdgeRealAssociatedState state).2 edge ↔
      query ∈ definition73EdgeTimeCell state.2 (restriction.edgeEquiv.symm edge).1 := by
  constructor
  · intro cell
    constructor
    · intro atom incident
      let retained := ComponentRestrictionAtom.ofEdgeAt
        (restriction.edgeEquiv.symm edge) atom .top incident
      have localIncident := (restriction.edgeAtAtomOnSide_iff retained .top
        (restriction.edgeEquiv.symm edge)).mpr incident
      rw [Equiv.apply_symm_apply] at localIncident
      simpa only [pullbackAllEdgeRealAssociatedState, Equiv.symm_apply_apply,
        retained, ComponentRestrictionAtom.coe_ofEdgeAt] using cell.1 _ localIncident
    · intro atom incident
      let retained := ComponentRestrictionAtom.ofEdgeAt
        (restriction.edgeEquiv.symm edge) atom .bottom incident
      have localIncident := (restriction.edgeAtAtomOnSide_iff retained .bottom
        (restriction.edgeEquiv.symm edge)).mpr incident
      rw [Equiv.apply_symm_apply] at localIncident
      simpa only [pullbackAllEdgeRealAssociatedState, Equiv.symm_apply_apply,
        retained, ComponentRestrictionAtom.coe_ofEdgeAt] using cell.2 _ localIncident
  · intro cell
    constructor
    · intro atom incident
      exact cell.1 (restriction.atomEquiv.symm atom).1
        ((restriction.edgeAtAtomOnSide_iff (restriction.atomEquiv.symm atom) .top
          (restriction.edgeEquiv.symm edge)).mp (by
            simpa only [Equiv.apply_symm_apply] using incident))
    · intro atom incident
      exact cell.2 (restriction.atomEquiv.symm atom).1
        ((restriction.edgeAtAtomOnSide_iff (restriction.atomEquiv.symm atom) .bottom
          (restriction.edgeEquiv.symm edge)).mp (by
            simpa only [Equiv.apply_symm_apply] using incident))

/-- The actual assembled target motion is the original motion on the
literal retained lines. The only clock premise is original parent order. -/
theorem pullbackAllEdgeRealAssociatedState_assembledTrajectory
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (ordered : ∀ parent child, source.incidence.Parent parent child →
      state.2 child < state.2 parent)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (query : ℝ≥0) (line : target.incidence.Line) :
    let pulled := restriction.pullbackAllEdgeRealAssociatedState state
    restriction.targetWellFormed.linePathWellFormed.definition73AssembledTrajectory
        targetLabels pulled.1 pulled.2 query (targetLabels line) =
      restriction.sourceWellFormed.linePathWellFormed.definition73AssembledTrajectory
        sourceLabels state.1 state.2 query (sourceLabels (restriction.lineEquiv.symm line).1) := by
  dsimp only
  let pulled := restriction.pullbackAllEdgeRealAssociatedState state
  have localOrder : ∀ parent child, target.incidence.Parent parent child →
      pulled.2 child < pulled.2 parent := by
    intro parent child related
    exact ordered _ _ ((restriction.parent_iff (restriction.atomEquiv.symm parent)
      (restriction.atomEquiv.symm child)).mp (by
        simpa only [Equiv.apply_symm_apply] using related))
  obtain ⟨edge, ⟨owner, cell⟩, _⟩ :=
    restriction.targetWellFormed.linePathWellFormed.existsUnique_edge_mem_definition73EdgeTimeCell
      pulled.2 localOrder line query
  have readTarget := restriction.targetWellFormed.linePathWellFormed.definition73AssembledTrajectory_of_mem_edgeTimeCell
    targetLabels pulled.1 pulled.2 localOrder edge query cell
  rw [owner] at readTarget
  have originalCell := (restriction.pullbackAllEdgeRealAssociatedState_edgeTimeCell_iff
    state edge query).mp cell
  have readSource := restriction.sourceWellFormed.linePathWellFormed.definition73AssembledTrajectory_of_mem_edgeTimeCell
    sourceLabels state.1 state.2 ordered (restriction.edgeEquiv.symm edge).1 query originalCell
  have originalOwner : source.incidence.lineOfEdge (restriction.edgeEquiv.symm edge).1 =
      (restriction.lineEquiv.symm line).1 := by
    have named := restriction.lineOfEdge_map (restriction.edgeEquiv.symm edge)
    rw [Equiv.apply_symm_apply, owner] at named
    have same := congrArg (fun current => (restriction.lineEquiv.symm current).1) named
    simpa only [Equiv.symm_apply_apply, ComponentRestrictionEdge.line] using same.symm
  rw [originalOwner] at readSource
  exact readTarget.trans readSource.symm

/-- Applying the same physical clock origin on both sides preserves the
complete local-history reader, without a horizon or endpoint exclusion. -/
theorem pullbackAllEdgeRealAssociatedState_localHistory
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (ordered : ∀ parent child, source.incidence.Parent parent child →
      state.2 child < state.2 parent)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (origin query : ℝ≥0) (line : target.incidence.Line) :
    let pulled := restriction.pullbackAllEdgeRealAssociatedState state
    let targetShifted := (definition73AllEdgeClockOriginMeasurableEquiv (origin : ℝ)).symm pulled
    let sourceShifted := (definition73AllEdgeClockOriginMeasurableEquiv (origin : ℝ)).symm state
    restriction.targetWellFormed.linePathWellFormed.definition73AssembledTrajectory
        targetLabels targetShifted.1 targetShifted.2 query (targetLabels line) =
      restriction.sourceWellFormed.linePathWellFormed.definition73AssembledTrajectory
        sourceLabels sourceShifted.1 sourceShifted.2 query
          (sourceLabels (restriction.lineEquiv.symm line).1) := by
  dsimp only
  have localClock := congrFun
    (restriction.targetWellFormed.linePathWellFormed.definition73AssembledTrajectory_clockOrigin_symm
      targetLabels origin (restriction.pullbackAllEdgeRealAssociatedState state) query)
    (targetLabels line)
  have originalClock := congrFun
    (restriction.sourceWellFormed.linePathWellFormed.definition73AssembledTrajectory_clockOrigin_symm
      sourceLabels origin state query)
    (sourceLabels (restriction.lineEquiv.symm line).1)
  exact localClock.trans ((restriction.pullbackAllEdgeRealAssociatedState_assembledTrajectory
    state ordered sourceLabels targetLabels (query + origin) line).trans originalClock.symm)

/-- Original regular state data construct the target's actual associated
reduction. Exact physical coordinates and all local particle histories are
conclusions; no target geometric or support witness is supplied. -/
theorem exists_pullbackAllEdgeRealAssociatedState_associatedHistory
    (dimension : 2 ≤ d) {epsilon : ℝ} (diameter : 0 < epsilon)
    (tau : PositiveLayerWidth) (lowest : 1 ≤ source.layers.bounds.ellLo)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain source.layers tau)
    (distinct : Function.Injective state.2)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence) :
    let origin : ℝ≥0 := ((source.layers.bounds.ellLo - 1 : ℕ) : ℝ≥0) * tau.1
    let pulled := restriction.pullbackAllEdgeRealAssociatedState state
    let targetShifted := (definition73AllEdgeClockOriginMeasurableEquiv (origin : ℝ)).symm pulled
    let sourceShifted := (definition73AllEdgeClockOriginMeasurableEquiv (origin : ℝ)).symm state
    let localGamma := restriction.targetWellFormed.linePathWellFormed.definition73AssembledTrajectory
      targetLabels targetShifted.1 targetShifted.2
    ∃ actual : AssociatedTopologicalReduction target epsilon localGamma tau.1,
      actual.lineParticleEquiv = targetLabels ∧ actual.absoluteClockEdgePhase = pulled.1 ∧
        actual.absoluteClockAtomTimes = pulled.2 ∧
      ∀ query, ∀ line : target.incidence.Line,
        localGamma query (targetLabels line) =
          restriction.sourceWellFormed.linePathWellFormed.definition73AssembledTrajectory
            sourceLabels sourceShifted.1 sourceShifted.2 query
              (sourceLabels (restriction.lineEquiv.symm line).1) := by
  dsimp only
  let origin : ℝ≥0 := ((source.layers.bounds.ellLo - 1 : ℕ) : ℝ≥0) * tau.1
  let pulled := restriction.pullbackAllEdgeRealAssociatedState state
  let localPresentations := restriction.targetWellFormed.definition73AtomBranchPresentationFamily
  have localRegular : ∀ atom, pulled ∈
      (localPresentations atom).definition73RegularContactStateSet epsilon := by
    intro atom
    exact (restriction.definition73RegularContactStateSet_pullback_iff
      (localPresentations atom) (presentations (restriction.atomEquiv.symm atom).1)
      state epsilon).mpr (regular _)
  have localDomain := restriction.pullbackRealAtomTimes_mem_realAssociatedTimeDomain tau state.2 domain
  have localDistinct : Function.Injective pulled.2 := by
    intro first second equal
    exact restriction.atomEquiv.symm.injective (Subtype.ext (distinct equal))
  have localLowest : 1 ≤ target.layers.bounds.ellLo := restriction.bounds_eq ▸ lowest
  have originEq : (((target.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)) = (origin : ℝ) := by
    rw [← restriction.bounds_eq]
    simp only [origin, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_sub lowest, Nat.cast_one]
  let actual := restriction.targetWellFormed.definition73AssembledGeneralAssociatedReduction
    dimension localLowest targetLabels localPresentations tau diameter pulled localRegular localDomain localDistinct
  have named := restriction.targetWellFormed.definition73AssembledGeneralAssociatedReduction_lineParticleEquiv
    dimension localLowest targetLabels localPresentations tau diameter pulled localRegular localDomain localDistinct
  have phases := restriction.targetWellFormed.definition73AssembledGeneralAssociatedReduction_absoluteClockEdgePhase
    dimension localLowest targetLabels localPresentations tau diameter pulled localRegular localDomain localDistinct
  have times := restriction.targetWellFormed.definition73AssembledGeneralAssociatedReduction_absoluteClockAtomTimes
    dimension localLowest targetLabels localPresentations tau diameter pulled localRegular localDomain localDistinct
  have result : ∃ actual : AssociatedTopologicalReduction target epsilon
      (restriction.targetWellFormed.linePathWellFormed.definition73AssembledTrajectory targetLabels
        ((definition73AllEdgeClockOriginMeasurableEquiv
          (((target.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm pulled).1
        ((definition73AllEdgeClockOriginMeasurableEquiv
          (((target.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm pulled).2) tau.1,
      actual.lineParticleEquiv = targetLabels ∧ actual.absoluteClockEdgePhase = pulled.1 ∧
        actual.absoluteClockAtomTimes = pulled.2 := ⟨actual, named, phases, times⟩
  rw [originEq] at result
  obtain ⟨actual, named, phases, times⟩ := result
  refine ⟨actual, named, phases, times, ?_⟩
  intro query line
  exact restriction.pullbackAllEdgeRealAssociatedState_localHistory state domain.2
    sourceLabels targetLabels origin query line

end
end Boltzmann.Molecule.ComponentRestrictionRealization

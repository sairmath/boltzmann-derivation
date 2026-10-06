module

public import Boltzmann.HardSphere.Section5ExactComponentClockInjectivity
public import Boltzmann.HardSphere.Section5TopologicalComponentHistory
public import Boltzmann.Molecule.Definition73AssembledRegularCollisionTimes

/-!
# Original ambient associated history constructed from actual components

Actual component BODY witnesses reconstruct the original whole regular
state on one physical input conull set. The existing complete assembly
constructs its full associated reduction. The existing exact component
history reader and actual reduction recovery identify every component
coordinate on the original CLOSED interval. This is a genuine assembled
ambient history, not yet its identification with the selected full flow.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- Actual component BODY witnesses construct a full associated ambient
reduction whose original CLOSED history reads every actual component path.
All regularity, strict clocks and time injectivity are derived on one input
conull set before the complete witness family. -/
theorem ae_componentWitnesses_assembledAmbientHistory_with_coordinates
    {d N ell k : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : PositiveLayerWidth)
    {ambient : Definition55FullOneLayerCMolecule N ell}
    (family : Definition55IndexedComponentFamily (k := k)
      (Definition55ExactComponentRealization N ell) ambient)
    (restrictions : ∀ index, ComponentRestrictionRealization ambient.1.data
      (family.component index).data {family.componentEquiv index}) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ witnesses : (index : Definition55ComponentLabel k) →
        ActualMoleculeWitness hd positive Lambda Gamma tau.1 (family.component index) initial,
        ∃ (gamma : RawTrajectory d ambient.1.data.incidence.lineCount)
          (reduction : AssociatedTopologicalReduction ambient.1.data epsilon gamma tau.1),
          AdmissibleTrajectory epsilon gamma ∧ reduction.lineParticleEquiv = Identity.equivFin ∧
          reduction.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain ambient.1.data.layers tau ∧
          (∀ index, (restrictions index).pullbackAllEdgeRealAssociatedState
            (reduction.absoluteClockEdgePhase, reduction.absoluteClockAtomTimes) =
              ((witnesses index).reduction.absoluteClockEdgePhase,
                (witnesses index).reduction.absoluteClockAtomTimes)) ∧
          ∀ index, ∀ query ≤ tau.1, ∀ line : (family.component index).data.incidence.Line,
            gamma query (Identity.equivFin ((restrictions index).lineEquiv.symm line).1) =
              moleculePartialTrajectory hd positive Lambda Gamma (family.component index) initial
                query (Identity.equivFin line) := by
  filter_upwards [ae_exactComponentState_clock_injective hd positive Lambda Gamma tau.1 family restrictions,
    ae_allTopologicalMolecules_strictTimeDomain (N := N) hd positive Lambda Gamma tau]
    with initial injective strict
  intro witnesses
  let states := fun index => ((witnesses index).reduction.absoluteClockEdgePhase,
    (witnesses index).reduction.absoluteClockAtomTimes)
  let state := (exactComponentStateEquiv family restrictions d).symm states
  let presentations := ambient.1.wellFormed.definition73AtomBranchPresentationFamily
  let localPresentations := fun index => (family.component index).wellFormed.definition73AtomBranchPresentationFamily
  have regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon :=
    exactComponentStateEquiv_symm_regular family restrictions states presentations localPresentations epsilon
      (fun index => (witnesses index).reduction.absoluteClock_regularContact_of_isCMolecule
        (localPresentations index) (family.component index).isCMolecule)
  have domain : state.2 ∈ definition73RealAssociatedTimeDomain ambient.1.data.layers tau :=
    exactComponentStateEquiv_symm_timeDomain family restrictions states tau
      (fun index => strict ell (family.component index) (witnesses index))
  have distinct : Function.Injective state.2 := injective witnesses
  have lowest : 1 ≤ ambient.1.data.layers.bounds.ellLo := by
    rw [ambient.1.lowestLayer_eq]
    exact ambient.1.layer_positive
  let origin : ℝ := ((ambient.1.data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  let shifted := (definition73AllEdgeClockOriginMeasurableEquiv origin).symm state
  let gamma := ambient.1.wellFormed.linePathWellFormed.definition73AssembledTrajectory
    Identity.equivFin shifted.1 shifted.2
  let reduction := ambient.1.wellFormed.definition73AssembledGeneralAssociatedReduction
    hd lowest Identity.equivFin presentations tau positive state regular domain distinct
  have admissible : AdmissibleTrajectory epsilon gamma :=
    (ambient.1.wellFormed.linePathWellFormed.regularTrajectoryOn_definition73AssembledTrajectory_clockOrigin_symm
      Identity.equivFin presentations positive state regular domain.2 distinct origin tau.1).admissible
  refine ⟨gamma, reduction, admissible, ?_, ?_, ?_, ?_⟩
  · exact ambient.1.wellFormed.definition73AssembledGeneralAssociatedReduction_lineParticleEquiv
      hd lowest Identity.equivFin presentations tau positive state regular domain distinct
  · rw [ambient.1.wellFormed.definition73AssembledGeneralAssociatedReduction_absoluteClockAtomTimes
      hd lowest Identity.equivFin presentations tau positive state regular domain distinct]
    exact domain
  · intro index
    change (restrictions index).pullbackAllEdgeRealAssociatedState
      ((ambient.1.wellFormed.definition73AssembledGeneralAssociatedReduction
        hd lowest Identity.equivFin presentations tau positive state regular domain distinct).absoluteClockEdgePhase,
       (ambient.1.wellFormed.definition73AssembledGeneralAssociatedReduction
        hd lowest Identity.equivFin presentations tau positive state regular domain distinct).absoluteClockAtomTimes) = _
    rw [ambient.1.wellFormed.definition73AssembledGeneralAssociatedReduction_absoluteClockEdgePhase,
      ambient.1.wellFormed.definition73AssembledGeneralAssociatedReduction_absoluteClockAtomTimes]
    exact exactComponentStateEquiv_symm_pullback family restrictions d states index
  · intro index query bounded line
    let clockOrigin : ℝ≥0 := ((ell - 1 : ℕ) : ℝ≥0) * tau.1
    have originEq : (clockOrigin : ℝ) = origin := by
      simp only [clockOrigin, origin, ambient.1.lowestLayer_eq, NNReal.coe_mul, NNReal.coe_natCast,
        Nat.cast_sub ambient.1.layer_positive, Nat.cast_one]
    have localOrigin : (witnesses index).reduction.realClockOrigin = origin := by
      simp only [AssociatedTopologicalReduction.realClockOrigin, origin,
        ambient.1.lowestLayer_eq, (family.component index).lowestLayer_eq]
    have assembled := (restrictions index).pullbackAllEdgeRealAssociatedState_localHistory state domain.2
      Identity.equivFin Identity.equivFin clockOrigin query line
    dsimp only at assembled
    rw [exactComponentStateEquiv_symm_pullback family restrictions d states index, originEq] at assembled
    have inWindow : query ∈ associatedReductionTimeWindow (family.component index).data tau.1 := by
      simpa only [associatedReductionTimeWindow, (family.component index).associatedTransportTime_eq] using
        (show query ∈ Set.Icc 0 tau.1 from ⟨zero_le, bounded⟩)
    have recovered := congrFun
      ((witnesses index).reduction.eqOn_definition73AssembledTrajectory_absoluteClock_symm inWindow)
      (Identity.equivFin line)
    rw [(witnesses index).lineParticleEquiv_eq, localOrigin] at recovered
    simpa only [Equiv.symm_apply_apply] using assembled.symm.trans recovered.symm

/-- The original closed-history interface, retaining its established statement. -/
theorem ae_componentWitnesses_assembledAmbientHistory
    {d N ell k : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : PositiveLayerWidth)
    {ambient : Definition55FullOneLayerCMolecule N ell}
    (family : Definition55IndexedComponentFamily (k := k)
      (Definition55ExactComponentRealization N ell) ambient)
    (restrictions : ∀ index, ComponentRestrictionRealization ambient.1.data
      (family.component index).data {family.componentEquiv index}) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ _witnesses : (index : Definition55ComponentLabel k) →
        ActualMoleculeWitness hd positive Lambda Gamma tau.1 (family.component index) initial,
        ∃ (gamma : RawTrajectory d ambient.1.data.incidence.lineCount)
          (reduction : AssociatedTopologicalReduction ambient.1.data epsilon gamma tau.1),
          AdmissibleTrajectory epsilon gamma ∧ reduction.lineParticleEquiv = Identity.equivFin ∧
          reduction.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain ambient.1.data.layers tau ∧
          ∀ index, ∀ query ≤ tau.1, ∀ line : (family.component index).data.incidence.Line,
            gamma query (Identity.equivFin ((restrictions index).lineEquiv.symm line).1) =
              moleculePartialTrajectory hd positive Lambda Gamma (family.component index) initial
                query (Identity.equivFin line) := by
  filter_upwards [ae_componentWitnesses_assembledAmbientHistory_with_coordinates
    hd positive Lambda Gamma tau family restrictions] with initial assembled
  intro witnesses
  obtain ⟨gamma, reduction, admissible, named, domain, _coordinates, reads⟩ := assembled witnesses
  exact ⟨gamma, reduction, admissible, named, domain, reads⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological

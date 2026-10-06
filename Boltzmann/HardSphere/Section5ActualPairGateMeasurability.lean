module

public import Boltzmann.HardSphere.Section5ActualPairNativeHistory
public import Boltzmann.HardSphere.Section5ActualMoleculeCoordinateReaders
public import Boltzmann.Molecule.Section5PairAtomHistoryGate

/-!
# Measurability of the actual same-history pair truncation decision

Actual BODY witnesses, the original measurable event-time readers and the
proved native pair graph identify the exact raw regular-extension Boolean.
The conull set precedes every witness and every query in the closed window.
No governing compatibility, measurable witness choice or union T-flow
identity is assumed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule RawIncidence
open scoped NNReal
noncomputable section
attribute [local instance] Fintype.ofFinite

/-- Original strict-past atoms in both complete physical blocks compute
the particle-size and circuit-rank test on the original physical pair. -/
def actualPairOriginalAtomGate {N ell : ℕ} (molecules : Definition53DisjointMoleculePair N ell)
    (firstTimes : molecules.first.data.incidence.Atom → ℝ≥0)
    (secondTimes : molecules.second.data.incidence.Atom → ℝ≥0)
    (query : ℝ≥0) (Lambda Gamma : ℕ)
    (firstEdge : molecules.first.data.incidence.Edge)
    (secondEdge : molecules.second.data.incidence.Edge) : Prop :=
  Section4UnlayeredGraphGate
    (section5AppendPhysicalGraph
      (definition73StrictCollisionAtomPhysicalGraph Identity.equivFin
        molecules.first.wellFormed.definition73AtomBranchPresentationFamily
        (fun atom => (firstTimes atom : ℝ)) query)
      (definition73StrictCollisionAtomPhysicalGraph Identity.equivFin
        molecules.second.wellFormed.definition73AtomBranchPresentationFamily
        (fun atom => (secondTimes atom : ℝ)) query))
    .particleLineCount Lambda Gamma
    ((actualPairNativeParticleEquiv molecules).symm (molecules.firstEdgeParticle firstEdge))
    ((actualPairNativeParticleEquiv molecules).symm (molecules.secondEdgeParticle secondEdge))

private theorem rawGate_iff_regular {d n : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d n}
    {query : ℝ≥0} (regular : RegularTrajectoryOn epsilon gamma query)
    (Lambda Gamma : ℕ) (pair : DistinctParticlePair n) :
    rawCausalGoverningValue (epsilon := epsilon) Lambda Gamma gamma query pair = true ↔
      regular.section4FiniteHistoryPairGate .particleLineCount Lambda Gamma pair := by
  rw [rawCausalGoverningValue_eq_governing Lambda Gamma gamma query pair
    (admissibleHistoryOfTrajectory gamma regular.admissible query) rfl]
  exact section4CausalHistoryGoverning_actual_iff regular .particleLineCount Lambda Gamma pair

/-- The exact composed-history raw Boolean is computed by the two
original C-atom time tuples on one ambient conull set before all witnesses. -/
theorem ae_actualPairRawGate_iff_originalAtoms
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) (molecules : Definition53DisjointMoleculePair N ell) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (context : EdgeContext hd positive Lambda Gamma tau molecules initial)
        (query : ℝ≥0), query ≤ tau →
        ∀ (firstEdge : molecules.first.data.incidence.Edge)
          (secondEdge : molecules.second.data.incidence.Edge),
          (rawCausalGoverningValue (epsilon := epsilon) Lambda Gamma
            (composedUnionTrajectory hd positive Lambda Gamma molecules initial) query
            (molecules.edgeParticlePair firstEdge secondEdge) = true ↔
            actualPairOriginalAtomGate molecules context.firstReduction.reduction.events.eventTime
              context.secondReduction.reduction.events.eventTime query Lambda Gamma firstEdge secondEdge) := by
  filter_upwards [ae_moleculePartialTrajectory_regular_allMolecules (N := N) hd positive Lambda Gamma,
    ae_composedUnionTrajectory_regular_allMolecules (N := N) hd positive Lambda Gamma,
    ae_actualPairNative_disjoint_closedEvents hd positive Lambda Gamma tau molecules]
    with initial regular composedRegular separated
  intro context query bounded firstEdge secondEdge
  let chart := actualPairNativeParticleEquiv molecules
  let pair := molecules.edgeParticlePair firstEdge secondEdge
  let nativePair := distinctLabelPairCongr chart.symm pair
  have conjugate := actualPairNative_conjugate hd positive Lambda Gamma molecules initial
  let appendRegular := conjugate.symm.section5_regularTrajectoryOn_map (composedRegular ell molecules query)
  have inverse : distinctLabelPairCongr chart nativePair = pair := by
    apply Subtype.ext
    simp only [nativePair, distinctLabelPairCongr_coe, Sym2.map_map, Equiv.self_comp_symm]
    exact congrFun Sym2.map_id pair.1
  have rawSame := rawCausalGoverningValue_conjugate (epsilon := epsilon) conjugate Lambda Gamma query nativePair
  rw [inverse] at rawSame
  rw [← rawSame, rawGate_iff_regular appendRegular Lambda Gamma nativePair]
  change appendRegular.section4FiniteHistoryGate .particleLineCount Lambda Gamma
    (chart.symm (molecules.firstEdgeParticle firstEdge))
    (chart.symm (molecules.secondEdgeParticle secondEdge)) ↔ _
  have disjoint : Disjoint
      (velocityDiscontinuityTimes (moleculePartialTrajectory hd positive Lambda Gamma molecules.first initial) ∩ Set.Icc 0 query)
      (velocityDiscontinuityTimes (moleculePartialTrajectory hd positive Lambda Gamma molecules.second initial) ∩ Set.Icc 0 query) :=
    (separated context).mono (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc_right bounded))
      (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc_right bounded))
  have result := section5AppendReductionHistoryGate_iff_originalAtoms
    context.firstReduction.reduction context.secondReduction.reduction
    molecules.first.isCMolecule molecules.second.isCMolecule query
    (by simpa only [molecules.first.associatedTransportTime_eq] using bounded)
    (by simpa only [molecules.second.associatedTransportTime_eq] using bounded)
    (regular ell molecules.first query) (regular ell molecules.second query) appendRegular disjoint
    .particleLineCount Lambda Gamma
    (chart.symm (molecules.firstEdgeParticle firstEdge))
    (chart.symm (molecules.secondEdgeParticle secondEdge))
  simpa only [context.firstReduction.lineParticleEquiv_eq, context.secondReduction.lineParticleEquiv_eq,
    actualPairOriginalAtomGate] using result

/-- With original BODY witnesses and a measurable query in the closed
window, acceptance by the actual composed-prefix raw guard is null measurable. -/
theorem nullMeasurableSet_actualPairRawGate
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (capPositive : 1 ≤ Lambda) (tau : PositiveLayerWidth)
    (molecules : Definition53DisjointMoleculePair N ell)
    (firstEdge : molecules.first.data.incidence.Edge)
    (secondEdge : molecules.second.data.incidence.Edge)
    (query : Definition51FullConfiguration d N → ℝ≥0) (queryMeasurable : Measurable query) :
    NullMeasurableSet {initial | ∃ _context : EdgeContext hd positive Lambda Gamma tau.1 molecules initial,
      query initial ≤ tau.1 ∧ rawCausalGoverningValue (epsilon := epsilon) Lambda Gamma
        (composedUnionTrajectory hd positive Lambda Gamma molecules initial) (query initial)
        (molecules.edgeParticlePair firstEdge secondEdge) = true} volume := by
  obtain ⟨_firstPhases, firstTimes, _firstPhaseMeasurable, firstMeasurable, firstReads⟩ :=
    exists_measurable_actualMolecule_edgePhases_and_eventTimes hd positive Lambda Gamma tau molecules.first
  obtain ⟨_secondPhases, secondTimes, _secondPhaseMeasurable, secondMeasurable, secondReads⟩ :=
    exists_measurable_actualMolecule_edgePhases_and_eventTimes hd positive Lambda Gamma tau molecules.second
  have original : MeasurableSet {initial | actualPairOriginalAtomGate molecules
      (firstTimes initial) (secondTimes initial) (query initial) Lambda Gamma firstEdge secondEdge} :=
    measurableSet_section5PairAtomHistoryGate Identity.equivFin Identity.equivFin
      molecules.first.wellFormed.definition73AtomBranchPresentationFamily
      molecules.second.wellFormed.definition73AtomBranchPresentationFamily
      (fun initial atom => (firstTimes initial atom : ℝ)) (fun initial atom => (secondTimes initial atom : ℝ))
      query (measurable_pi_lambda _ fun atom => ((measurable_pi_apply atom).comp firstMeasurable).coe_nnreal_real)
      (measurable_pi_lambda _ fun atom => ((measurable_pi_apply atom).comp secondMeasurable).coe_nnreal_real)
      queryMeasurable .particleLineCount Lambda Gamma _ _
  have firstBody := nullMeasurableSet_actualTopologicalMoleculeEvent hd positive Lambda Gamma capPositive tau molecules.first
  have secondBody := nullMeasurableSet_actualTopologicalMoleculeEvent hd positive Lambda Gamma capPositive tau molecules.second
  apply ((firstBody.inter secondBody).inter
    (((measurableSet_le queryMeasurable measurable_const).inter original).nullMeasurableSet)).congr
  filter_upwards [ae_actualPairRawGate_iff_originalAtoms hd positive Lambda Gamma tau.1 molecules]
    with initial comparison
  apply propext
  change ((actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1 molecules.first initial ∧
    actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1 molecules.second initial) ∧
    (query initial ≤ tau.1 ∧ actualPairOriginalAtomGate molecules (firstTimes initial) (secondTimes initial)
      (query initial) Lambda Gamma firstEdge secondEdge)) ↔ _
  have reads (context : EdgeContext hd positive Lambda Gamma tau.1 molecules initial) :
      actualPairOriginalAtomGate molecules (firstTimes initial) (secondTimes initial)
        (query initial) Lambda Gamma firstEdge secondEdge ↔
      actualPairOriginalAtomGate molecules context.firstReduction.reduction.events.eventTime
        context.secondReduction.reduction.events.eventTime (query initial) Lambda Gamma firstEdge secondEdge := by
    rw [funext ((firstReads initial context.firstReduction).2),
      funext ((secondReads initial context.secondReduction).2)]
  constructor
  · rintro ⟨⟨⟨firstWitness⟩, ⟨secondWitness⟩⟩, bounded, gate⟩
    let context : EdgeContext hd positive Lambda Gamma tau.1 molecules initial := ⟨firstWitness, secondWitness⟩
    exact ⟨context, bounded, (comparison context _ bounded firstEdge secondEdge).mpr ((reads context).mp gate)⟩
  · rintro ⟨context, bounded, gate⟩
    exact ⟨⟨⟨context.firstReduction⟩, ⟨context.secondReduction⟩⟩, bounded,
      (reads context).mpr ((comparison context _ bounded firstEdge secondEdge).mp gate)⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological

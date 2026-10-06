module

public import Boltzmann.HardSphere.Section5ActualAEMoleculeRelabel
public import Boltzmann.HardSphere.Section5ActualAEComposedRelabel
public import Boltzmann.HardSphere.Section5TopologicalInteractions

/-!
# Relabeling the actual body event and its timed interactions

Reuse the actual subset and composed-trajectory covariance, raw truncation
covariance and reduction-piece uniqueness. Only the body's reduction and
particle reader are transported. Timed contacts are retained for the
original ordered O-contact realization; no Footnote 7 clause is required.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- The actual Definition 5.3 body event is covariant on one input
conull set before all permutations, molecules and closed windows. -/
theorem ae_actualTopologicalMoleculeEvent_relabel
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (sigma : Equiv.Perm (Definition46ParticleLabel N)) (ell : ℕ)
        (M : Definition53OneLayerCMolecule N ell) (tau : ℝ≥0),
        actualTopologicalMoleculeEvent hd positive Lambda Gamma tau
            (definition53RelabelOneLayerCMolecule sigma M) initial ↔
          actualTopologicalMoleculeEvent hd positive Lambda Gamma tau M
            (fun label => initial (sigma label)) := by
  filter_upwards [ae_moleculePartialTrajectory_relabel hd positive Lambda Gamma]
    with initial same
  intro sigma ell M tau
  unfold actualTopologicalMoleculeEvent TopologicalMoleculeEvent
  rw [same sigma ell M]
  constructor
  · rintro ⟨witness⟩
    exact ⟨⟨witness.reduction, witness.particleLines⟩⟩
  · rintro ⟨witness⟩
    exact ⟨⟨witness.reduction, witness.particleLines⟩⟩

private theorem witnessPieceTimes_relabel
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (M : Definition53OneLayerCMolecule N ell)
    {gamma delta : RawTrajectory d M.data.incidence.lineCount}
    (same : delta = gamma)
    (source : TopologicalMoleculeWitness (epsilon := epsilon) tau M gamma)
    (target : TopologicalMoleculeWitness (epsilon := epsilon) tau
      (definition53RelabelOneLayerCMolecule sigma M) delta)
    (edge : M.data.incidence.Edge) :
    (source.reduction.segmentPieceEquiv (M.data.incidence.maximalOvSegmentOf edge)).1.times =
      (target.reduction.segmentPieceEquiv (M.data.incidence.maximalOvSegmentOf edge)).1.times := by
  cases same
  exact congrArg (fun piece => piece.1.times)
    (definition53Reduction_edgePiece_eq M.wellFormed source.particleLines target.particleLines edge)

private theorem ae_edgeEvents_relabel
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (sigma : Equiv.Perm (Definition46ParticleLabel N)) (ell : ℕ)
        (molecules : Definition53DisjointMoleculePair N ell) (tau : ℝ≥0)
        (source : EdgeContext hd positive Lambda Gamma tau molecules
          (fun label => initial (sigma label)))
        (target : EdgeContext hd positive Lambda Gamma tau
          (definition53RelabelDisjointMoleculePair sigma molecules) initial)
        (firstEdge : molecules.first.data.incidence.Edge)
        (secondEdge : molecules.second.data.incidence.Edge),
        (EdgeNoninteraction source firstEdge secondEdge ↔
          EdgeNoninteraction target firstEdge secondEdge) ∧
        (∀ time, EdgePrecollisionAt source firstEdge secondEdge time ↔
          EdgePrecollisionAt target firstEdge secondEdge time) := by
  filter_upwards [ae_moleculePartialTrajectory_relabel hd positive Lambda Gamma,
    ae_composedUnionTrajectory_relabel hd positive Lambda Gamma,
    ae_composedRawCausalGoverningValue_relabel hd positive Lambda Gamma]
    with initial moleculePaths unionPaths gates
  intro sigma ell molecules tau source target firstEdge secondEdge
  have firstTimes := witnessPieceTimes_relabel sigma molecules.first
    (moleculePaths sigma ell molecules.first) source.firstReduction target.firstReduction firstEdge
  have secondTimes := witnessPieceTimes_relabel sigma molecules.second
    (moleculePaths sigma ell molecules.second) source.secondReduction target.secondReduction secondEdge
  change (source.firstEdgePiece firstEdge).times = (target.firstEdgePiece firstEdge).times at firstTimes
  change (source.secondEdgePiece secondEdge).times = (target.secondEdgePiece secondEdge).times at secondTimes
  have contacts (time : ℝ≥0) :
      EdgePrecollisionAt source firstEdge secondEdge time ↔
        EdgePrecollisionAt target firstEdge secondEdge time := by
    have physical := (unionPaths sigma ell molecules).particlePairPrecollisionalAt_iff
      epsilon time (molecules.edgeParticlePair firstEdge secondEdge)
    rw [definition53RelabelDisjointMoleculePair_edgeParticlePair] at physical
    unfold EdgePrecollisionAt
    rw [firstTimes, secondTimes]
    exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl physical))
  refine ⟨?_, contacts⟩
  unfold EdgeNoninteraction NoOverlap TruncatedOverlap
  apply or_congr
  · exact forall_congr' (fun time => not_congr (contacts time))
  · apply exists_congr
    intro time
    exact and_congr (contacts time)
      (by rw [gates sigma ell molecules time firstEdge secondEdge])

/-- Timed interactions on genuine body contexts are covariant on one
input conull set before all ambient permutations, pairs and contact times. -/
theorem ae_exists_interaction_contact_relabel
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (sigma : Equiv.Perm (Definition46ParticleLabel N)) (ell : ℕ)
        (molecules : Definition53DisjointMoleculePair N ell) (tau : ℝ≥0)
        (firstEdge : molecules.first.data.incidence.Edge)
        (secondEdge : molecules.second.data.incidence.Edge) (time : ℝ≥0),
        (∃ source : EdgeContext hd positive Lambda Gamma tau molecules
          (fun label => initial (sigma label)),
          EdgeInteraction source firstEdge secondEdge ∧
            EdgePrecollisionAt source firstEdge secondEdge time) ↔
        (∃ target : EdgeContext hd positive Lambda Gamma tau
          (definition53RelabelDisjointMoleculePair sigma molecules) initial,
          EdgeInteraction target firstEdge secondEdge ∧
            EdgePrecollisionAt target firstEdge secondEdge time) := by
  filter_upwards [ae_actualTopologicalMoleculeEvent_relabel hd positive Lambda Gamma,
    ae_edgeEvents_relabel hd positive Lambda Gamma] with initial events interactions
  intro sigma ell molecules tau firstEdge secondEdge time
  constructor
  · rintro ⟨source, interaction, contact⟩
    obtain ⟨first⟩ := (events sigma ell molecules.first tau).mpr ⟨source.firstReduction⟩
    obtain ⟨second⟩ := (events sigma ell molecules.second tau).mpr ⟨source.secondReduction⟩
    let target : EdgeContext hd positive Lambda Gamma tau
        (definition53RelabelDisjointMoleculePair sigma molecules) initial := ⟨first, second⟩
    have same := interactions sigma ell molecules tau source target firstEdge secondEdge
    exact ⟨target, (not_congr same.1).mp interaction, (same.2 time).mp contact⟩
  · rintro ⟨target, interaction, contact⟩
    obtain ⟨first⟩ := (events sigma ell molecules.first tau).mp ⟨target.firstReduction⟩
    obtain ⟨second⟩ := (events sigma ell molecules.second tau).mp ⟨target.secondReduction⟩
    let source : EdgeContext hd positive Lambda Gamma tau molecules
        (fun label => initial (sigma label)) := ⟨first, second⟩
    have same := interactions sigma ell molecules tau source target firstEdge secondEdge
    exact ⟨source, (not_congr same.1).mpr interaction, (same.2 time).mpr contact⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological

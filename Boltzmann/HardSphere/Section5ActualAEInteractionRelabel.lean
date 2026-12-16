module

public import Boltzmann.HardSphere.Section5ActualAEMoleculeRelabel
public import Boltzmann.HardSphere.Section5ActualAEComposedRelabel

/-!
# The actual edge-interaction event under physical relabeling

Both original component events, complete maximal-piece time carriers,
physical contacts and the actual raw truncation Boolean are transported.
The existential event uses genuine actual EdgeContext witnesses and keeps
its false value when either component event is absent. Independent witness
choices are compared by the already proved reduction-piece uniqueness.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

private theorem witnessPieceTimes_relabel
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (M : Definition53OneLayerCMolecule N ell)
    {gamma delta : RawTrajectory d M.data.incidence.lineCount}
    (same : delta = gamma)
    (source : MoleculeReductionWitness (epsilon := epsilon) tau M gamma)
    (target : MoleculeReductionWitness (epsilon := epsilon) tau
      (definition53RelabelOneLayerCMolecule sigma M) delta)
    (edge : M.data.incidence.Edge) :
    (source.reduction.segmentPieceEquiv (M.data.incidence.maximalOvSegmentOf edge)).1.times =
      (target.reduction.segmentPieceEquiv (M.data.incidence.maximalOvSegmentOf edge)).1.times := by
  cases same
  exact congrArg (fun piece => piece.1.times)
    (definition53Reduction_edgePiece_eq M.wellFormed source.particleLines target.particleLines edge)

private theorem ae_edgeNoninteraction_relabel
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
        EdgeNoninteraction source firstEdge secondEdge ↔
          EdgeNoninteraction target firstEdge secondEdge := by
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
  unfold EdgeNoninteraction NoOverlap TruncatedOverlap
  apply or_congr
  · exact forall_congr' (fun time => not_congr (contacts time))
  · apply exists_congr
    intro time
    exact and_congr (contacts time)
      (by rw [gates sigma ell molecules time firstEdge secondEdge])

/-- The genuine existential actual interaction event is covariant on
one full-initial conull set before every permutation, molecule pair,
window and represented edge pair. Both directions construct actual
contexts, retaining the neutral off-component-support case. -/
theorem ae_exists_edgeInteraction_relabel
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (sigma : Equiv.Perm (Definition46ParticleLabel N)) (ell : ℕ)
        (molecules : Definition53DisjointMoleculePair N ell) (tau : ℝ≥0)
        (firstEdge : molecules.first.data.incidence.Edge)
        (secondEdge : molecules.second.data.incidence.Edge),
        (∃ source : EdgeContext hd positive Lambda Gamma tau molecules
          (fun label => initial (sigma label)), EdgeInteraction source firstEdge secondEdge) ↔
        (∃ target : EdgeContext hd positive Lambda Gamma tau
          (definition53RelabelDisjointMoleculePair sigma molecules) initial,
          EdgeInteraction target firstEdge secondEdge) := by
  filter_upwards [ae_actualMoleculeEvent_relabel hd positive Lambda Gamma,
    ae_edgeNoninteraction_relabel hd positive Lambda Gamma] with initial events interactions
  intro sigma ell molecules tau firstEdge secondEdge
  constructor
  · rintro ⟨source, interaction⟩
    obtain ⟨first⟩ := (events sigma ell molecules.first tau).mpr ⟨source.firstReduction⟩
    obtain ⟨second⟩ := (events sigma ell molecules.second tau).mpr ⟨source.secondReduction⟩
    let target : EdgeContext hd positive Lambda Gamma tau
        (definition53RelabelDisjointMoleculePair sigma molecules) initial := ⟨first, second⟩
    refine ⟨target, ?_⟩
    exact (not_congr (interactions sigma ell molecules tau source target firstEdge secondEdge)).mp interaction
  · rintro ⟨target, interaction⟩
    obtain ⟨first⟩ := (events sigma ell molecules.first tau).mp ⟨target.firstReduction⟩
    obtain ⟨second⟩ := (events sigma ell molecules.second tau).mp ⟨target.secondReduction⟩
    let source : EdgeContext hd positive Lambda Gamma tau molecules
        (fun label => initial (sigma label)) := ⟨first, second⟩
    refine ⟨source, ?_⟩
    exact (not_congr (interactions sigma ell molecules tau source target firstEdge secondEdge)).mpr interaction

end
end Boltzmann.HardSphere.Section5ActualAE

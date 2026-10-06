module

public import Boltzmann.HardSphere.Section5ActualAEInteractions
public import Boltzmann.HardSphere.Section5TopologicalClusterAdmissibility
/-! The original Definition 5.3 edge events on exact body reductions.
The same actual composed trajectory, raw truncation test, closed window,
complete original edge carriers and complementary interaction are retained. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section
variable {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (Lambda Gamma : ℕ)

/-- Both actual body reductions, with no ungated Footnote condition. -/
structure EdgeContext (tau : ℝ≥0) (molecules : Definition53DisjointMoleculePair N ell)
    (initial : Definition51FullConfiguration d N) where
  firstReduction : ActualMoleculeWitness hd positive Lambda Gamma tau molecules.first initial
  secondReduction : ActualMoleculeWitness hd positive Lambda Gamma tau molecules.second initial

variable {hd positive Lambda Gamma}

namespace EdgeContext
variable {tau : ℝ≥0} {molecules : Definition53DisjointMoleculePair N ell}
  {initial : Definition51FullConfiguration d N}
  (context : EdgeContext hd positive Lambda Gamma tau molecules initial)

/-- The complete original first-edge maximal piece. -/
def firstEdgePiece (edge : molecules.first.data.incidence.Edge) :=
  (context.firstReduction.reduction.segmentPieceEquiv
    (molecules.first.data.incidence.maximalOvSegmentOf edge)).1

/-- The complete original second-edge maximal piece. -/
def secondEdgePiece (edge : molecules.second.data.incidence.Edge) :=
  (context.secondReduction.reduction.segmentPieceEquiv
    (molecules.second.data.incidence.maximalOvSegmentOf edge)).1
end EdgeContext

variable {tau : ℝ≥0} {molecules : Definition53DisjointMoleculePair N ell}
  {initial : Definition51FullConfiguration d N}

/-- Definition 5.3(3)'s contact, with the closed window and BOTH original
piece carriers. The physical pair is read on the COMPOSED union path. -/
def EdgePrecollisionAt (context : EdgeContext hd positive Lambda Gamma tau molecules initial)
    (firstEdge : molecules.first.data.incidence.Edge)
    (secondEdge : molecules.second.data.incidence.Edge) (time : ℝ≥0) : Prop :=
  time ∈ Set.Icc 0 tau ∧ time ∈ (context.firstEdgePiece firstEdge).times ∧
    time ∈ (context.secondEdgePiece secondEdge).times ∧
    ParticlePairPrecollisionalAt epsilon
      (composedUnionTrajectory hd positive Lambda Gamma molecules initial)
      time (molecules.edgeParticlePair firstEdge secondEdge)

/-- Definition 5.3(3a), with no additional first-contact requirement. -/
def NoOverlap (context : EdgeContext hd positive Lambda Gamma tau molecules initial)
    (firstEdge : molecules.first.data.incidence.Edge)
    (secondEdge : molecules.second.data.incidence.Edge) : Prop :=
  ∀ time, ¬ EdgePrecollisionAt context firstEdge secondEdge time

/-- Definition 5.3(3b), testing particle-count truncation on the SAME
composed prefix, rather than either component or the union evolution. -/
def TruncatedOverlap (context : EdgeContext hd positive Lambda Gamma tau molecules initial)
    (firstEdge : molecules.first.data.incidence.Edge)
    (secondEdge : molecules.second.data.incidence.Edge) : Prop :=
  ∃ time, EdgePrecollisionAt context firstEdge secondEdge time ∧
    rawCausalGoverningValue (epsilon := epsilon) Lambda Gamma
      (composedUnionTrajectory hd positive Lambda Gamma molecules initial)
      time (molecules.edgeParticlePair firstEdge secondEdge) = false

/-- The original disjunction in Definition 5.3(3). -/
def EdgeNoninteraction (context : EdgeContext hd positive Lambda Gamma tau molecules initial)
    (firstEdge : molecules.first.data.incidence.Edge)
    (secondEdge : molecules.second.data.incidence.Edge) : Prop :=
  NoOverlap context firstEdge secondEdge ∨ TruncatedOverlap context firstEdge secondEdge

/-- Remark 5.4's exact logical complement. -/
def EdgeInteraction (context : EdgeContext hd positive Lambda Gamma tau molecules initial)
    (firstEdge : molecules.first.data.incidence.Edge)
    (secondEdge : molecules.second.data.incidence.Edge) : Prop :=
  ¬ EdgeNoninteraction context firstEdge secondEdge

/-- A genuine positive interaction supplies a natural overlap on the exact
pieces; its time is not assumed to be first or unique. -/
theorem EdgeInteraction.naturalOverlap
    {context : EdgeContext hd positive Lambda Gamma tau molecules initial}
    {firstEdge : molecules.first.data.incidence.Edge}
    {secondEdge : molecules.second.data.incidence.Edge}
    (interaction : EdgeInteraction context firstEdge secondEdge) :
    ∃ time, EdgePrecollisionAt context firstEdge secondEdge time := by
  by_contra none
  exact interaction (Or.inl (fun time contact => none ⟨time, contact⟩))

end
end Boltzmann.HardSphere.Section5ActualAE.Topological

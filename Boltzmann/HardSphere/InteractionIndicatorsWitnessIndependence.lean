module

public import Boltzmann.HardSphere.InteractionIndicators

/-!
# Reduction-witness independence of the Definition-5.3 indicators

After the canonical-window repair, the only remaining choice inside a
Definition-5.3 interaction context is the pair of molecule reduction
witnesses, which select the edge time windows of the pre-collision clause.
The paper treats these windows as determined by the trajectory: this is
Remark 3.9's uniqueness of C-molecule topological reductions, which is an
open boundary of this development.

This file states the exact independence law as a named interface and
derives from it that the Definition-5.3(3) noninteraction and interaction
indicators are functions of the shared trajectory data alone.  The law is
proved for every context by
`definition53ReductionWitnessIndependence_proved` in
`ReductionWitnessComparison`; it remains a named interface so consumers
state exactly which independence they use.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
  {rule : Definition51ModifiedEvolutionRule d N epsilon}

/-- The reduction-witness independence law at one disjoint molecule pair
and initial configuration: the Definition-5.3(3) noninteraction event does
not depend on which admissible reduction witnesses the context carries.

This is exactly the time-window content of Remark 3.9's uniqueness of
C-molecule reductions; it is proved outright by
`definition53ReductionWitnessIndependence_proved`. -/
def Definition53ReductionWitnessIndependence
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (molecules : Definition53DisjointMoleculePair N ell)
    (z0 : Definition51FullConfiguration d N) : Prop :=
  ∀ (firstWitness firstWitness' : Definition53MoleculeReductionWitness
      truncated molecules.first z0)
    (secondWitness secondWitness' : Definition53MoleculeReductionWitness
      truncated molecules.second z0)
    (admissible : AdmissibleTrajectory epsilon
      (definition53ComposedUnionTrajectory truncated molecules z0))
    (firstEdge : molecules.first.data.incidence.Edge)
    (secondEdge : molecules.second.data.incidence.Edge),
    Definition53EdgeNoninteraction
        ⟨truncated, molecules, z0, firstWitness, secondWitness, admissible⟩
        firstEdge secondEdge ↔
      Definition53EdgeNoninteraction
        ⟨truncated, molecules, z0, firstWitness', secondWitness', admissible⟩
        firstEdge secondEdge

/-- Under the independence law, the noninteraction indicator is a function
of the shared trajectory data alone. -/
theorem definition53EdgeNoninteractionIndicator_witnessIndependent
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {molecules : Definition53DisjointMoleculePair N ell}
    {z0 : Definition51FullConfiguration d N}
    (independence :
      Definition53ReductionWitnessIndependence truncated molecules z0)
    (firstWitness firstWitness' : Definition53MoleculeReductionWitness
      truncated molecules.first z0)
    (secondWitness secondWitness' : Definition53MoleculeReductionWitness
      truncated molecules.second z0)
    (admissible : AdmissibleTrajectory epsilon
      (definition53ComposedUnionTrajectory truncated molecules z0))
    (firstEdge : molecules.first.data.incidence.Edge)
    (secondEdge : molecules.second.data.incidence.Edge) :
    definition53EdgeNoninteractionIndicator
        ⟨truncated, molecules, z0, firstWitness, secondWitness, admissible⟩
        firstEdge secondEdge =
      definition53EdgeNoninteractionIndicator
        ⟨truncated, molecules, z0, firstWitness', secondWitness', admissible⟩
        firstEdge secondEdge := by
  classical
  unfold definition53EdgeNoninteractionIndicator
  exact if_congr
    (independence firstWitness firstWitness'
      secondWitness secondWitness' admissible firstEdge secondEdge)
    rfl rfl

/-- Under the independence law, the interaction event is a function of the
shared trajectory data alone. -/
theorem definition53EdgeInteraction_witnessIndependent_iff
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {molecules : Definition53DisjointMoleculePair N ell}
    {z0 : Definition51FullConfiguration d N}
    (independence :
      Definition53ReductionWitnessIndependence truncated molecules z0)
    (firstWitness firstWitness' : Definition53MoleculeReductionWitness
      truncated molecules.first z0)
    (secondWitness secondWitness' : Definition53MoleculeReductionWitness
      truncated molecules.second z0)
    (admissible : AdmissibleTrajectory epsilon
      (definition53ComposedUnionTrajectory truncated molecules z0))
    (firstEdge : molecules.first.data.incidence.Edge)
    (secondEdge : molecules.second.data.incidence.Edge) :
    Definition53EdgeInteraction
        ⟨truncated, molecules, z0, firstWitness, secondWitness, admissible⟩
        firstEdge secondEdge ↔
      Definition53EdgeInteraction
        ⟨truncated, molecules, z0, firstWitness', secondWitness', admissible⟩
        firstEdge secondEdge := by
  unfold Definition53EdgeInteraction
  exact not_congr (independence firstWitness firstWitness'
    secondWitness secondWitness' admissible firstEdge secondEdge)

end

end Boltzmann.HardSphere

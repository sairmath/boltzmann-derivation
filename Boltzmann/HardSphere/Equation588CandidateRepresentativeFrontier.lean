module

public import Boltzmann.HardSphere.Equation588CandidateExactLayerEquiv
public import Boltzmann.HardSphere.Equation588CandidateAuxiliaryGraphEquiv
public import Boltzmann.HardSphere.Equation588CandidateClauseD
public import Boltzmann.HardSphere.Equation588CandidateParticleCaps

/-!
# Exact remaining obligations for the equation-(5.88) candidate

Source: corrected Definition 3.20, printed pages 31--32, Definition 5.7,
printed page 41, and the gluing correspondence following equation (5.88),
printed pages 57--58, of the locked v3 paper.

The supplied exact pregluing data and an explicit inherited-label-kernel
certificate yield a labeled candidate. Its complete corrected representative
predicate is equivalent to three remaining conditions: the literal
positive-layer root-set caps, the first piece's bottom initial-link forest,
and all candidate cluster recollision caps. No condition on the right is
asserted for arbitrary pregluing data. This is not equation (5.88), quotient
coherence, reverse coverage, or a summation/integral identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- The already proved component and particle bounds leave exactly the
positive-layer root cardinality caps and cluster recollision caps in the
complete clause-(1a) conjunction. -/
theorem equation588Candidate_allExactClauseA_iff
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) :
    (∀ layer : AtomLayer (equation588CandidateLayerBounds (ell := ell)),
      MoleculeData.ExactDefinition320ClauseAAt (parameters.fParameters ell)
        (equation588CandidateMoleculeData sequence)
        (equation588CandidateMoleculeData_wellFormed sequence) layer) ↔
      (∀ piece : PositiveCumulantLayerIndex ell.1,
        (sequence.roots (equation587CurrentRootIndex piece)).card ≤
          parameters.A piece.1) ∧
      (∀ (layer : AtomLayer (equation588CandidateLayerBounds (ell := ell)))
          (cluster : (equation588CandidateMoleculeData sequence).ExactLayerCluster layer),
        (equation588CandidateMoleculeData sequence).exactLayerClusterRecollisionNumber
          (equation588CandidateMoleculeData_wellFormed sequence) layer cluster ≤
            (parameters.Gamma : ℤ)) := by
  constructor
  · intro hclause
    refine ⟨(equation588Candidate_allParticleCaps_iff sequence).mp
      (fun layer => (hclause layer).1), ?_⟩
    intro layer cluster
    have hrecollision := ((hclause layer).2.2 cluster).2
    change (equation588CandidateMoleculeData sequence).exactLayerClusterRecollisionNumber
      (equation588CandidateMoleculeData_wellFormed sequence) layer cluster ≤
        (parameters.Gamma : ℤ) at hrecollision
    exact hrecollision
  · rintro ⟨hroots, hrecollision⟩
    have hparticle := (equation588Candidate_allParticleCaps_iff sequence).mpr hroots
    intro layer
    refine ⟨hparticle layer, ?_, ?_⟩
    · intro component
      change (equation588CandidateMoleculeData sequence).exactLayerComponentClusterNumber
        layer component < parameters.Lambda layer.1
      exact equation588Candidate_exactLayerComponentClusterNumber_lt
        sequence layer component
    · intro cluster
      constructor
      · change (equation588CandidateMoleculeData sequence).exactLayerClusterParticleNumber
          layer cluster ≤ parameters.Lambda layer.1
        exact equation588Candidate_exactLayerClusterParticleNumber_le
          sequence layer cluster
      · change (equation588CandidateMoleculeData sequence).exactLayerClusterRecollisionNumber
          (equation588CandidateMoleculeData_wellFormed sequence) layer cluster ≤
            (parameters.Gamma : ℤ)
        exact hrecollision layer cluster

/-- Exact remaining obligations for the conditionally labeled candidate.
The root caps range over the positive physical layers, not the zero initial
support index. No condition on the right-hand side is asserted to follow
from arbitrary pregluing data. -/
theorem equation588Candidate_exactIsFRepresentative_iff
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (hkernel : Equation588InheritedLabelKernelExact
      data.toEquation587ExactRegularRepresentativeSequence) :
    MoleculeData.ExactIsFRepresentative (parameters.fParameters ell)
        (equation588CandidateLabeledMolecule
          data.toEquation587ExactRegularRepresentativeSequence hkernel) ↔
      (∀ piece : PositiveCumulantLayerIndex ell.1,
        (data.roots (equation587CurrentRootIndex piece)).card ≤
          parameters.A piece.1) ∧
      (data.pieces (equation588FirstPositiveLayer ell)).1.data.BottomInitialLinkGraphIsForest
        (data.pieces (equation588FirstPositiveLayer ell)).1.wellFormed ∧
      (∀ (layer : AtomLayer (equation588CandidateLayerBounds (ell := ell)))
          (cluster : (equation588CandidateMoleculeData
            data.toEquation587ExactRegularRepresentativeSequence).ExactLayerCluster layer),
        (equation588CandidateMoleculeData
          data.toEquation587ExactRegularRepresentativeSequence).exactLayerClusterRecollisionNumber
          (equation588CandidateMoleculeData_wellFormed
            data.toEquation587ExactRegularRepresentativeSequence) layer cluster ≤
              (parameters.Gamma : ℤ)) := by
  let sequence := data.toEquation587ExactRegularRepresentativeSequence
  constructor
  · intro hrepresentative
    rcases hrepresentative with
      ⟨_hlower, _hupper, _hlifespan, hclauseA, _hclauseB, hclauseC, _hclauseD⟩
    have hremainingA :=
      (equation588Candidate_allExactClauseA_iff sequence).mp hclauseA
    exact ⟨hremainingA.1,
      (equation588Candidate_exactDefinition320ClauseC_iff sequence).mp hclauseC,
      hremainingA.2⟩
  · rintro ⟨hroots, hforest, hrecollision⟩
    refine ⟨rfl, rfl,
      equation588CandidateMoleculeData_allParticleLinesHaveNonemptyLifespan sequence,
      ?_, ?_, ?_, ?_⟩
    · exact (equation588Candidate_allExactClauseA_iff sequence).mpr
        ⟨hroots, hrecollision⟩
    · exact equation588Candidate_definition320ClauseBAt sequence
    · exact (equation588Candidate_exactDefinition320ClauseC_iff sequence).mpr hforest
    · exact equation588Candidate_definition320ClauseDAt data

end

end Boltzmann.HardSphere

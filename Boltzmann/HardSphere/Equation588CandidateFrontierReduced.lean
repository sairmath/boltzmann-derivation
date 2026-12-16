module

public import Boltzmann.HardSphere.Equation588CandidateRepresentativeFrontier
public import Boltzmann.HardSphere.Equation588CandidateClusterRecollision

/-!
# The equation-(5.88) candidate frontier, with the recollision caps discharged

Locked source: the gluing correspondence following equation (5.88), printed
pages 57-58, and Definition 3.20(1a), printed page 31, of the locked v3 paper.

`equation588Candidate_exactIsFRepresentative_iff` reduces the corrected
regular representative predicate of the equation-(5.88) candidate to three
conditions: the literal positive-layer root cardinality caps, the first
piece's bottom initial-link forest, and all candidate cluster recollision
caps.

The third of these is already a theorem:
`equation588Candidate_exactLayerClusterRecollisionNumber_le` proves it for
every candidate layer and every cluster, with no hypothesis, by transporting
each candidate cluster to the selected piece cluster it comes from and reading
that piece's own Definition-5.7 recollision cap.  The frontier module does not
import it, so the condition is still carried there.  This file connects the
two and, for supplied pregluing data and the explicit inherited-label-kernel
certificate, restates the representative criterion with root caps and the
first-piece bottom initial-link forest remaining. The kernel certificate
itself is not constructed or discharged here.

Both remaining conditions are properties the equation-(5.87) index set has to
supply, not properties of a piece: `Definition57ExactCommonRepresentativeConditionsAtRoot`
contains neither a root cardinality cap nor an initial-link forest clause, and
`Equation588ExactRegularPregluingData` adds only the first piece's
initial-link label support.

This is not equation (5.88), quotient coherence, reverse coverage, injectivity
of the gluing map, or a summation or integral identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- The complete clause (1a) of the candidate is equivalent to the literal
positive-layer root cardinality caps alone. -/
theorem equation588Candidate_allExactClauseA_iff_rootCaps
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) :
    (∀ layer : AtomLayer (equation588CandidateLayerBounds (ell := ell)),
      MoleculeData.ExactDefinition320ClauseAAt (parameters.fParameters ell)
        (equation588CandidateMoleculeData sequence)
        (equation588CandidateMoleculeData_wellFormed sequence) layer) ↔
      ∀ piece : PositiveCumulantLayerIndex ell.1,
        (sequence.roots (equation587CurrentRootIndex piece)).card ≤
          parameters.A piece.1 := by
  rw [equation588Candidate_allExactClauseA_iff sequence]
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, equation588Candidate_exactLayerClusterRecollisionNumber_le sequence⟩

/-- **The equation-(5.88) candidate frontier with two conditions.**  The
corrected regular representative predicate of the candidate is equivalent to
the literal positive-layer root cardinality caps together with the first
piece's bottom initial-link forest. -/
theorem equation588Candidate_exactIsFRepresentative_iff_rootCaps_and_forest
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
        (data.pieces (equation588FirstPositiveLayer ell)).1.wellFormed := by
  rw [equation588Candidate_exactIsFRepresentative_iff data hkernel]
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · exact fun h => ⟨h.1, h.2,
      equation588Candidate_exactLayerClusterRecollisionNumber_le
        data.toEquation587ExactRegularRepresentativeSequence⟩

/-- Supplying the two remaining conditions makes the candidate a corrected
regular representative. -/
theorem equation588Candidate_exactIsFRepresentative_of_rootCaps_and_forest
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (hkernel : Equation588InheritedLabelKernelExact
      data.toEquation587ExactRegularRepresentativeSequence)
    (hroots : ∀ piece : PositiveCumulantLayerIndex ell.1,
      (data.roots (equation587CurrentRootIndex piece)).card ≤ parameters.A piece.1)
    (hforest :
      (data.pieces (equation588FirstPositiveLayer ell)).1.data.BottomInitialLinkGraphIsForest
        (data.pieces (equation588FirstPositiveLayer ell)).1.wellFormed) :
    MoleculeData.ExactIsFRepresentative (parameters.fParameters ell)
      (equation588CandidateLabeledMolecule
        data.toEquation587ExactRegularRepresentativeSequence hkernel) :=
  (equation588Candidate_exactIsFRepresentative_iff_rootCaps_and_forest data hkernel).mpr
    ⟨hroots, hforest⟩

end

end Boltzmann.HardSphere

module

public import Boltzmann.HardSphere.Equation588CandidateClusterRecollision
public import Boltzmann.HardSphere.Equation588CandidateRepresentativeFrontier
public import Boltzmann.Molecule.Proposition325SourceExactFRootFiberEnumerationBoundary

/-!
# Conditional exact root-fiber construction for equation (5.88)

Source: complete Definition 3.20, printed pages 31--32, the prescribed root
fiber in equation (3.17), printed page 34, and the correspondence following
equation (5.88), printed page 58, of the locked v3 paper.

The proved source recollision bounds remove the corresponding premise from
the earlier representative frontier. Under exact pregluing data and the
explicit inherited-label kernel, the complete candidate representative
predicate is now equivalent to positive-layer literal root caps and the
first-piece bottom initial-link forest. Supplied certificates construct a
member of the exact prescribed root fiber H, with a literal quotient-class
naming law. No universal existence, quotient coherence, reverse coverage,
finite enumeration, or sum/integral identity is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

theorem equation588Candidate_allExactClauseA_iff_sourceRootCaps
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) :
    (∀ layer : AtomLayer (equation588CandidateLayerBounds (ell := ell)),
      MoleculeData.ExactDefinition320ClauseAAt (parameters.fParameters ell)
        (equation588CandidateMoleculeData sequence)
        (equation588CandidateMoleculeData_wellFormed sequence) layer) ↔
      ∀ piece : PositiveCumulantLayerIndex ell.1,
        (sequence.roots (equation587CurrentRootIndex piece)).card ≤
          parameters.A piece.1 := by
  constructor
  · intro hclause
    exact ((equation588Candidate_allExactClauseA_iff sequence).mp hclause).1
  · intro hroots
    exact (equation588Candidate_allExactClauseA_iff sequence).mpr
      ⟨hroots, equation588Candidate_exactLayerClusterRecollisionNumber_le sequence⟩

theorem equation588Candidate_exactIsFRepresentative_iff_rootCaps_and_firstForest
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
  constructor
  · intro hrepresentative
    have hremaining :=
      (equation588Candidate_exactIsFRepresentative_iff data hkernel).mp hrepresentative
    exact ⟨hremaining.1, hremaining.2.1⟩
  · rintro ⟨hroots, hforest⟩
    exact (equation588Candidate_exactIsFRepresentative_iff data hkernel).mpr
      ⟨hroots, hforest, equation588Candidate_exactLayerClusterRecollisionNumber_le
        data.toEquation587ExactRegularRepresentativeSequence⟩

/-- The exact candidate representative supplies a member of the prescribed
literal root fiber, under the retained source root-cap and first-forest
premises.  This constructor asserts no quotient coherence or injectivity. -/
def equation588CandidateSourceExactFRootFiber
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (hkernel : Equation588InheritedLabelKernelExact
      data.toEquation587ExactRegularRepresentativeSequence)
    (hroots : ∀ piece : PositiveCumulantLayerIndex ell.1,
      (data.roots (equation587CurrentRootIndex piece)).card ≤
        parameters.A piece.1)
    (hforest :
      (data.pieces (equation588FirstPositiveLayer ell)).1.data.BottomInitialLinkGraphIsForest
        (data.pieces (equation588FirstPositiveLayer ell)).1.wellFormed) :
    Proposition325SourceExactFRootFiber parameters ell H :=
  ⟨Quotient.mk _
    ⟨equation588CandidateLabeledMolecule
        data.toEquation587ExactRegularRepresentativeSequence hkernel,
      (equation588Candidate_exactIsFRepresentative_iff_rootCaps_and_firstForest
        data hkernel).mpr ⟨hroots, hforest⟩⟩,
    equation588CandidateLabeledMolecule_rootLabelSet_eq
      data.toEquation587ExactRegularRepresentativeSequence hkernel⟩

/-- The inserted class is literally the quotient class of the candidate;
the root-fiber restriction changes no representative or root labels. -/
@[simp] theorem equation588CandidateSourceExactFRootFiber_class
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (hkernel : Equation588InheritedLabelKernelExact
      data.toEquation587ExactRegularRepresentativeSequence)
    (hroots : ∀ piece : PositiveCumulantLayerIndex ell.1,
      (data.roots (equation587CurrentRootIndex piece)).card ≤
        parameters.A piece.1)
    (hforest :
      (data.pieces (equation588FirstPositiveLayer ell)).1.data.BottomInitialLinkGraphIsForest
        (data.pieces (equation588FirstPositiveLayer ell)).1.wellFormed) :
    (equation588CandidateSourceExactFRootFiber data hkernel hroots hforest).1 =
      (Quotient.mk _
        ⟨equation588CandidateLabeledMolecule
            data.toEquation587ExactRegularRepresentativeSequence hkernel,
          (equation588Candidate_exactIsFRepresentative_iff_rootCaps_and_firstForest
            data hkernel).mpr ⟨hroots, hforest⟩⟩ :
          ExactDefinition320F (parameters.fParameters ell)) := rfl

end

end Boltzmann.HardSphere

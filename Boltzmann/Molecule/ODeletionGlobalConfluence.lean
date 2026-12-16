module

public import Boltzmann.Molecule.ODeletionOverlappingPeakConfluence

/-!
# Global confluence of complete O-deletion

Exact same-atom target comparison and the classified distinct-atom squares
make complete O-deletion line-coherently confluent without any fullness or
normalization-existence premise.  The proof transports complete chains across
source isomorphisms and commutes one deletion through a complete chain by
well-founded recursion on the number of O-atoms.

This theorem compares complete deletion chains that are already supplied. It
does not construct such a chain for an arbitrary source, and therefore does
not assert normalization existence.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

private structure AllODeletionSourceIsoTransportWitness
    {source renamed target : MoleculeData}
    (sourceIso : MoleculeDataIso source renamed)
    (deletion : AllODeletion renamed target) where
  transportedTarget : MoleculeData
  transported : AllODeletion source transportedTarget
  targetIso : MoleculeDataIso transportedTarget target
  lineEquiv_map : ∀ line : source.incidence.Line,
    targetIso.incidenceIso.lineEquiv (transported.lineEquiv line) =
      deletion.lineEquiv (sourceIso.incidenceIso.lineEquiv line)

private noncomputable def transportAllODeletionSourceIso
    {source renamed target : MoleculeData}
    (sourceIso : MoleculeDataIso source renamed)
    (deletion : AllODeletion renamed target) :
    AllODeletionSourceIsoTransportWitness sourceIso deletion := by
  cases deletion with
  | done data wellFormed isCMolecule =>
      exact {
        transportedTarget := source
        transported := AllODeletion.done source
          (sourceIso.symm.wellFormed wellFormed)
          (sourceIso.incidenceIso.symm.isCMolecule isCMolecule)
        targetIso := sourceIso
        lineEquiv_map := fun _ ↦ rfl
      }
  | @step _ middle _ first rest =>
      exact {
        transportedTarget := target
        transported := AllODeletion.step
          (first.precomposeSourceIso sourceIso.symm) rest
        targetIso := MoleculeDataIso.refl target
        lineEquiv_map := by
          intro line
          change
            rest.lineEquiv
                ((first.precomposeSourceIso sourceIso.symm).lineEquiv line) =
              rest.lineEquiv
                (first.lineEquiv
                  (sourceIso.incidenceIso.lineEquiv line))
          apply congrArg rest.lineEquiv
          rw [ODeletion.precomposeSourceIso_lineEquiv_apply]
          change first.lineEquiv
              (sourceIso.incidenceIso.lineEquiv.symm.symm line) = _
          rw [Equiv.symm_symm]
      }

private structure ODeletionCompleteChainCommuteWitness
    {source left target : MoleculeData}
    (first : ODeletion source left)
    (second : AllODeletion source target) where
  completionTarget : MoleculeData
  completion : AllODeletion left completionTarget
  targetIso : MoleculeDataIso completionTarget target
  lineEquiv_map : ∀ line : source.incidence.Line,
    targetIso.incidenceIso.lineEquiv
        (completion.lineEquiv (first.lineEquiv line)) =
      second.lineEquiv line

private noncomputable def assembleDistinctPeakCommute
    {source left right leftAfter rightAfter target : MoleculeData}
    (first : ODeletion source left)
    (secondStep : ODeletion source right)
    (leftResidual : ODeletion left leftAfter)
    (rightResidual : ODeletion right rightAfter)
    (squareIso : MoleculeDataIso leftAfter rightAfter)
    (squareLine : ∀ line : source.incidence.Line,
      squareIso.incidenceIso.lineEquiv
          (leftResidual.lineEquiv (first.lineEquiv line)) =
        rightResidual.lineEquiv (secondStep.lineEquiv line))
    (secondRest : AllODeletion right target)
    (recursive : ODeletionCompleteChainCommuteWitness
      rightResidual secondRest) :
    ODeletionCompleteChainCommuteWitness first
      (AllODeletion.step secondStep secondRest) := by
  let transported := transportAllODeletionSourceIso
    squareIso recursive.completion
  exact {
    completionTarget := transported.transportedTarget
    completion := AllODeletion.step leftResidual transported.transported
    targetIso := transported.targetIso.trans recursive.targetIso
    lineEquiv_map := by
      intro line
      change recursive.targetIso.incidenceIso.lineEquiv
          (transported.targetIso.incidenceIso.lineEquiv
            (transported.transported.lineEquiv
              (leftResidual.lineEquiv (first.lineEquiv line)))) =
        secondRest.lineEquiv (secondStep.lineEquiv line)
      rw [transported.lineEquiv_map
        (leftResidual.lineEquiv (first.lineEquiv line))]
      rw [squareLine line]
      exact recursive.lineEquiv_map (secondStep.lineEquiv line)
  }

private theorem oDeletion_commute_completeChain
    {source left target : MoleculeData}
    (first : ODeletion source left)
    (second : AllODeletion source target) :
    Nonempty (ODeletionCompleteChainCommuteWitness first second) := by
  cases second with
  | done data wellFormed isCMolecule =>
      exact False.elim
        ((IsCMolecule.not_oDeletion isCMolecule).false first)
  | @step _ right target secondStep secondRest =>
      by_cases atomEq : first.site.atom = secondStep.site.atom
      · let immediateIso := first.sameAtomTargetIso secondStep atomEq
        let transported := transportAllODeletionSourceIso
          immediateIso secondRest
        exact ⟨{
          completionTarget := transported.transportedTarget
          completion := transported.transported
          targetIso := transported.targetIso
          lineEquiv_map := by
            intro line
            change transported.targetIso.incidenceIso.lineEquiv
                (transported.transported.lineEquiv
                  (first.lineEquiv line)) =
              secondRest.lineEquiv (secondStep.lineEquiv line)
            rw [transported.lineEquiv_map (first.lineEquiv line)]
            rw [first.sameAtomTargetIso_lineEquiv_map
              secondStep atomEq line]
        }⟩
      · by_cases disjoint : Disjoint
          first.site.removedEdges secondStep.site.removedEdges
        · rcases ODeletionEdgeDisjointSecondSteps.nonempty
            first secondStep disjoint with ⟨steps⟩
          rcases oDeletion_commute_completeChain
              steps.deleteFirst secondRest with ⟨recursive⟩
          exact ⟨assembleDistinctPeakCommute
            first secondStep steps.deleteSecond steps.deleteFirst
            (steps.finalTargetIso first secondStep disjoint)
            (steps.finalTargetIso_lineEquiv_composite_map
              first secondStep disjoint)
            secondRest recursive⟩
        · have overlapNonempty :
              (first.site.removedEdges ∩
                secondStep.site.removedEdges).Nonempty := by
            by_contra notNonempty
            apply disjoint
            rw [Finset.disjoint_left]
            intro edge firstMem secondMem
            exact notNonempty
              ⟨edge, Finset.mem_inter.mpr ⟨firstMem, secondMem⟩⟩
          let shape := ODeletionSite.overlapShape_of_nonempty
            first.sourceWellFormed.linePathWellFormed
            first.sourceWellFormed.parentAcyclic
            first.site secondStep.site atomEq overlapNonempty
          let steps := canonicalODeletionDistinctAtomSecondStepsOfDeletions
            first secondStep atomEq
          rcases oDeletion_commute_completeChain
              steps.deleteFirst.deletion secondRest with ⟨recursive⟩
          exact ⟨assembleDistinctPeakCommute
            first secondStep
            steps.deleteSecond.deletion steps.deleteFirst.deletion
            (steps.finalTargetIso (shape.finalCoherence steps))
            (steps.finalTargetIso_lineEquiv_composite_map
              (shape.finalCoherence steps))
            secondRest recursive⟩
termination_by Fintype.card source.incidence.OAtom
decreasing_by
  · exact secondStep.card_targetOAtom_lt_source
  · exact secondStep.card_targetOAtom_lt_source

private theorem allODeletion_sameSource_isoNormalForm
    {source firstTarget secondTarget : MoleculeData}
    (first : AllODeletion source firstTarget)
    (second : AllODeletion source secondTarget) :
    Nonempty (AllODeletionIsoNormalFormWitness
      (MoleculeDataIso.refl source) first second) := by
  cases first with
  | done data wellFormed isCMolecule =>
      cases second with
      | done =>
          exact ⟨{
            targetIso := MoleculeDataIso.refl source
            lineEquiv_map := fun _ ↦ rfl
          }⟩
      | step deletion rest =>
          exact False.elim
            ((IsCMolecule.not_oDeletion isCMolecule).false deletion)
  | @step _ left firstTarget firstStep firstRest =>
      rcases oDeletion_commute_completeChain firstStep second with
        ⟨commute⟩
      rcases allODeletion_sameSource_isoNormalForm
          firstRest commute.completion with ⟨recursive⟩
      exact ⟨{
        targetIso := recursive.targetIso.trans commute.targetIso
        lineEquiv_map := by
          intro line
          change commute.targetIso.incidenceIso.lineEquiv
              (recursive.targetIso.incidenceIso.lineEquiv
                (firstRest.lineEquiv (firstStep.lineEquiv line))) =
            second.lineEquiv line
          rw [recursive.lineEquiv_map (firstStep.lineEquiv line)]
          change commute.targetIso.incidenceIso.lineEquiv
              (commute.completion.lineEquiv
                (firstStep.lineEquiv line)) =
            second.lineEquiv line
          exact commute.lineEquiv_map line
      }⟩
termination_by Fintype.card source.incidence.OAtom
decreasing_by
  exact firstStep.card_targetOAtom_lt_source

/-- Every pair of complete O-deletion chains from isomorphic sources has an
exact terminal molecule-data isomorphism commuting with the inherited
particle-line maps. -/
theorem allODeletionIsoNormalFormCriterion_proved :
    AllODeletionIsoNormalFormCriterion := by
  intro firstSource secondSource firstTarget secondTarget sourceIso
    first second
  let transported := transportAllODeletionSourceIso sourceIso second
  rcases allODeletion_sameSource_isoNormalForm
      first transported.transported with ⟨sameSource⟩
  exact ⟨{
    targetIso := sameSource.targetIso.trans transported.targetIso
    lineEquiv_map := by
      intro line
      change transported.targetIso.incidenceIso.lineEquiv
          (sameSource.targetIso.incidenceIso.lineEquiv
            (first.lineEquiv line)) =
        second.lineEquiv (sourceIso.incidenceIso.lineEquiv line)
      rw [sameSource.lineEquiv_map line]
      exact transported.lineEquiv_map line
  }⟩

end

end Boltzmann.Molecule

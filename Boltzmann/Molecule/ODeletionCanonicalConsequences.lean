module

public import Boltzmann.Molecule.ODeletionAtSiteCanonicalConstruction
public import Boltzmann.Molecule.ODeletionAutomaticNormalization

/-!
# Consequences of canonical site-indexed O-deletion

Canonical site-indexed deletion makes every splice-admissible site available
without a separate existence premise.  This yields unrestricted second steps
for edge-disjoint peaks and removes site existence from the existing global
conditional diamond theorem.

Complete normalization and unconditional confluence remain restricted to full
sources.  General well-formed molecule data may contain fixed ends, while the
current Definition 3.10 splice relation covers only bonds and free ends.
Fullness rules out those fixed ends and is preserved by every certified
deletion.  The full-source criteria below therefore state exactly the
normalization and confluence consequences supported by the current relation.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

/-- Every full well-formed molecule has a complete Definition 3.11
O-deletion result. -/
theorem allODeletedCMolecule_nonempty_full :
    ∀ data : MoleculeData, data.WellFormed → data.IsFull →
      Nonempty (AllODeletedCMolecule data) :=
  allODeletedCMolecule_nonempty_of_atSiteExistence_full
    oDeletionAtSiteExistenceCriterion_proved

/-- Canonical site-indexed deletion supplies both orders of every
edge-disjoint local peak. -/
theorem ODeletionEdgeDisjointSecondSteps.nonempty
    {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget)
    (disjoint : Disjoint first.site.removedEdges second.site.removedEdges) :
    Nonempty (ODeletionEdgeDisjointSecondSteps first second disjoint) :=
  ODeletionEdgeDisjointSecondSteps.nonempty_of_atSiteExistenceCriterion
    oDeletionAtSiteExistenceCriterion_proved first second disjoint

/-- Canonical site deletion removes the site-existence and disjoint-second-step
premises from the global reduction theorem.  Normalization of every
well-formed molecule remains an explicit hypothesis. -/
theorem
    oDeletionLineCoherentTerminalDiamondCriterion_of_normalization_and_overlapping_distinct_atoms
    (normalization : ∀ data : MoleculeData,
      data.WellFormed → Nonempty (AllODeletedCMolecule data))
    (overlappingDistinctAtoms : ∀
      {source firstTarget secondTarget : MoleculeData}
      (first : ODeletion source firstTarget)
      (second : ODeletion source secondTarget),
      first.site.atom ≠ second.site.atom →
      ¬ Disjoint first.site.removedEdges second.site.removedEdges →
      Nonempty (ODeletionLineCoherentTerminalDiamondWitness first second)) :
    ODeletionLineCoherentTerminalDiamondCriterion :=
  oDeletionLineCoherentTerminalDiamondCriterion_of_atSiteExistence
    normalization oDeletionAtSiteExistenceCriterion_proved
      overlappingDistinctAtoms

/-- The local line-coherent terminal-diamond criterion restricted to full
sources.  The unrestricted criterion is stronger because a well-formed source
may contain fixed ends unsupported by the current splice relation. -/
def ODeletionFullSourceLineCoherentTerminalDiamondCriterion : Prop :=
  ∀ {source firstTarget secondTarget : MoleculeData}
    (first : ODeletion source firstTarget)
    (second : ODeletion source secondTarget),
    source.IsFull →
      Nonempty (ODeletionLineCoherentTerminalDiamondWitness first second)

/-- On full sources, canonical site deletion and automatic normalization
reduce the complete local line-coherent criterion to overlapping peaks at
distinct O-atoms. -/
theorem
    oDeletionFullSourceLineCoherentTerminalDiamondCriterion_of_overlapping_distinct_atoms
    (overlappingDistinctAtoms : ∀
      {source firstTarget secondTarget : MoleculeData}
      (first : ODeletion source firstTarget)
      (second : ODeletion source secondTarget),
      source.IsFull →
      first.site.atom ≠ second.site.atom →
      ¬ Disjoint first.site.removedEdges second.site.removedEdges →
      Nonempty (ODeletionLineCoherentTerminalDiamondWitness first second)) :
    ODeletionFullSourceLineCoherentTerminalDiamondCriterion := by
  intro source firstTarget secondTarget first second sourceFull
  by_cases atomEq : first.site.atom = second.site.atom
  · rcases allODeletedCMolecule_nonempty_full firstTarget
      first.targetWellFormed (first.target_isFull sourceFull) with
      ⟨completion⟩
    exact ⟨.of_same_atom first second atomEq completion.deletion⟩
  · by_cases disjoint :
        Disjoint first.site.removedEdges second.site.removedEdges
    · rcases ODeletionEdgeDisjointSecondSteps.nonempty
        first second disjoint with ⟨steps⟩
      have leftTargetFull : steps.leftTarget.IsFull :=
        steps.deleteSecond.target_isFull (first.target_isFull sourceFull)
      exact oDeletionLineCoherentTerminalDiamond_of_edge_disjoint_second_steps
        first second disjoint steps
          (allODeletedCMolecule_nonempty_full steps.leftTarget
            steps.deleteSecond.targetWellFormed leftTargetFull)
    · exact overlappingDistinctAtoms first second sourceFull atomEq disjoint

private theorem
    allODeletionIsoNormalForm_of_fullSourceLineCoherentTerminalDiamond
    (diamond : ODeletionFullSourceLineCoherentTerminalDiamondCriterion)
    {firstSource secondSource firstTarget secondTarget : MoleculeData}
    (sourceIso : MoleculeDataIso firstSource secondSource)
    (firstSourceFull : firstSource.IsFull)
    (first : AllODeletion firstSource firstTarget)
    (second : AllODeletion secondSource secondTarget) :
    Nonempty (AllODeletionIsoNormalFormWitness sourceIso first second) := by
  cases first with
  | done data wellFormed isCMolecule =>
      cases second with
      | done =>
          exact ⟨{
            targetIso := sourceIso
            lineEquiv_map := fun _ ↦ rfl
          }⟩
      | step deletion rest =>
          have secondIsCMolecule : secondSource.IsCMolecule :=
            sourceIso.incidenceIso.isCMolecule isCMolecule
          exact False.elim
            ((IsCMolecule.not_oDeletion secondIsCMolecule).false deletion)
  | step firstStep firstRest =>
      cases second with
      | done data wellFormed isCMolecule =>
          have firstIsCMolecule : firstSource.IsCMolecule :=
            sourceIso.incidenceIso.symm.isCMolecule isCMolecule
          exact False.elim
            ((IsCMolecule.not_oDeletion firstIsCMolecule).false firstStep)
      | step secondStep secondRest =>
          let transportedFirst := firstStep.precomposeSourceIso sourceIso
          have secondSourceFull : secondSource.IsFull :=
            sourceIso.incidenceIso.isFull firstSourceFull
          rcases diamond transportedFirst secondStep secondSourceFull with
            ⟨middle⟩
          rcases
              allODeletionIsoNormalForm_of_fullSourceLineCoherentTerminalDiamond
                diamond (MoleculeDataIso.refl _)
                (firstStep.target_isFull firstSourceFull) firstRest
                middle.leftCompletion with
            ⟨leftWitness⟩
          rcases
              allODeletionIsoNormalForm_of_fullSourceLineCoherentTerminalDiamond
                diamond (MoleculeDataIso.refl _)
                (secondStep.target_isFull secondSourceFull)
                middle.rightCompletion secondRest with
            ⟨rightWitness⟩
          exact ⟨{
            targetIso :=
              (leftWitness.targetIso.trans middle.targetIso).trans
                rightWitness.targetIso
            lineEquiv_map := fun line ↦ by
              have leftRefl :
                  (MoleculeDataIso.refl _).incidenceIso.lineEquiv
                      (firstStep.lineEquiv line) =
                    firstStep.lineEquiv line :=
                rfl
              have rightRefl :
                  (MoleculeDataIso.refl _).incidenceIso.lineEquiv
                      (secondStep.lineEquiv
                        (sourceIso.incidenceIso.lineEquiv line)) =
                    secondStep.lineEquiv
                      (sourceIso.incidenceIso.lineEquiv line) :=
                rfl
              change
                rightWitness.targetIso.incidenceIso.lineEquiv
                    (middle.targetIso.incidenceIso.lineEquiv
                      (leftWitness.targetIso.incidenceIso.lineEquiv
                        (firstRest.lineEquiv
                          (firstStep.lineEquiv line)))) =
                  secondRest.lineEquiv
                    (secondStep.lineEquiv
                      (sourceIso.incidenceIso.lineEquiv line))
              rw [leftWitness.lineEquiv_map (firstStep.lineEquiv line)]
              rw [leftRefl]
              have hmiddle := middle.lineEquiv_map
                (sourceIso.incidenceIso.lineEquiv line)
              dsimp [transportedFirst] at hmiddle
              rw [sourceIso.incidenceIso.lineEquiv.symm_apply_apply] at hmiddle
              change
                middle.targetIso.incidenceIso.lineEquiv
                    (middle.leftCompletion.lineEquiv
                      (firstStep.lineEquiv line)) =
                  middle.rightCompletion.lineEquiv
                    (secondStep.lineEquiv
                      (sourceIso.incidenceIso.lineEquiv line)) at hmiddle
              rw [hmiddle]
              rw [rightWitness.lineEquiv_map
                (secondStep.lineEquiv
                  (sourceIso.incidenceIso.lineEquiv line))]
              rw [rightRefl]
          }⟩
termination_by Fintype.card firstSource.incidence.OAtom
decreasing_by
  · exact firstStep.card_targetOAtom_lt_source
  · calc
      _ < Fintype.card secondSource.incidence.OAtom :=
        secondStep.card_targetOAtom_lt_source
      _ = Fintype.card firstSource.incidence.OAtom :=
        (Fintype.card_congr sourceIso.incidenceIso.oAtomEquiv).symm

/-- The global line-coherent all-O normal-form criterion restricted to full
sources.  Fullness of an isomorphic second source follows from the source
isomorphism, so only the first source carries an explicit premise. -/
def FullSourceAllODeletionIsoNormalFormCriterion : Prop :=
  ∀ {firstSource secondSource firstTarget secondTarget : MoleculeData}
    (sourceIso : MoleculeDataIso firstSource secondSource),
    firstSource.IsFull →
    (first : AllODeletion firstSource firstTarget) →
    (second : AllODeletion secondSource secondTarget) →
      Nonempty (AllODeletionIsoNormalFormWitness sourceIso first second)

private theorem
    fullSourceAllODeletionIsoNormalFormCriterion_of_localLineCoherentDiamond
    (diamond : ODeletionFullSourceLineCoherentTerminalDiamondCriterion) :
    FullSourceAllODeletionIsoNormalFormCriterion := by
  intro firstSource secondSource firstTarget secondTarget sourceIso sourceFull
    first second
  exact allODeletionIsoNormalForm_of_fullSourceLineCoherentTerminalDiamond
    diamond sourceIso sourceFull first second

/-- For full sources, exact global line-coherent confluence follows solely
from diamonds for overlapping deletions at distinct O-atoms. -/
theorem
    fullSourceAllODeletionIsoNormalFormCriterion_of_overlapping_distinct_atoms
    (overlappingDistinctAtoms : ∀
      {source firstTarget secondTarget : MoleculeData}
      (first : ODeletion source firstTarget)
      (second : ODeletion source secondTarget),
      source.IsFull →
      first.site.atom ≠ second.site.atom →
      ¬ Disjoint first.site.removedEdges second.site.removedEdges →
      Nonempty (ODeletionLineCoherentTerminalDiamondWitness first second)) :
    FullSourceAllODeletionIsoNormalFormCriterion :=
  fullSourceAllODeletionIsoNormalFormCriterion_of_localLineCoherentDiamond
    (oDeletionFullSourceLineCoherentTerminalDiamondCriterion_of_overlapping_distinct_atoms
      overlappingDistinctAtoms)

end

end Boltzmann.Molecule

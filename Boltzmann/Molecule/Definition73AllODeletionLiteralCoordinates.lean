module

public import Boltzmann.Molecule.Definition73ODeletionLiteralBottomWeight
public import Boltzmann.Molecule.Definition73AllODeletionRegularJointDomination
public import Boltzmann.HardSphere.AllODeletionEndLinkTransport
public import Boltzmann.HardSphere.ExactPenroseEquation510ClusterReconstructionMolecule

/-!
# Actual all-O endpoint and physical-coordinate maps

Locked source: arXiv:2408.07818v3, Definitions 3.10--3.11 and 3.22,
printed pages 28--29 and 32--33; Definition 7.3, equations (7.5)--(7.8),
and Definition 8.10 with Proposition 8.13, printed pages 64--73.
The maps and terminal input are constructed from the ACTUAL complete
O-deletion sequence, not from per-step compatibility or integral hypotheses.
Original bottom ends, links, normalized particles, layer values, minus
shifts and the integer epsilon factor are retained. Target fullness and
regularity follow from source data; target choices are not aligned by fiat.
This remains the regular-only all-bottom theory, not unrestricted Delta,
arbitrary fixed-end operators, physical acceptance or full Proposition 8.13.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AllODeletion

open Classical MeasureTheory

noncomputable section

variable {source target : MoleculeData} {d : ℕ}

/-- Fullness propagates through every actual deletion; it is not supplied
again for the terminal C-molecule. -/
theorem target_isFull (deletion : AllODeletion source target)
    (full : source.IsFull) : target.IsFull := by
  induction deletion with
  | done _ _ _ => exact full
  | step first rest ih => exact ih (first.target_isFull full)

/-- Actual original start-layer values are preserved through every dependent cast. -/
theorem startLayer_val_lineEquiv (deletion : AllODeletion source target)
    (line : source.incidence.Line) :
    (target.layers.startLayer (deletion.lineEquiv line)).1 =
      (source.layers.startLayer line).1 := by
  induction deletion with
  | done _ _ _ => rfl
  | @step _ _ target first rest ih =>
      change (target.layers.startLayer (rest.lineEquiv (first.lineEquiv line))).1 = _
      rw [ih, first.startLayer_map, AtomLayer.val_cast]

/-- The bottom chart is the literal composition of the actual endpoint maps. -/
def definition73BottomPhaseMeasurableEquiv (deletion : AllODeletion source target) (d : ℕ) :
    Definition73BottomEndPhaseConfiguration d source.incidence ≃ᵐ
      Definition73BottomEndPhaseConfiguration d target.incidence :=
  MeasurableEquiv.piCongrLeft (fun _ : target.incidence.BottomEnd =>
    Boltzmann.PhasePoint d) deletion.bottomEndEquiv

/-- The actual all-O bottom chart preserves original finite-product volume. -/
theorem measurePreserving_definition73BottomPhaseMeasurableEquiv
    (deletion : AllODeletion source target) (d : ℕ) :
    MeasurePreserving (deletion.definition73BottomPhaseMeasurableEquiv d)
      (volume : Measure (Definition73BottomEndPhaseConfiguration d source.incidence))
      (volume : Measure (Definition73BottomEndPhaseConfiguration d target.incidence)) :=
  volume_measurePreserving_piCongrLeft
    (fun _ : target.incidence.BottomEnd => Boltzmann.PhasePoint d) deletion.bottomEndEquiv

/-- The normalized physical names change only by the explicit equal-count cast. -/
theorem transportNormalizedLineLabeling_apply (deletion : AllODeletion source target)
    (labels : NormalizedLineLabeling source.incidence) (line : source.incidence.Line) :
    deletion.transportNormalizedLineLabeling labels (deletion.lineEquiv line) =
      finCongr deletion.lineCount_eq (labels line) := by
  simp only [transportNormalizedLineLabeling, Equiv.trans_apply, Equiv.symm_apply_apply]

/-- The terminal physical-configuration chart uses precisely the actual particle-count equality. -/
def definition73PhysicalConfigurationMeasurableEquiv
    (deletion : AllODeletion source target) (d : ℕ) :
    Boltzmann.Configuration d source.incidence.lineCount ≃ᵐ
      Boltzmann.Configuration d target.incidence.lineCount :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin target.incidence.lineCount =>
    Boltzmann.PhasePoint d) (finCongr deletion.lineCount_eq)

/-- Every physical particle keeps its original phase under the explicit cast. -/
theorem definition73PhysicalConfigurationMeasurableEquiv_apply
    (deletion : AllODeletion source target)
    (z : Boltzmann.Configuration d source.incidence.lineCount)
    (particle : Fin source.incidence.lineCount) :
    deletion.definition73PhysicalConfigurationMeasurableEquiv d z
        (finCongr deletion.lineCount_eq particle) = z particle :=
  MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : Fin target.incidence.lineCount => Boltzmann.PhasePoint d)
    (finCongr deletion.lineCount_eq) z particle

private theorem transportedBottomValue_of_regular
    (deletion : AllODeletion source target)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (edge : source.incidence.BottomEnd) :
    (deletion.definition73RealAssociatedStateTransport state).1
        (deletion.bottomEndEquiv edge).1 = state.1 edge.1 := by
  induction deletion with
  | done _ _ _ => rfl
  | step first rest ih =>
      let middlePresentations := first.targetWellFormed.definition73AtomBranchPresentationFamily
      have middleRegular := first.all_mem_regularContactStateSet_upperRepresentativePhaseTransport
        presentations middlePresentations epsilon state regular
      change (rest.definition73RealAssociatedStateTransport
        (first.definition73RealAssociatedStateTransport state)).1
          (rest.bottomEndEquiv (first.bottomEndEquiv edge)).1 = _
      rw [ih middlePresentations (first.definition73RealAssociatedStateTransport state)
        middleRegular (first.bottomEndEquiv edge)]
      exact first.upperRepresentativePhaseTransport_bottomEndEquiv_of_regular
        presentations epsilon state regular edge

/-- The actual recursively deleted regular state reads precisely the
original bottom tuple through the derived complete-deletion chart. -/
theorem definition73BottomPhaseRestriction_stateTransport_of_regular
    (deletion : AllODeletion source target)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    definition73BottomEndPhaseRestriction (deletion.definition73RealAssociatedStateTransport state).1 =
      deletion.definition73BottomPhaseMeasurableEquiv d (definition73BottomEndPhaseRestriction state.1) := by
  funext edge
  obtain ⟨original, rfl⟩ := deletion.bottomEndEquiv.surjective edge
  change (deletion.definition73RealAssociatedStateTransport state).1
    (deletion.bottomEndEquiv original).1 = _
  rw [transportedBottomValue_of_regular deletion presentations epsilon state regular original]
  exact (MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : target.incidence.BottomEnd => Boltzmann.PhasePoint d)
    deletion.bottomEndEquiv (definition73BottomEndPhaseRestriction state.1) original).symm

/-- The exact integer epsilon factor remains unchanged through the entire
trace; target fullness follows from the actual source hypothesis. -/
theorem definition73AssociatedEpsilonFactor_eq_of_full
    (deletion : AllODeletion source target) (d : ℕ) (full : source.IsFull) (epsilon : ℝ) :
    definition73AssociatedEpsilonFactor d source.incidence epsilon =
      definition73AssociatedEpsilonFactor d target.incidence epsilon := by
  unfold definition73AssociatedEpsilonFactor
  rw [definition73AssociatedEpsilonExponent_eq_particleLines_of_full d source
      deletion.source_wellFormed full,
    definition73AssociatedEpsilonExponent_eq_particleLines_of_full d target
      deletion.target_wellFormed (deletion.target_isFull full)]
  congr 1
  simpa only [RawIncidence.particleLineNumber, RawIncidence.lineFinset,
    Finset.card_univ, Identity.card] using congrArg
      (fun n : ℕ => -((d - 1 : ℕ) : ℤ) * (n : ℤ)) deletion.lineCount_eq

end

end Boltzmann.Molecule.AllODeletion

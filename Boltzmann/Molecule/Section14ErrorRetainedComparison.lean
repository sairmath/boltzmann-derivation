module

public import Boltzmann.Molecule.Section14ErrorDeletionBackward
public import Boltzmann.Molecule.Section14RootBoundaryBackward
public import Boltzmann.Molecule.Section14ErrorRootVolume

/-!
# Error O-deletion domination at every actual fixed root

Combine the actual backward deletion inequality, root-boundary fiber
identity and native complementary-volume chart. The existing retained
kernels are compared for EVERY supplied root phase. The entire measurable
observable is pulled back by the actual deletion; no new measure or
volume-AE disintegration is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ExactDefinition320TErrorGeneration
open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration RegularJointBackwardAssembly Section14ErrorRootVolume
open scoped ENNReal
noncomputable section

variable {p : MoleculeData.Definition320TParameters} {M : LabeledMolecule}
  (g : ExactDefinition320TErrorGeneration p M) (hasAtom : Nonempty g.source.data.incidence.Atom)

private abbrev errorBoundary := M.section14RootBoundary g.section14_unique_root g.section14_connected g.section14_data.1
private abbrev sourceBoundary := g.source.section14RootBoundary g.source_isExactT.2.2.2.1
  (section14_exact_T_connected g.source_isExactT) hasAtom
private abbrev errorPresentation (atom : M.data.incidence.Atom) :=
  M.section14RootBoundaryPresentationEquiv g.section14_unique_root g.section14_connected g.section14_data.1 atom
private abbrev sourcePresentation (atom : g.source.data.incidence.Atom) :=
  g.source.section14RootBoundaryPresentationEquiv g.source_isExactT.2.2.2.1
    (section14_exact_T_connected g.source_isExactT) hasAtom atom
local notation "E" => errorBoundary g
local notation "S" => sourceBoundary g hasAtom
local notation "EP" => errorPresentation g
local notation "SP" => sourcePresentation g hasAtom

private theorem backward_domination {d : ℕ}
    (errorSchedule : (E).data.incidence.Definition73AtomLinearization)
    (sourceSchedule : (S).data.incidence.Definition73AtomLinearization)
    (errorPresentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (sourcePresentations : g.source.data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon)
    (top : Definition73LinePhaseConfiguration d M.data.incidence) :
    (backwardRegularStateKernel errorSchedule (E).wellFormed.linePathWellFormed
      (fun atom => EP atom (errorPresentations atom)) epsilon top).map
        g.created.creation.definition73RealAssociatedStateTransport ≤
    backwardRegularStateKernel sourceSchedule (S).wellFormed.linePathWellFormed
      (fun atom => SP atom (sourcePresentations atom)) epsilon
        (fun line => top (g.created.creation.lineEquiv.symm line)) := by
  let deletion := g.created.creation
  let transport : Definition73AllEdgeRealAssociatedVariables d (E).data.incidence →
      Definition73AllEdgeRealAssociatedVariables d (S).data.incidence :=
    deletion.definition73RealAssociatedStateTransport
  let es := M.wellFormed.parentAcyclic.definition73AtomLinearization
  let ss := g.source.wellFormed.parentAcyclic.definition73AtomLinearization
  have old := M.section14RootBoundary_backward_eq g.section14_unique_root g.section14_connected
    g.section14_data.1 es errorSchedule errorPresentations positive top
  have new := g.source.section14RootBoundary_backward_eq g.source_isExactT.2.2.2.1
    (section14_exact_T_connected g.source_isExactT) hasAtom ss sourceSchedule sourcePresentations positive
    (fun line => top (deletion.lineEquiv.symm line))
  have bound := deletion.section14_backward_stateTransport_le es ss errorPresentations sourcePresentations positive top
  have mapped := congrArg (fun mu : Measure (Definition73AllEdgeRealAssociatedVariables d (E).data.incidence) =>
    mu.map transport) old
  exact mapped.le.trans (bound.trans new.symm.le)

/-- Actual error-to-source retained comparison for each fixed root value,
keeping the full observable and the actual original deletion map. -/
theorem section14_retained_deletion_lintegral_le {d : ℕ}
    (errorSchedule : (E).data.incidence.Definition73AtomLinearization)
    (sourceSchedule : (S).data.incidence.Definition73AtomLinearization)
    (errorPresentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (sourcePresentations : g.source.data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon) (z : PhasePoint d)
    (Q : Definition73AllEdgeRealAssociatedVariables d g.source.data.incidence → ℝ≥0∞)
    (measurableQ : Measurable Q) :
    (∫⁻ state, Q (g.created.creation.definition73RealAssociatedStateTransport state)
      ∂retainedFixedTopKernel errorSchedule (E).wellFormed.linePathWellFormed
        (fun atom => EP atom (errorPresentations atom)) epsilon (fun _ => z)) ≤
      ∫⁻ state, Q state ∂retainedFixedTopKernel sourceSchedule (S).wellFormed.linePathWellFormed
        (fun atom => SP atom (sourcePresentations atom)) epsilon (fun _ => z) := by
  let deletion := g.created.creation
  let transport : Definition73AllEdgeRealAssociatedVariables d (E).data.incidence →
      Definition73AllEdgeRealAssociatedVariables d (S).data.incidence :=
    deletion.definition73RealAssociatedStateTransport
  have measurableTransport : Measurable transport := deletion.measurable_definition73RealAssociatedStateTransport d
  have measurableTarget : Measurable (Q : Definition73AllEdgeRealAssociatedVariables d (S).data.incidence → ℝ≥0∞) := measurableQ
  have measurablePullback : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d (E).data.incidence =>
      Q (transport state)) := measurableTarget.comp measurableTransport
  change (∫⁻ state, Q (transport state) ∂retainedFixedTopKernel errorSchedule
    (E).wellFormed.linePathWellFormed (fun atom => EP atom (errorPresentations atom)) epsilon (fun _ => z)) ≤ _
  rw [lintegral_retainedFixedTopKernel errorSchedule (E).wellFormed.linePathWellFormed
      (fun atom => EP atom (errorPresentations atom)) epsilon (fun _ => z) measurablePullback,
    lintegral_retainedFixedTopKernel sourceSchedule (S).wellFormed.linePathWellFormed
      (fun atom => SP atom (sourcePresentations atom)) epsilon (fun _ => z) measurableTarget]
  calc
    _ ≤ ∫⁻ other : ComplementTopPhase d (E).wellFormed.linePathWellFormed,
        ∫⁻ state, Q state ∂backwardRegularStateKernel sourceSchedule (S).wellFormed.linePathWellFormed
          (fun atom => SP atom (sourcePresentations atom)) epsilon
          ((topSplit (S).wellFormed.linePathWellFormed).symm
            (fun _ => z, complementPhases g hasAtom d other)) := by
      apply lintegral_mono
      intro other
      have bound := lintegral_mono' (backward_domination g hasAtom errorSchedule sourceSchedule errorPresentations sourcePresentations positive
        ((topSplit (E).wellFormed.linePathWellFormed).symm (fun _ => z, other))) (fun state => le_rfl (a := Q state))
      have tops := Section14ErrorRootVolume.topSplit_transport g hasAtom z other
      have equal := congrArg (fun top => ∫⁻ state, Q state ∂backwardRegularStateKernel
        sourceSchedule (S).wellFormed.linePathWellFormed
        (fun atom => SP atom (sourcePresentations atom)) epsilon top) tops
      exact (lintegral_map measurableTarget measurableTransport).symm.trans_le
        (bound.trans_eq equal)
    _ = _ := (complementPhases_measurePreserving g hasAtom d).lintegral_comp
      (measurableTarget.lintegral_kernel.comp ((topSplit (S).wellFormed.linePathWellFormed).symm.measurable.comp
        (measurable_const.prodMk measurable_id)))

end
end Boltzmann.Molecule.ExactDefinition320TErrorGeneration

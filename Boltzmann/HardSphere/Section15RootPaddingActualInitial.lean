module

public import Boltzmann.HardSphere.Section15RootPaddingActualReduction
public import Boltzmann.HardSphere.CanonicalCollisionWordAssembledIdentity

/-!
# The padded assembly starts at the same original particle phases

Source: arXiv:2408.07818v3, (5.96), Definitions 3.8 and 3.22.
Every core bottom end decodes to the corresponding original physical
bottom end. Every spectator bottom end reads its original initial phase.
The constructed assembly therefore starts at the literal restriction of
the SAME ambient initial configuration, including the missing roots.
No chosen-flow equality or physical indicator is assumed or concluded.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate
noncomputable section
open Classical Boltzmann.Molecule ComponentRestrictionConstruction
open scoped NNReal

private theorem inverse_bottom_edge {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (restriction : ComponentRestrictionRealization source target components)
    (line : target.incidence.Line) :
    (restriction.edgeEquiv.symm
      (restriction.targetWellFormed.lineEndWellFormed.bottomEndOf line).1).1 =
      (restriction.sourceWellFormed.lineEndWellFormed.bottomEndOf
        (restriction.lineEquiv.symm line).1).1 := by
  have mapped := restriction.bottomEndOf_map (restriction.lineEquiv.symm line)
  rw [restriction.lineEquiv.apply_symm_apply] at mapped
  have edgeMapped := congrArg Subtype.val mapped
  rw [restriction.bottomEndEquiv_edge] at edgeMapped
  have decoded := congrArg (fun edge => (restriction.edgeEquiv.symm edge).1) edgeMapped
  rw [restriction.edgeEquiv.symm_apply_apply] at decoded
  exact decoded

private theorem padding_bottom_left {d : ℕ} (M : LabeledMolecule) (ell : ℕ)
    (H : Finset ℕ) (noLinks : M.data.incidence.linkCount = 0)
    (state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence)
    (phases : (section15RootSpectators ell (H \ M.labels.labelSet)).data.incidence.Line → PhasePoint d)
    (line : M.data.incidence.Line) :
    (section15RootPaddingState M ell H noLinks state phases).1
      ((section15RootPadding M ell H noLinks).wellFormed.lineEndWellFormed.bottomEndOf
        (section15RootPaddingLine M ell H noLinks line)).1 =
      state.1 (M.wellFormed.lineEndWellFormed.bottomEndOf line).1 := by
  have bottom := congrArg Subtype.val (RawIncidence.disjointUnion_bottomEndOf_inl
    M.data.incidence (section15RootSpectators ell (H \ M.labels.labelSet)).data.incidence
    M.wellFormed.lineEndWellFormed
    (section15RootSpectators ell (H \ M.labels.labelSet)).wellFormed.lineEndWellFormed line)
  exact (congrArg (section15RootPaddingState M ell H noLinks state phases).1 bottom).trans
    (section15RootPaddingState_original_edge M ell H noLinks state phases _)

private theorem padding_bottom_right {d : ℕ} (M : LabeledMolecule) (ell : ℕ)
    (H : Finset ℕ) (noLinks : M.data.incidence.linkCount = 0)
    (state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence)
    (phases : (section15RootSpectators ell (H \ M.labels.labelSet)).data.incidence.Line → PhasePoint d)
    (line : (section15RootSpectators ell (H \ M.labels.labelSet)).data.incidence.Line) :
    (section15RootPaddingState M ell H noLinks state phases).1
      ((section15RootPadding M ell H noLinks).wellFormed.lineEndWellFormed.bottomEndOf
        (RawIncidence.inrLine M.data.incidence
          (section15RootSpectators ell (H \ M.labels.labelSet)).data.incidence line)).1 =
      phases line := by
  have bottom := congrArg Subtype.val (RawIncidence.disjointUnion_bottomEndOf_inr
    M.data.incidence (section15RootSpectators ell (H \ M.labels.labelSet)).data.incidence
    M.wellFormed.lineEndWellFormed
    (section15RootSpectators ell (H \ M.labels.labelSet)).wellFormed.lineEndWellFormed line)
  refine (congrArg (section15RootPaddingState M ell H noLinks state phases).1 bottom).trans ?_
  refine (section15RootPaddingState_spectator_edge M ell H noLinks state phases _).trans ?_
  rw [(section15RootSpectators ell (H \ M.labels.labelSet)).wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf]

variable {d N : ℕ} {epsilon : ℝ} {Pro : ModifiedGoverningProperty d N epsilon}
  {initial : Configuration d N} {query : ℝ≥0}
  (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
  (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
  (ell : ℕ) (ellPositive : 1 ≤ ell) (tau : PositiveLayerWidth)
  (queryBound : query ≤ (ell : ℝ≥0) * tau.1) (particle : Fin N)

local notation "word" => regular.strictPastCollisionOrderedPairs
local notation "times" => fun event : Fin (word).length => regular.strictPastCollisionTime
  (Fin.cast regular.strictPastCollisionOrderedPairs_length event)
local notation "bounds" => regular.section15RootPaddingEventTime_bound ell tau queryBound
local notation "ordered" => regular.section15RootPaddingEventTime_strictMono
local notation "wf" => physicalCollisionWordMoleculeData_wellFormed (word) ell ellPositive tau (times) (bounds) (ordered)
local notation "owner" => RawIncidence.moleculeComponentOfLine (physicalCollisionWordRawIncidence (word))
  (MoleculeData.WellFormed.lineEndWellFormed (wf)) (physicalCollisionWordLineEquivIdentity (word) particle)
local notation "actual" => canonicalComponentRestrictionRealization (wf) (Singleton.singleton owner)
local notation "component" => section15WordComponentLabeledMolecule (word) ell ellPositive tau
  (times) (bounds) (ordered) particle
local notation "noLinks" => section15WordComponentLabeledMolecule_noLinks (word) ell ellPositive tau
  (times) (bounds) (ordered) particle
local notation "originalLabels" => section15WordComponentLabeledMolecule_labels_subset (word)
  ell ellPositive tau (times) (bounds) (ordered) particle

variable (outputLayer s : ℕ) (roots : s ≤ N)

include roots in
private theorem root_labels : paperParticleLabelSet s ⊆ paperParticleLabelSet N := by
  intro label member
  exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp member).1,
    (Finset.mem_Icc.mp member).2.trans roots⟩

local notation "padded" => regular.section15ActualRootPadding ell ellPositive tau queryBound
  particle outputLayer s
local notation "spectators" => section15RootSpectators outputLayer
  (paperParticleLabelSet s \ (component).labels.labelSet)
local notation "localState" => certificate.section15ActualRootPaddingState regular ell ellPositive
  tau queryBound particle outputLayer s roots

/-- Actual original particle identity, not a newly chosen finite bijection. -/
def section15ActualRootPaddingParticle : (padded).data.incidence.Line ↪ Fin N :=
  section15RootPaddingPhysicalParticle (component) outputLayer (paperParticleLabelSet s) (noLinks)
    (originalLabels) (root_labels s roots)

theorem section15ActualRootPaddingParticle_label (line : (padded).data.incidence.Line) :
    (certificate.section15ActualRootPaddingParticle regular ell ellPositive tau queryBound
      particle outputLayer s roots line).val + 1 = (padded).labels line :=
  section15RootPaddingPhysicalParticle_label _ _ _ _ _ _ _

private theorem original_bottom_phase
    (line : (physicalCollisionWordRawIncidence (word)).Line) :
    certificate.strictPastCollisionWordEdgePhases regular
      ((wf).lineEndWellFormed.bottomEndOf line).1 =
        initial (regular.strictPastCollisionWordLineLabeling line) := by
  have initialReader := congrArg
    (fun history => history ⟨0, by simp⟩ (regular.strictPastCollisionWordLineLabeling line))
    (certificate.restrictTrajectory_strictPastCollisionWordAssembledTrajectory regular)
  change (physicalCollisionWordRawIncidence_linePathWellFormed (word)).definition73AssembledTrajectory
    regular.strictPastCollisionWordLineLabeling
    (certificate.strictPastCollisionWordEdgePhases regular)
    (fun atom => (regular.strictPastCollisionWordAtomTime atom : ℝ)) 0
      (regular.strictPastCollisionWordLineLabeling line) = _ at initialReader
  rw [(physicalCollisionWordRawIncidence_linePathWellFormed (word)).definition73AssembledTrajectory_zero
    regular.strictPastCollisionWordLineLabeling
    (certificate.strictPastCollisionWordEdgePhases regular)
    (fun atom => (regular.strictPastCollisionWordAtomTime atom : ℝ))
    (fun _ => NNReal.coe_nonneg _), definition73NormalizedBottomEndConfiguration_apply] at initialReader
  exact initialReader.trans (congrFun certificate.initial _)

/-- The bottom state is the SAME ambient initial configuration on every
retained particle, both genuine component lines and empty root spectators. -/
theorem section15ActualRootPaddingState_bottom (line : (padded).data.incidence.Line) :
    (localState).1 ((padded).wellFormed.lineEndWellFormed.bottomEndOf line).1 =
      initial (certificate.section15ActualRootPaddingParticle regular ell ellPositive tau queryBound
        particle outputLayer s roots line) := by
  obtain ⟨original, rfl⟩ :=
    (RawIncidence.disjointUnionLineEquiv (component).data.incidence (spectators).data.incidence).surjective line
  cases original with
  | inl line =>
    refine (padding_bottom_left (component) outputLayer (paperParticleLabelSet s) (noLinks) _ _ line).trans ?_
    refine (congrArg (certificate.strictPastCollisionWordEdgePhases regular)
      (inverse_bottom_edge (actual) line)).trans ?_
    refine (certificate.original_bottom_phase regular ell ellPositive tau queryBound _).trans ?_
    congr 1
    apply Fin.ext
    have labels := certificate.section15ActualRootPaddingParticle_label regular ell ellPositive
      tau queryBound particle outputLayer s roots
      (RawIncidence.inlLine (component).data.incidence (spectators).data.incidence line)
    have labelOld := labels.trans (section15RootPaddingLine_label (component) outputLayer
      (paperParticleLabelSet s) (noLinks) line)
    change _ + 1 = (regular.strictPastCollisionWordLineLabeling ((actual).lineEquiv.symm line).1).val + 1 at labelOld
    exact (Nat.add_right_cancel labelOld).symm
  | inr line =>
    exact padding_bottom_right (component) outputLayer (paperParticleLabelSet s) (noLinks) _ _ line

/-- Exact initial condition of the constructed trajectory in ANY internal
normalized chart, with each coordinate decoded to its ORIGINAL label. -/
theorem section15ActualRootPaddingAssembled_initial
    (labels : NormalizedLineLabeling (padded).data.incidence) :
    (padded).wellFormed.linePathWellFormed.definition73AssembledTrajectory
      labels (localState).1 (localState).2 0 =
        fun internal => initial (certificate.section15ActualRootPaddingParticle regular ell ellPositive
          tau queryBound particle outputLayer s roots (labels.symm internal)) := by
  rw [(padded).wellFormed.linePathWellFormed.definition73AssembledTrajectory_zero
    labels (localState).1 (localState).2 (fun atom => by
      rw [certificate.section15ActualRootPaddingState_time]
      exact NNReal.coe_nonneg _)]
  funext internal
  obtain ⟨line, rfl⟩ := labels.surjective internal
  rw [definition73NormalizedBottomEndConfiguration_apply, Equiv.symm_apply_apply]
  exact certificate.section15ActualRootPaddingState_bottom regular ell ellPositive tau queryBound
    particle outputLayer s roots line

end
end Boltzmann.HardSphere.ModifiedDynamicsCertificate

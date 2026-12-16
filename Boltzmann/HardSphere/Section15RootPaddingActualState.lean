module

public import Boltzmann.Molecule.Section15RootPaddingPhysicalReader
public import Boltzmann.Molecule.Section15RootPaddingTimeActual
public import Boltzmann.Molecule.ComponentRestrictionContactCovariance
public import Boltzmann.Molecule.Definition73AllODeletionStateTransport
public import Boltzmann.HardSphere.CanonicalCollisionWordRegularState

/-!
# The same actual history supplies the padded component's contact state

Source: arXiv:2408.07818v3, (5.96), Definitions 3.8, 3.22 and 7.3.
The component state is the canonical complete-component pullback of
the SAME actual collision word's incoming/outgoing gap phases. Missing
root spectators read their original particle's initial phase. Thus all
regular-contact equations and injective actual event clocks are proved,
not supplied as a physical-realization premise for the padded system.

This is valid for any actual finite modified history (in particular E).
It is not a global E certificate for the added spectators, nor an
identification with the selected molecule-prescribed flow.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate
noncomputable section
open Classical Boltzmann.Molecule ComponentRestrictionConstruction
open scoped NNReal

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
local notation "spectatorPhases" => section15RootPaddingSpectatorPhases (component) outputLayer
  (paperParticleLabelSet s) (noLinks) (originalLabels) (root_labels s roots) initial

/-- Exact original gap phases, actual original clocks, and freely moving
spectators with their SAME original initial phases. -/
def section15ActualRootPaddingState :
    Definition73AllEdgeRealAssociatedVariables d (padded).data.incidence :=
  section15RootPaddingState (component) outputLayer (paperParticleLabelSet s) (noLinks)
    ((actual).pullbackAllEdgeRealAssociatedState
      (certificate.strictPastCollisionWordAssociatedState regular)) (spectatorPhases)

/-- The core reader is the literal inverse component-edge map followed
by the original physical gap reader; no phase matching is assumed. -/
theorem section15ActualRootPaddingState_original_edge
    (edge : (component).data.incidence.Edge) :
    (certificate.section15ActualRootPaddingState regular ell ellPositive tau queryBound
      particle outputLayer s roots).1
        (RawIncidence.inlEdge (component).data.incidence
          (section15RootSpectators outputLayer
            (paperParticleLabelSet s \ (component).labels.labelSet)).data.incidence edge) =
      certificate.strictPastCollisionWordEdgePhases regular ((actual).edgeEquiv.symm edge).1 := by
  exact section15RootPaddingState_original_edge (component) outputLayer
    (paperParticleLabelSet s) (noLinks) _ _ edge

/-- The padded clock is the SAME original physical event, through the
two actual atom decoders already used by the absolute domain proof. -/
theorem section15ActualRootPaddingState_time (atom : (padded).data.incidence.Atom) :
    (certificate.section15ActualRootPaddingState regular ell ellPositive tau queryBound
      particle outputLayer s roots).2 atom =
      (regular.section15ActualRootPaddingLocalTime ell ellPositive tau queryBound
        particle outputLayer s atom : ℝ) := rfl

/-- Every actual padded atom satisfies the original contact equations,
for the canonical genuine presentation obtained from well-formedness. -/
theorem section15ActualRootPaddingState_regular (atom : (padded).data.incidence.Atom) :
    certificate.section15ActualRootPaddingState regular ell ellPositive tau queryBound
      particle outputLayer s roots ∈
        ((padded).wellFormed.definition73AtomBranchPresentationFamily atom).definition73RegularContactStateSet epsilon := by
  obtain ⟨original, rfl⟩ :=
    (section15RootPaddingAtomEquiv (component) outputLayer (paperParticleLabelSet s) (noLinks)).surjective atom
  let presentation := (component).wellFormed.definition73AtomBranchPresentationFamily original
  have contact := ((actual).definition73RegularContactStateSet_pullback_iff presentation
    (physicalCollisionWordAtomBranchPresentationFamily (word) ((actual).atomEquiv.symm original).1)
    (certificate.strictPastCollisionWordAssociatedState regular) epsilon).mpr
      (certificate.strictPastCollisionWordAssociatedState_all_mem_regularContactStateSet regular _)
  have lifted := (section15RootPaddingState_regular_iff (component) outputLayer
    (paperParticleLabelSet s) (noLinks) presentation _ (spectatorPhases) epsilon).mpr contact
  have same := RawIncidence.Definition73AtomBranchPresentation.definition73RegularContactStateSet_eq_of_presentation
    (d := d)
    (padded).wellFormed.linePathWellFormed
    (section15RootPaddingPresentation (component) outputLayer (paperParticleLabelSet s) (noLinks) presentation)
    ((padded).wellFormed.definition73AtomBranchPresentationFamily _) epsilon
  exact (Set.ext_iff.mp same _).mp lifted

/-- The actual source's distinct events remain distinct after both
the complete-component restriction and the addition of empty roots. -/
theorem section15ActualRootPaddingState_time_injective :
    Function.Injective (certificate.section15ActualRootPaddingState regular ell ellPositive tau
      queryBound particle outputLayer s roots).2 := by
  intro first second equal
  apply (section15RootPaddingAtomEquiv (component) outputLayer (paperParticleLabelSet s) (noLinks)).symm.injective
  apply (actual).atomEquiv.symm.injective
  apply Subtype.ext
  exact regular.strictPastCollisionWordAtomTime_injective (NNReal.coe_injective equal)

end
end Boltzmann.HardSphere.ModifiedDynamicsCertificate

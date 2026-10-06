module

public import Boltzmann.Molecule.Definition317CandidateLayerCarrier
public import Boltzmann.Molecule.AtomFreeSpectatorRestriction

/-!
# A genuine candidate cut on exactly the original layer particles

First take the verified all-line temporal completion and its actual layer
cut. The exact original atom-layer correspondence proves that every cut
atom is carried by particles occurring in the original ambient layer.
Reuse the canonical complete-component restriction to this particle set.

Its complete line carrier is then equivalent to the ORIGINAL occurring
particle subtype, including all its empty lines, while its atom carrier
contains every candidate atom of this layer exactly once. Only proved
extra atom-free spectators disappear. No original source root or lifespan
is changed. Relative incidence and physical history consumers remain
separate from these exact structural carrier results.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.CompletedPrescribedCandidateSubmoleculeRealization
open Classical Boltzmann.HardSphere
open scoped NNReal
noncomputable section

variable {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau terminal : ℝ≥0}
  {labels : NormalizedLineLabeling ambient.incidence}
  {gamma : RawTrajectory d ambient.incidence.lineCount}
  {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon gamma tau terminal}
  {completed : AtomSubmolecule ambient}

private abbrev candidateCut
    (candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon gamma tau terminal)
    (layer : AtomLayer candidate.data.layers.bounds) : MoleculeData :=
  candidate.data.allLineLayerCompletion.layerCutMoleculeData
    (candidate.data.allLineLayerCompletion_wellFormed candidate.reduction.moleculeWellFormed) layer

private theorem candidateCut_wellFormed
    (candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon gamma tau terminal)
    (layer : AtomLayer candidate.data.layers.bounds) : (candidateCut candidate layer).WellFormed :=
  candidate.data.allLineLayerCompletion.layerCutMoleculeData_wellFormed
    (candidate.data.allLineLayerCompletion_wellFormed candidate.reduction.moleculeWellFormed) layer

variable (relative : CompletedPrescribedCandidateSubmoleculeRealization labels candidate completed)
  (layer : AtomLayer candidate.data.layers.bounds)
  (originalLayer : AtomLayer ambient.layers.bounds)

/-- The actual full candidate cut retains every original physical line
through the existing candidate-to-ambient naming. -/
def candidateLayerOriginalLineEquiv :
    (candidateCut candidate layer).incidence.Line ≃ ambient.incidence.Line :=
  (candidate.data.allLineLayerCompletion_cutLineEquiv
    candidate.reduction.moleculeWellFormed layer).trans relative.lineRealization.lineEquiv

/-- The exact original occurring-particle set pulled back to the actual
candidate cut. This definition retains original occurring empty lines. -/
def candidateLayerOriginalParticles : Finset (candidateCut candidate layer).incidence.Line :=
  Finset.univ.filter fun line => relative.candidateLayerOriginalLineEquiv layer line ∈
    ambient.layers.linesOccurringAt originalLayer

/-- The exact layer correspondence proves that the proposed particle set
contains every atom-bearing line of the ACTUAL cut. -/
theorem candidateLayer_allIncident_originalParticles
    (aligned : layer.1 = originalLayer.1 - ambient.layers.bounds.ellLo + 1)
    (atom : (candidateCut candidate layer).incidence.Atom)
    (line : (candidateCut candidate layer).incidence.Line)
    (onLine : (candidateCut candidate layer).incidence.AtomOnLine atom line) :
    line ∈ relative.candidateLayerOriginalParticles layer originalLayer := by
  obtain ⟨originalAtom, rfl⟩ :=
    (candidate.data.allLineLayerCompletion.layerCutAtomEquivIdentity layer).surjective atom
  obtain ⟨originalLine, rfl⟩ :=
    (candidate.data.allLineLayerCompletion.layerCutLineEquivIdentity layer).surjective line
  have originalOnLine := (candidate.data.allLineLayerCompletion.layerCutRawIncidence_atomOnLine_naming_iff
    (candidate.data.allLineLayerCompletion_wellFormed candidate.reduction.moleculeWellFormed)
    layer (candidate.data.allLineLayerCompletion.layerCutInitialLinkCount layer)
    originalAtom originalLine).mp onLine
  have occurs := relative.layer_intersects_implies_original_line_occurs layer originalLayer aligned
    originalLine.1 ⟨originalAtom.1, originalAtom.2, originalOnLine⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  change relative.lineRealization.lineEquiv
    (((candidate.data.allLineLayerCompletion.layerCutLineEquivIdentity layer).symm
      (candidate.data.allLineLayerCompletion.layerCutLineEquivIdentity layer originalLine)).1) ∈
        ambient.layers.linesOccurringAt originalLayer
  simpa only [Equiv.symm_apply_apply] using occurs

/-- The existing canonical complete-component construction, applied to
exactly the original layer's physical particle set. -/
def candidateLayerSourceRestriction : MoleculeData :=
  componentRestrictionData (candidateCut candidate layer) (candidateCut_wellFormed candidate layer)
    ((candidateCut candidate layer).atomFreeSpectatorRestrictionComponents
      (candidateCut_wellFormed candidate layer)
      (relative.candidateLayerOriginalParticles layer originalLayer))

/-- The actual restricted molecule is well formed by the existing complete
component construction; no target certificate is supplied. -/
theorem candidateLayerSourceRestriction_wellFormed :
    (relative.candidateLayerSourceRestriction layer originalLayer).WellFormed :=
  ComponentRestrictionConstruction.canonicalRestrictionWellFormed
    (candidateCut_wellFormed candidate layer) _

/-- The entire local candidate line carrier is exactly the original
ambient occurring-line subtype, including every induced empty line. -/
def candidateLayerSourceLineEquiv
    (aligned : layer.1 = originalLayer.1 - ambient.layers.bounds.ellLo + 1) :
    (relative.candidateLayerSourceRestriction layer originalLayer).incidence.Line ≃
      ambient.ExactLayerLine originalLayer :=
  ((candidateCut candidate layer).atomFreeSpectatorRestrictionLineEquiv
    (candidateCut_wellFormed candidate layer)
    (relative.candidateLayerOriginalParticles layer originalLayer)
    (relative.candidateLayer_allIncident_originalParticles layer originalLayer aligned)).trans
      ((relative.candidateLayerOriginalLineEquiv layer).subtypeEquiv fun line => by
        simp only [candidateLayerOriginalParticles, Finset.mem_filter, Finset.mem_univ, true_and])

/-- Every original candidate atom of the selected layer occurs in the
actual particle-restricted cut exactly once. -/
def candidateLayerSourceAtomEquiv
    (aligned : layer.1 = originalLayer.1 - ambient.layers.bounds.ellLo + 1) :
    {atom : candidate.data.incidence.Atom // atom ∈ candidate.data.layers.atomsAt layer} ≃
      (relative.candidateLayerSourceRestriction layer originalLayer).incidence.Atom :=
  (candidate.data.allLineLayerCompletion.layerCutAtomEquivIdentity layer).trans
    ((candidateCut candidate layer).atomFreeSpectatorRestrictionAtomEquiv
      (candidateCut_wellFormed candidate layer)
      (relative.candidateLayerOriginalParticles layer originalLayer)
      (relative.candidateLayer_allIncident_originalParticles layer originalLayer aligned))

end
end Boltzmann.Molecule.CompletedPrescribedCandidateSubmoleculeRealization

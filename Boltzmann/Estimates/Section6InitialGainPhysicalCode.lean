module

public import Boltzmann.Estimates.Proposition72TruncationCodeRealization
public import Boltzmann.HardSphere.Proposition72ActualFiniteLayers
public import Boltzmann.Molecule.InitialGainErrorRepresentative

/-!
# Actual physical codes for the corrected initial-gain sources

The original complete cut code uses only physical layer geometry, clause B,
the initial edge forest and the complete occurring-line bound. Both corrected
regular and bounded error sources supply these data on their same molecule.
The initial-link coordinate retains its linked-only auxiliary budget. Gain
identities are an additional first-layer coordinate in the next consumer;
no old clause D or forgetful class injection is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6InitialGainPhysicalCode

open Classical Boltzmann.Molecule Boltzmann.Molecule.Section10 Boltzmann.HardSphere
noncomputable section

/-- The actual hypotheses used by the unchanged full physical code reader. -/
structure Input {L : ℕ} (ell : PositiveCumulantLayerIndex L)
    (decorated : InitialGainMolecule) (P : ℕ) : Prop where
  geometry : Proposition72LayeredCodeGeometry ell decorated.molecule
  roots : ∀ layer : AtomLayer decorated.molecule.data.layers.bounds,
    decorated.molecule.data.Definition320ClauseBAt decorated.molecule.wellFormed layer
  occurring : ∀ layer : AtomLayer decorated.molecule.data.layers.bounds,
    (decorated.molecule.data.layers.linesOccurringAt layer).card ≤ P
  initialForest : decorated.molecule.data.BottomInitialLinkGraphIsForest
    decorated.molecule.wellFormed

namespace Input

variable {L : ℕ} {ell : PositiveCumulantLayerIndex L}
variable {decorated : InitialGainMolecule} {P : ℕ}
variable (source : Input ell decorated P)

/-- The original atom count in the same physical layer. -/
def atomProfile (k : PositiveCumulantLayerIndex ell.1) : ℕ :=
  (decorated.molecule.data.layers.atomsAt (source.geometry.physicalLayer k)).card

/-- The original nonnegative rank coordinate in the same physical layer. -/
def extraProfile (k : PositiveCumulantLayerIndex ell.1) : ℕ :=
  (decorated.molecule.layerRecollisionNumber (source.geometry.physicalLayer k)).toNat

/-- The original crossing count in the same physical layer. -/
def rootProfile (k : PositiveCumulantLayerIndex ell.1) : ℕ :=
  decorated.molecule.layerCrossingNumber (source.geometry.physicalLayer k)

/-- Every actual cut enters the existing bounded incidence-code carrier. -/
def finiteLayerFamily : Proposition72LayerCodeFamily (PositiveCumulantLayerIndex ell.1)
    source.atomProfile source.extraProfile source.rootProfile P :=
  fun k => proposition72ActualBoundedLayerCode decorated.molecule
    (source.geometry.physicalLayer k) (source.roots _) P (source.occurring _)

/-- The stored incidence code is the original actual cut code. -/
theorem finiteLayerFamily_readback (k : PositiveCumulantLayerIndex ell.1) :
    (source.finiteLayerFamily k).realized.1 =
      proposition72ActualCutIncidenceCode decorated.molecule (source.geometry.physicalLayer k) :=
  proposition72ActualBoundedLayerCode_readback _ _ _ _ _

/-- The original cut presentation in its selected complete canonical carrier. -/
def finitePresentation (k : PositiveCumulantLayerIndex ell.1) :
    Proposition72PresentationOfCode (source.finiteLayerFamily k).realized :=
  ⟨proposition72ActualCutPresentation decorated.molecule (source.geometry.physicalLayer k),
    (source.finiteLayerFamily_readback k).symm⟩

private theorem presentation_roots_card (k : PositiveCumulantLayerIndex ell.1) :
    (source.finitePresentation k).roots.card = source.rootProfile k := by
  rw [Proposition72PresentationOfCode.roots_card]
  exact decorated.molecule.data.layerCutLayerData_rootLineNumber
    decorated.molecule.wellFormed (source.geometry.physicalLayer k) _

private theorem presentation_first_links_card_le :
    (source.finitePresentation (proposition72FirstLayer ell)).links.card ≤
      decorated.molecule.initialLinkParticleNumber := by
  rw [Proposition72PresentationOfCode.links_card]
  change decorated.molecule.data.layerCutInitialLinkCount
    (source.geometry.physicalLayer (proposition72FirstLayer ell)) ≤ _
  rw [decorated.molecule.data.layerCutInitialLinkCount_of_one _ rfl]
  exact proposition72OriginalLinkCount_le_initialSupport decorated.molecule
    source.geometry.lowest source.initialForest

private theorem presentation_terminal_rootSet {H : Finset ℕ}
    (rootSet : decorated.molecule.labels.rootLabelSet decorated.molecule.data.layers = H) :
    (source.finitePresentation (proposition72LastLayer ell)).1.molecule.labels.rootLabelSet
      (source.finitePresentation (proposition72LastLayer ell)).1.molecule.data.layers = H := by
  change (decorated.molecule.layerCut (source.geometry.physicalLayer (proposition72LastLayer ell))).labels.rootLabelSet
    (decorated.molecule.layerCut (source.geometry.physicalLayer (proposition72LastLayer ell))).data.layers = H
  rw [source.geometry.physicalLayer_terminal, decorated.molecule.layerCut_rootLabelSet,
    decorated.molecule.data.layers.linesCrossingAt_top_eq_rootLines]
  exact rootSet

/-- The unchanged full physical code with all actual roots, matching pairs,
initial edge pairs and terminal labels. Its s0 is only the linked-only
auxiliary encoding budget, not the corrected initial support cardinal. -/
def fullCode {H : Finset ℕ}
    (rootSet : decorated.molecule.labels.rootLabelSet decorated.molecule.data.layers = H) :
    Proposition72FullCodeChoices
      (PositiveCumulantLayerIndex ell.1) (Proposition72CodeInterface ell)
      source.atomProfile source.extraProfile source.rootProfile P
      (proposition72InterfaceLower ell) (proposition72InterfaceUpper ell)
      (proposition72FirstLayer ell) (proposition72LastLayer ell)
      decorated.molecule.initialLinkParticleNumber H := by
  refine ⟨source.finiteLayerFamily, ?_, ?_, ?_, ?_⟩
  · intro k
    exact ⟨(source.finitePresentation k).roots,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, source.presentation_roots_card k⟩⟩
  · intro boundary
    exact ⟨proposition72MatchingGraph
      (proposition72ActualAdjacentLayerMatching decorated.molecule.data
        (source.geometry.physicalLayer (proposition72InterfaceLower ell boundary))
        (source.geometry.physicalLayer (proposition72InterfaceUpper ell boundary))
        (proposition72Interface_adjacent ell boundary))
      (source.finitePresentation (proposition72InterfaceLower ell boundary)).lines
      (source.finitePresentation (proposition72InterfaceUpper ell boundary)).lines,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, proposition72MatchingGraph_card _ _ _⟩⟩
  · exact ⟨(source.finitePresentation (proposition72FirstLayer ell)).links,
      source.presentation_first_links_card_le⟩
  · let presentation := source.finitePresentation (proposition72LastLayer ell)
    exact ⟨presentation.rootLabelGraph, Finset.mem_powersetCard.mpr
      ⟨presentation.rootLabelGraph_subset H (source.presentation_terminal_rootSet rootSet),
      presentation.rootLabelGraph_card.trans (presentation.roots_card.symm.trans
        (source.presentation_roots_card (proposition72LastLayer ell)))⟩⟩

/-- The fixed actual profiles retain every original atom exactly once. -/
theorem atomProfile_sum :
    (∑ k, source.atomProfile k) = decorated.molecule.data.incidence.atomCount := by
  calc
    _ = ∑ layer, (decorated.molecule.data.layers.atomsAt layer).card :=
      Fintype.sum_equiv source.geometry.physicalLayerEquiv _ _ (fun _ => rfl)
    _ = _ := decorated.molecule.data.atomCount_eq_sum_card_atomsAt.symm

/-- The old physical code budget is retained as a linked-only auxiliary
quantity; the corrected budget additionally records the actual gain set. -/
theorem profile_linkedBudget :
    decorated.molecule.initialLinkParticleNumber + (∑ k, source.extraProfile k) +
      (∑ k, source.rootProfile k) = decorated.molecule.definition71Rho := by
  have roots : (∑ k, source.rootProfile k) =
      ∑ layer, decorated.molecule.layerCrossingNumber layer :=
    Fintype.sum_equiv source.geometry.physicalLayerEquiv _ _ (fun _ => rfl)
  have extra : (∑ k, source.extraProfile k) =
      ∑ layer, (decorated.molecule.layerRecollisionNumber layer).toNat :=
    Fintype.sum_equiv source.geometry.physicalLayerEquiv _ _ (fun _ => rfl)
  rw [roots, extra]
  unfold LabeledMolecule.definition71Rho
  omega

end Input

namespace Input

variable {scales : RealScaleSequence} {ell : PositiveCumulantLayerIndex scales.layers}
variable {decorated : InitialGainMolecule} {P : ℕ}
variable (source : Input ell decorated P)
variable {H : Finset ℕ}
variable (rootSet : decorated.molecule.labels.rootLabelSet decorated.molecule.data.layers = H)

private theorem actualIncidence (k : PositiveCumulantLayerIndex ell.1) :
    proposition72ActualCutIncidenceCode decorated.molecule (source.geometry.physicalLayer k) =
      ((source.fullCode rootSet).1 k).realized.1 :=
  (source.finiteLayerFamily_readback k).symm

private theorem actualLines (k : PositiveCumulantLayerIndex ell.1) :
    (RealScaleTruncationFClauses.codeFiber source.geometry
      (fun j => ((source.fullCode rootSet).1 j).realized)
      (source.actualIncidence rootSet) k).lines =
      (source.finitePresentation k).lines := rfl

private theorem actualMatching (boundary : Proposition72CodeInterface ell) :
    RealScaleTruncationFClauses.codeMatchingGraph source.geometry
      (fun j => ((source.fullCode rootSet).1 j).realized)
      (source.actualIncidence rootSet)
      (proposition72InterfaceLower ell boundary) (proposition72InterfaceUpper ell boundary)
      (proposition72Interface_adjacent ell boundary) =
      ((source.fullCode rootSet).2.2.1 boundary).1 := by
  unfold RealScaleTruncationFClauses.codeMatchingGraph
  rw [source.actualLines rootSet, source.actualLines rootSet]
  rfl

/-- The actual reader supplies the existing original-molecule recovery
interface. Only the layer index of `scales` is used; no cap identification or
old regular/truncation membership is required. -/
theorem fullCode_realization :
    TruncationFullCodeRealization (scales := scales)
      (m := source.atomProfile) (R := source.extraProfile) (s := source.rootProfile)
      (P := P) (s0 := decorated.molecule.initialLinkParticleNumber) (H := H)
      (source.fullCode rootSet) source.geometry where
  rootSet := rootSet
  incidence := source.actualIncidence rootSet
  roots _ := rfl
  initialLinks := rfl
  matchingGraphs := source.actualMatching rootSet
  terminalLabels := rfl

end Input

namespace Input

private theorem occurring_le_of_lineCount
    {decorated : InitialGainMolecule} {P : ℕ}
    (lineBound : decorated.molecule.data.incidence.lineCount ≤ P)
    (layer : AtomLayer decorated.molecule.data.layers.bounds) :
    (decorated.molecule.data.layers.linesOccurringAt layer).card ≤ P := by
  have count := Finset.card_le_univ (decorated.molecule.data.layers.linesOccurringAt layer)
  rw [Identity.card] at count
  exact count.trans lineBound

/-- The actual corrected regular qualification supplies the physical reader
directly. The gain alternative in bottom D is never discarded. -/
theorem ofRegular (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (decorated : InitialGainMolecule)
    (member : decorated.ExactIsFRepresentative (parameters.fParameters ell))
    (P : ℕ) (lineBound : decorated.molecule.data.incidence.lineCount ≤ P) :
    Input ell decorated P where
  geometry := ⟨member.1, member.2.1, member.2.2.1⟩
  roots := member.2.2.2.2.1
  occurring := occurring_le_of_lineCount lineBound
  initialForest := member.2.2.2.2.2.1.2

/-- The actual bounded error qualification supplies the very same physical
reader; the exceptional top retains its original clause B and edge forest. -/
theorem ofBoundedError (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (decorated : InitialGainMolecule)
    (member : decorated.ExactIsFErrorRepresentativeBounded (parameters.fParameters ell))
    (P : ℕ) (lineBound : decorated.molecule.data.incidence.lineCount ≤ P) :
    Input ell decorated P where
  geometry := ⟨member.1.1, member.1.2.1, member.1.2.2.1⟩
  roots := member.1.2.2.2.2.2.1
  occurring := occurring_le_of_lineCount lineBound
  initialForest := member.1.2.2.2.2.2.2.1.2

end Input

end
end Boltzmann.Estimates.Section6InitialGainPhysicalCode

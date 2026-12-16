module

public import Boltzmann.HardSphere.Proposition72ActualCompleteFiniteCode
public import Boltzmann.HardSphere.Proposition72LabeledCodeRecovery

/-!
# Readback of complete finite codes implies original labeled recovery

A realization records only equality with the actual code readers: all
incidence codes, roots, first-layer links, adjacent matching graphs and
terminal root labels. All noninitial link coordinates are proved empty.
The established complete labeled decoder then reconstructs the original
molecule. No interface compatibility, isomorphism or class equality is a
realization field. The actual finite reader supplies every readback.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule
noncomputable section

/-- Only actual coordinate readbacks in the complete finite carrier. -/
structure Proposition72CompleteCodeRealization
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L)
    {m R s : PositiveCumulantLayerIndex ell.1 → ℕ} {P s0 : ℕ} {H : Finset ℕ}
    (code : Proposition72FullCodeChoices (PositiveCumulantLayerIndex ell.1)
      (Proposition72CodeInterface ell) m R s P
      (proposition72InterfaceLower ell) (proposition72InterfaceUpper ell)
      (proposition72FirstLayer ell) (equation587TerminalPositiveLayer ell) s0 H)
    (M : LabeledMolecule)
    (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M) : Prop where
  rootSet : M.labels.rootLabelSet M.data.layers = H
  incidence : ∀ k, proposition72ActualCutIncidenceCode M
    (layerCutSourcePhysicalLayer parameters ell M representative k) = (code.1 k).realized.1
  roots : ∀ k,
    (proposition72CutCodeFiber parameters ell M representative (fun j => (code.1 j).realized) incidence k).roots =
      (code.2.1 k).1
  initialLinks :
    (proposition72CutCodeFiber parameters ell M representative (fun j => (code.1 j).realized) incidence
      (proposition72FirstLayer ell)).links = code.2.2.2.1.1
  matchingGraphs : ∀ boundary : Proposition72CodeInterface ell,
    proposition72CutCodeGraph parameters ell M representative (fun j => (code.1 j).realized) incidence
      (proposition72InterfaceLower ell boundary) (proposition72InterfaceUpper ell boundary)
      (proposition72Interface_adjacent ell boundary) = (code.2.2.1 boundary).1
  terminalLabels :
    (proposition72CutCodeFiber parameters ell M representative (fun j => (code.1 j).realized) incidence
      (equation587TerminalPositiveLayer ell)).rootLabelGraph = code.2.2.2.2.1

namespace Proposition72CompleteCodeRealization

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L}
variable {m R s : PositiveCumulantLayerIndex ell.1 → ℕ} {P s0 : ℕ} {H : Finset ℕ}
variable {code : Proposition72FullCodeChoices (PositiveCumulantLayerIndex ell.1)
  (Proposition72CodeInterface ell) m R s P
  (proposition72InterfaceLower ell) (proposition72InterfaceUpper ell)
  (proposition72FirstLayer ell) (equation587TerminalPositiveLayer ell) s0 H}
variable {M N : LabeledMolecule}
variable {representativeM : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M}
variable {representativeN : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) N}

/-- The unstored noninitial link coordinates are exactly empty on every
original representative, in the same common canonical line carriers. -/
theorem noninitialLinks_empty
    (realization : Proposition72CompleteCodeRealization parameters ell code M representativeM)
    (k : PositiveCumulantLayerIndex ell.1) (notFirst : k ≠ proposition72FirstLayer ell) :
    (proposition72CutCodeFiber parameters ell M representativeM
      (fun j => (code.1 j).realized) realization.incidence k).links = ∅ := by
  apply Finset.card_eq_zero.mp
  rw [Proposition72PresentationOfCode.links_card]
  change M.data.layerCutInitialLinkCount (layerCutSourcePhysicalLayer parameters ell M representativeM k) = 0
  apply M.data.layerCutInitialLinkCount_of_ne_one
  intro same
  apply notFirst
  exact Subtype.ext same

private theorem links_eq
    (left : Proposition72CompleteCodeRealization parameters ell code M representativeM)
    (right : Proposition72CompleteCodeRealization parameters ell code N representativeN)
    (k : PositiveCumulantLayerIndex ell.1) :
    (proposition72CutCodeFiber parameters ell M representativeM
      (fun j => (code.1 j).realized) left.incidence k).links =
    (proposition72CutCodeFiber parameters ell N representativeN
      (fun j => (code.1 j).realized) right.incidence k).links := by
  by_cases first : k = proposition72FirstLayer ell
  · subst k
    exact left.initialLinks.trans right.initialLinks.symm
  · exact (left.noninitialLinks_empty k first).trans (right.noninitialLinks_empty k first).symm

private theorem graphs_eq
    (left : Proposition72CompleteCodeRealization parameters ell code M representativeM)
    (right : Proposition72CompleteCodeRealization parameters ell code N representativeN)
    (current next : PositiveCumulantLayerIndex ell.1) (adjacent : current.1 + 1 = next.1) :
    proposition72CutCodeGraph parameters ell M representativeM
      (fun j => (code.1 j).realized) left.incidence current next adjacent =
    proposition72CutCodeGraph parameters ell N representativeN
      (fun j => (code.1 j).realized) right.incidence current next adjacent := by
  obtain ⟨boundary, rfl, rfl⟩ := proposition72Interface_covers ell current next adjacent
  exact (left.matchingGraphs boundary).trans (right.matchingGraphs boundary).symm

/-- Two actual realizations of one complete finite code reconstruct the
original full labeled isomorphism, including all carriers and root labels. -/
def originalLabeledIso
    (left : Proposition72CompleteCodeRealization parameters ell code M representativeM)
    (right : Proposition72CompleteCodeRealization parameters ell code N representativeN) :
    LabeledMoleculeIso M N :=
  proposition72CutCodeOriginalLabeledIso parameters ell M N representativeM representativeN
    (fun k => (code.1 k).realized) left.incidence right.incidence
    (links_eq left right) (fun k => (left.roots k).trans (right.roots k).symm)
    left.rootSet right.rootSet (graphs_eq left right)
    (left.terminalLabels.trans right.terminalLabels.symm)

end Proposition72CompleteCodeRealization

section ActualReadback

variable (parameters : Proposition325Parameters)
variable (ell : PositiveCumulantLayerIndex parameters.L) (M : LabeledMolecule)
variable (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M)
variable (P : ℕ) (lineBound : M.data.incidence.lineCount ≤ P)
variable {H : Finset ℕ} (rootSet : M.labels.rootLabelSet M.data.layers = H)

private theorem actualIncidence (k : PositiveCumulantLayerIndex ell.1) :
    proposition72ActualCutIncidenceCode M (layerCutSourcePhysicalLayer parameters ell M representative k) =
      ((proposition72ActualCompleteFiniteCode parameters ell M representative P lineBound rootSet).1 k).realized.1 :=
  (proposition72ActualFiniteLayerFamily_readback parameters ell M representative P lineBound k).symm

private theorem actualRoots (k : PositiveCumulantLayerIndex ell.1) :
    (proposition72CutCodeFiber parameters ell M representative
      (fun j => ((proposition72ActualCompleteFiniteCode parameters ell M representative P lineBound rootSet).1 j).realized)
      (actualIncidence parameters ell M representative P lineBound rootSet) k).roots =
      ((proposition72ActualCompleteFiniteCode parameters ell M representative P lineBound rootSet).2.1 k).1 := rfl

private theorem actualInitialLinks :
    (proposition72CutCodeFiber parameters ell M representative
      (fun j => ((proposition72ActualCompleteFiniteCode parameters ell M representative P lineBound rootSet).1 j).realized)
      (actualIncidence parameters ell M representative P lineBound rootSet) (proposition72FirstLayer ell)).links =
      (proposition72ActualCompleteFiniteCode parameters ell M representative P lineBound rootSet).2.2.2.1.1 := rfl

private theorem actualLines_eq (k : PositiveCumulantLayerIndex ell.1) :
    (proposition72CutCodeFiber parameters ell M representative
      (fun j => ((proposition72ActualCompleteFiniteCode parameters ell M representative P lineBound rootSet).1 j).realized)
      (actualIncidence parameters ell M representative P lineBound rootSet) k).lines =
      (proposition72ActualFinitePresentation parameters ell M representative P lineBound k).lines := rfl

private theorem actualMatchingGraphs (boundary : Proposition72CodeInterface ell) :
    proposition72CutCodeGraph parameters ell M representative
      (fun j => ((proposition72ActualCompleteFiniteCode parameters ell M representative P lineBound rootSet).1 j).realized)
      (actualIncidence parameters ell M representative P lineBound rootSet)
      (proposition72InterfaceLower ell boundary) (proposition72InterfaceUpper ell boundary)
      (proposition72Interface_adjacent ell boundary) =
      ((proposition72ActualCompleteFiniteCode parameters ell M representative P lineBound rootSet).2.2.1 boundary).1 := by
  unfold proposition72CutCodeGraph
  rw [actualLines_eq, actualLines_eq]
  rfl

private theorem actualTerminalLabels :
    (proposition72CutCodeFiber parameters ell M representative
      (fun j => ((proposition72ActualCompleteFiniteCode parameters ell M representative P lineBound rootSet).1 j).realized)
      (actualIncidence parameters ell M representative P lineBound rootSet) (equation587TerminalPositiveLayer ell)).rootLabelGraph =
      (proposition72ActualCompleteFiniteCode parameters ell M representative P lineBound rootSet).2.2.2.2.1 := rfl

/-- Every actual complete finite code has all of its exact source readbacks.
No reconstruction or realization assumption is required of the source. -/
theorem proposition72ActualCompleteFiniteCode_realization :
    Proposition72CompleteCodeRealization parameters ell
      (m := proposition72OriginalAtomProfile parameters ell M representative)
      (R := proposition72OriginalExtraProfile parameters ell M representative)
      (s := proposition72OriginalRootProfile parameters ell M representative)
      (P := P) (s0 := M.initialLinkParticleNumber) (H := H)
      (proposition72ActualCompleteFiniteCode parameters ell M representative P lineBound rootSet)
      M representative where
  rootSet := rootSet
  incidence := actualIncidence parameters ell M representative P lineBound rootSet
  roots := actualRoots parameters ell M representative P lineBound rootSet
  initialLinks := actualInitialLinks parameters ell M representative P lineBound rootSet
  matchingGraphs := actualMatchingGraphs parameters ell M representative P lineBound rootSet
  terminalLabels := actualTerminalLabels parameters ell M representative P lineBound rootSet

end ActualReadback

end
end Boltzmann.HardSphere

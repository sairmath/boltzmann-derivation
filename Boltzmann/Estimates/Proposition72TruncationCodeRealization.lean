module

public import Boltzmann.Estimates.Proposition72TruncationMoleculeRecovery
public import Boltzmann.Estimates.Proposition72RealTruncationCompleteCode

/-!
# Actual full truncation readers imply original labeled recovery

The realization fields are only the literal actual coordinate readbacks.
Every source supplies them. Unstored noninitial link sets are proved empty,
and the full original labeled isomorphism is constructed from these data.
No regularity of the exceptional top, decoder conclusion or class equality
is assumed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10
open Classical Boltzmann.HardSphere
noncomputable section

/-- Exact coordinate readbacks for the existing full finite carrier. -/
structure TruncationFullCodeRealization
    {scales : RealScaleSequence}
    {ell : PositiveCumulantLayerIndex scales.layers}
    {m R s : PositiveCumulantLayerIndex ell.1 → ℕ} {P s0 : ℕ} {H : Finset ℕ}
    (code : Proposition72FullCodeChoices (PositiveCumulantLayerIndex ell.1)
      (Proposition72CodeInterface ell) m R s P
      (proposition72InterfaceLower ell) (proposition72InterfaceUpper ell)
      (proposition72FirstLayer ell) (proposition72LastLayer ell) s0 H)
    {M : LabeledMolecule} (source : Proposition72LayeredCodeGeometry ell M) : Prop where
  rootSet : M.labels.rootLabelSet M.data.layers = H
  incidence : ∀ k, proposition72ActualCutIncidenceCode M (source.physicalLayer k) =
    (code.1 k).realized.1
  roots : ∀ k, ((RealScaleTruncationFClauses.codeFiber source) (fun j => (code.1 j).realized) incidence k).roots = (code.2.1 k).1
  initialLinks :
    ((RealScaleTruncationFClauses.codeFiber source) (fun j => (code.1 j).realized) incidence (proposition72FirstLayer ell)).links =
      code.2.2.2.1.1
  matchingGraphs : ∀ boundary : Proposition72CodeInterface ell,
    (RealScaleTruncationFClauses.codeMatchingGraph source) (fun j => (code.1 j).realized) incidence
      (proposition72InterfaceLower ell boundary) (proposition72InterfaceUpper ell boundary)
      (proposition72Interface_adjacent ell boundary) = (code.2.2.1 boundary).1
  terminalLabels :
    ((RealScaleTruncationFClauses.codeFiber source) (fun j => (code.1 j).realized) incidence (proposition72LastLayer ell)).rootLabelGraph =
      code.2.2.2.2.1

namespace TruncationFullCodeRealization
variable {scales : RealScaleSequence}
variable {ell : PositiveCumulantLayerIndex scales.layers}
variable {m R s : PositiveCumulantLayerIndex ell.1 → ℕ} {P s0 : ℕ} {H : Finset ℕ}
variable {code : Proposition72FullCodeChoices (PositiveCumulantLayerIndex ell.1)
  (Proposition72CodeInterface ell) m R s P
  (proposition72InterfaceLower ell) (proposition72InterfaceUpper ell)
  (proposition72FirstLayer ell) (proposition72LastLayer ell) s0 H}
variable {M N : LabeledMolecule}
variable {source : Proposition72LayeredCodeGeometry ell M}
variable {target : Proposition72LayeredCodeGeometry ell N}

/-- Noninitial link coordinates are genuinely empty on the actual original
cut, in the same canonical code carrier used by the reader. -/
theorem noninitialLinks_empty (realization : TruncationFullCodeRealization code source)
    (k : PositiveCumulantLayerIndex ell.1) (notFirst : k ≠ proposition72FirstLayer ell) :
    ((RealScaleTruncationFClauses.codeFiber source) (fun j => (code.1 j).realized) realization.incidence k).links = ∅ := by
  apply Finset.card_eq_zero.mp
  rw [Proposition72PresentationOfCode.links_card]
  change M.data.layerCutInitialLinkCount (source.physicalLayer k) = 0
  apply M.data.layerCutInitialLinkCount_of_ne_one
  intro same
  exact notFirst (Subtype.ext same)

private theorem links_eq (left : TruncationFullCodeRealization code source)
    (right : TruncationFullCodeRealization code target) (k : PositiveCumulantLayerIndex ell.1) :
    ((RealScaleTruncationFClauses.codeFiber source) (fun j => (code.1 j).realized) left.incidence k).links =
      ((RealScaleTruncationFClauses.codeFiber target) (fun j => (code.1 j).realized) right.incidence k).links := by
  by_cases first : k = proposition72FirstLayer ell
  · subst k
    exact left.initialLinks.trans right.initialLinks.symm
  · exact (left.noninitialLinks_empty k first).trans (right.noninitialLinks_empty k first).symm

private theorem graphs_eq (left : TruncationFullCodeRealization code source)
    (right : TruncationFullCodeRealization code target)
    (previous current : PositiveCumulantLayerIndex ell.1) (adjacent : previous.1 + 1 = current.1) :
    (RealScaleTruncationFClauses.codeMatchingGraph source) (fun j => (code.1 j).realized) left.incidence previous current adjacent =
      (RealScaleTruncationFClauses.codeMatchingGraph target) (fun j => (code.1 j).realized) right.incidence previous current adjacent := by
  obtain ⟨boundary, rfl, rfl⟩ := proposition72Interface_covers ell previous current adjacent
  exact (left.matchingGraphs boundary).trans (right.matchingGraphs boundary).symm

/-- Equal actual full readbacks recover the original labeled molecule. -/
def originalLabeledIso (left : TruncationFullCodeRealization code source)
    (right : TruncationFullCodeRealization code target) : LabeledMoleculeIso M N :=
  (RealScaleTruncationFClauses.codeLabeledIso source) (fun k => (code.1 k).realized) left.incidence target right.incidence
    (links_eq left right) (fun k => (left.roots k).trans (right.roots k).symm)
    (graphs_eq left right) (left.terminalLabels.trans right.terminalLabels.symm)

end TruncationFullCodeRealization

namespace RealScaleTruncationFClauses
variable {scales : RealScaleSequence} {Gamma : ℕ}
variable {ell : PositiveCumulantLayerIndex scales.layers} {M : LabeledMolecule}
variable (source : RealScaleTruncationFClauses scales Gamma ell M)
variable (dimension : 1 ≤ scales.dimension)
variable (small : (Gamma : ℝ) + 2 ≤ |Real.log scales.epsilon|)
variable {H : Finset ℕ} (rootSet : M.labels.rootLabelSet M.data.layers = H)

private theorem actualIncidence (k : PositiveCumulantLayerIndex ell.1) :
    proposition72ActualCutIncidenceCode M (source.physicalLayer k) =
      ((source.fullCode dimension small rootSet).1 k).realized.1 :=
  (source.finiteLayerFamily_readback dimension small k).symm

private theorem actualRoots (k : PositiveCumulantLayerIndex ell.1) :
    ((codeFiber source.codeGeometry) (fun j => ((source.fullCode dimension small rootSet).1 j).realized)
      (actualIncidence source dimension small rootSet) k).roots =
      ((source.fullCode dimension small rootSet).2.1 k).1 := rfl

private theorem actualInitialLinks :
    ((codeFiber source.codeGeometry) (fun j => ((source.fullCode dimension small rootSet).1 j).realized)
      (actualIncidence source dimension small rootSet) (proposition72FirstLayer ell)).links =
      (source.fullCode dimension small rootSet).2.2.2.1.1 := rfl

private theorem actualLines (k : PositiveCumulantLayerIndex ell.1) :
    ((codeFiber source.codeGeometry) (fun j => ((source.fullCode dimension small rootSet).1 j).realized)
      (actualIncidence source dimension small rootSet) k).lines =
      (source.finitePresentation dimension small k).lines := rfl

private theorem actualMatching (boundary : Proposition72CodeInterface ell) :
    (codeMatchingGraph source.codeGeometry) (fun j => ((source.fullCode dimension small rootSet).1 j).realized)
      (actualIncidence source dimension small rootSet)
      (proposition72InterfaceLower ell boundary) (proposition72InterfaceUpper ell boundary)
      (proposition72Interface_adjacent ell boundary) =
      ((source.fullCode dimension small rootSet).2.2.1 boundary).1 := by
  unfold codeMatchingGraph
  rw [actualLines, actualLines]
  rfl

private theorem actualTerminalLabels :
    ((codeFiber source.codeGeometry) (fun j => ((source.fullCode dimension small rootSet).1 j).realized)
      (actualIncidence source dimension small rootSet) (proposition72LastLayer ell)).rootLabelGraph =
      (source.fullCode dimension small rootSet).2.2.2.2.1 := rfl

/-- Every actual full truncation reader supplies every literal coordinate
readback. Reconstruction is a theorem, not an extra source field. -/
theorem fullCode_realization :
    TruncationFullCodeRealization
      (m := source.atomProfile) (R := source.extraProfile) (s := source.rootProfile)
      (P := scales.proposition72LineCap) (s0 := M.initialLinkParticleNumber) (H := H)
      (source.fullCode dimension small rootSet) source.codeGeometry where
  rootSet := rootSet
  incidence := actualIncidence source dimension small rootSet
  roots := actualRoots source dimension small rootSet
  initialLinks := actualInitialLinks source dimension small rootSet
  matchingGraphs := actualMatching source dimension small rootSet
  terminalLabels := actualTerminalLabels source dimension small rootSet

end RealScaleTruncationFClauses
end
end Boltzmann.Molecule.Section10

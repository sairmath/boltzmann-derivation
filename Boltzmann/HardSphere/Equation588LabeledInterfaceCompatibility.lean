module

public import Boltzmann.HardSphere.Equation587ExactRegularRepresentativeSequence
public import Boltzmann.Molecule.Equation588AdjacentInterfaceNaturality
public import Boltzmann.HardSphere.Equation588PiecewisePushoutEquiv

/-!
# Sequence-interface compatibility from supported incoming labels

Source: Definition 3.3, printed page 26; current root sets in (5.87)
and same-line adjacent merging before (5.88), printed pages 57--58,
of the locked arXiv:2408.07818v3 paper.

Piecewise root-label isomorphisms determine equality of current root sets
at POSITIVE layers. No equality of H0 or the full root family is assumed
or concluded. For each actual adjacent pair, the extra labeling law
preserves only next-piece source lines carrying a current-root label.
All root and coverage certificates are derived from the two sequences.

CYCLE 222's local matching square then gives the exact sequence interface
square. The common-H target interface is explicitly identified with its
original target interface by label injectivity, not silent dependent casts.
The packaged result supplies precisely the compatibility predicate used
by the complete pushout and implemented-line constructions. Physical-label
isomorphisms discharge the supported law. Bare root-label isomorphisms do
not. No first-piece incoming or H0 label obligation is introduced.

These are exact input bridges, not coarse source-class independence,
a full global molecule isomorphism, reverse coverage, enumeration, or (5.88).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- Piecewise root-label equivalence determines each positive literal
current root set; this statement says nothing about the index zero. -/
theorem equation588LabeledPieceIso_currentRoots_eq
    (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (pieceIso : ∀ k, LabeledMoleculeIso (source.pieces k).1 (target.pieces k).1)
    (current : PositiveCumulantLayerIndex ell.1) :
    source.roots (equation587CurrentRootIndex current) =
      target.roots (equation587CurrentRootIndex current) := by
  rw [← source.piece_rootLabelSet_eq current, ← target.piece_rootLabelSet_eq current]
  exact rootLabelSet_eq_of_labeledMoleculeIso (pieceIso current)

/-- The full adjacent sequence-interface matching square follows from
root-label preservation on the current piece and incoming-label preservation
only on the required source lines in the next piece. -/
theorem equation588LabeledPieceIso_interfaceLineEquiv_natural
    (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (pieceIso : ∀ k, LabeledMoleculeIso (source.pieces k).1 (target.pieces k).1)
    (current next : PositiveCumulantLayerIndex ell.1)
    (hnext : current.1 + 1 = next.1)
    (hlabels : ∀ line : (source.pieces next).1.data.incidence.Line,
      (source.pieces next).1.labels line ∈
          source.roots (equation587CurrentRootIndex current) →
        (target.pieces next).1.labels
            ((pieceIso next).dataIso.incidenceIso.lineEquiv line) =
          (source.pieces next).1.labels line)
    (line : RootLine (source.pieces current).1.data.layers) :
    (pieceIso next).dataIso.incidenceIso.lineEquiv
        ((source.interfaceLineEquiv current next hnext line).1) =
      (target.interfaceLineEquiv current next hnext
        ((pieceIso current).dataIso.rootLineEquiv line)).1 := by
  have rootEqual := equation588LabeledPieceIso_currentRoots_eq
    source target pieceIso current
  have sourceCoverage : source.roots (equation587CurrentRootIndex current) ⊆
      (source.pieces next).1.labels.labelSet := by
    rw [equation587CurrentRootIndex_eq_previousRootIndex_of_succ current next hnext]
    exact source.previousRoot_subset_labelSet next
  have targetCoverage : source.roots (equation587CurrentRootIndex current) ⊆
      (target.pieces next).1.labels.labelSet := by
    rw [rootEqual,
      equation587CurrentRootIndex_eq_previousRootIndex_of_succ current next hnext]
    exact target.previousRoot_subset_labelSet next
  have natural := LineLabeling.adjacentInterfaceLineEquiv_natural
    (pieceIso current) (pieceIso next).dataIso
    (source.roots (equation587CurrentRootIndex current))
    (source.piece_rootLabelSet_eq current) sourceCoverage
    ((target.piece_rootLabelSet_eq current).trans rootEqual.symm)
    targetCoverage hlabels line
  calc
    _ = (LineLabeling.adjacentInterfaceLineEquiv
        (target.pieces current).1 (target.pieces next).1
        (source.roots (equation587CurrentRootIndex current))
        ((target.piece_rootLabelSet_eq current).trans rootEqual.symm)
        targetCoverage ((pieceIso current).dataIso.rootLineEquiv line)).1 := natural
    _ = _ := by
      apply (target.pieces next).1.labels.injective
      rw [LineLabeling.adjacentInterfaceLineEquiv_label,
        target.interfaceLineEquiv_label]

/-- Physical-label isomorphisms explicitly discharge the supported
incoming law on every actual adjacent pair. -/
theorem equation588PhysicalPieceIso_interfaceLineEquiv_natural
    (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (pieceIso : ∀ k, PhysicalLabeledMoleculeIso (source.pieces k).1 (target.pieces k).1)
    (current next : PositiveCumulantLayerIndex ell.1)
    (hnext : current.1 + 1 = next.1)
    (line : RootLine (source.pieces current).1.data.layers) :
    (pieceIso next).dataIso.incidenceIso.lineEquiv
        ((source.interfaceLineEquiv current next hnext line).1) =
      (target.interfaceLineEquiv current next hnext
        ((pieceIso current).dataIso.rootLineEquiv line)).1 :=
  equation588LabeledPieceIso_interfaceLineEquiv_natural source target
    (fun k => (pieceIso k).toLabeledMoleculeIso) current next hnext
    (fun matched _belongs => (pieceIso next).label_map matched) line

/-- The per-adjacent incoming law supplies exactly the compatibility
predicate consumed by the explicit tagged-line and pushout equivalences.
There is no incoming-law obligation for the first piece or for H0. -/
theorem equation588LabeledPieceIso_interfaceCompatible
    (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (pieceIso : ∀ k, LabeledMoleculeIso (source.pieces k).1 (target.pieces k).1)
    (hlabels : ∀ (current next : PositiveCumulantLayerIndex ell.1)
      (_hnext : current.1 + 1 = next.1)
      (line : (source.pieces next).1.data.incidence.Line),
      (source.pieces next).1.labels line ∈
          source.roots (equation587CurrentRootIndex current) →
        (target.pieces next).1.labels
            ((pieceIso next).dataIso.incidenceIso.lineEquiv line) =
          (source.pieces next).1.labels line) :
    Equation588PiecewiseInterfaceCompatible source target
      (fun k => (pieceIso k).dataIso) := by
  intro current next hnext line
  exact equation588LabeledPieceIso_interfaceLineEquiv_natural
    source target pieceIso current next hnext (hlabels current next hnext) line

/-- Piecewise physical-label isomorphisms provide the exact interface
compatibility without imposing any root-family equality or extra label law. -/
theorem equation588PhysicalPieceIso_interfaceCompatible
    (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (pieceIso : ∀ k, PhysicalLabeledMoleculeIso (source.pieces k).1 (target.pieces k).1) :
    Equation588PiecewiseInterfaceCompatible source target
      (fun k => (pieceIso k).dataIso) := by
  intro current next hnext line
  exact equation588PhysicalPieceIso_interfaceLineEquiv_natural
    source target pieceIso current next hnext line

end

end Boltzmann.HardSphere

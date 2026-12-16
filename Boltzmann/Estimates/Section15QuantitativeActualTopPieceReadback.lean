module

public import Boltzmann.Estimates.Section6ActualPositiveLayerTruncationClassReadback
public import Boltzmann.Estimates.Section15QuantitativeTreeTopProvenance

/-!
# Section 15: the actual top-piece readback and the same-E core provenance

Source: arXiv:2408.07818v3, printed page 178 (proof of Proposition 6.3
assuming Proposition 15.1: the top layer `Mℓ` of the class is cut first and
Proposition 15.1 runs on it), the appended positive-layer truncation source
(the temporal layers of (5.88), printed pages 57--58, with the exceptional
top layer of (5.96)--(5.97), printed pages 59--60).

FRONT's actual positive-layer truncation source appends the one-layer top
representative `M` (with its Remark 5.13 normalization) to the actual lower
regular history.  This module reads the top back:

* every piece of the appended sequence is full: the lower pieces by the
  actual `FullSource`, the terminal one by the fullness of `M`
  (`appendPiece_lower`, `appendPiece_terminal`);
* the complete native cut of the candidate at its terminal layer is the
  terminal piece (`Section5ExceptionalTerminalCut.full_nativeCut_sourcePiece_dataIso`),
  the terminal layer is the top layer
  (`Section15StructuralEngine.equation588CandidateTerminalPieceLayer_eq_top`),
  the terminal piece is the normalized `M`, whose data are those of `M`
  (`remark513NormalizedRepresentativeIso`): `decorated_topPieceReadback`;
* the readback moves along a whole data isomorphism to any representative of
  the same whole class (`MoleculeDataIso.Section5LayerCut.dataIso` at the two
  top layers, the same layer by `bounds_eq`): `topPieceReadback_of_dataIso`;
* with FRONT's same-E provenance of the top class (`originalExtendedTopProvenance`:
  the actual root padding of the first-bad core is `M`) this gives
  `TopCoreProvenance` for the literal representative and for the
  quotient-out representative of the attained whole class, in the branch
  `Γ < ρ(Mℓ)` (`actualSource_topCoreProvenance`,
  `actualWholeClass_topCoreProvenance`).

No caller isomorphism, readback or fullness premise is used: all of them are
read from the actual source.

Nonclaims: only atoms, ports, edges, kinds, forms and sides of the core are
matched with `N₂`; nothing about particle lines or initial links of the core
is derived; nothing about Proposition 15.1 or 6.3 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeActualTopPieceReadback

open Classical Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Estimates.Section15QuantitativeTree
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5InitialGainFullSourcePaperSum Section5InitialGainRecursiveSource
open Section5FullSourcePaperHistory (normalizedSections)
open Section15StructuralEngine
open Boltzmann.Estimates.Section6ActualTruncationPreviousCorrelationSource
open Boltzmann.Estimates.Section6ActualPositiveLayerTruncationSplice
open Boltzmann.Estimates.Section6ActualPositiveLayerTruncationJointBirthChart
open Boltzmann.Estimates.Section6ActualPositiveLayerTruncationQualification
open Boltzmann.Estimates.Section6ActualPositiveLayerTruncationPhysicalCover
open Boltzmann.Estimates.Section6ActualPositiveLayerTruncationClassReadback
open scoped NNReal

noncomputable section

/-- **The readback moves along a whole data isomorphism**: the two native top
cuts are isomorphic (`Section5LayerCut.dataIso` at the two top layers). -/
theorem topPieceReadback_of_dataIso {literal out : InitialGainMolecule} {Mtop : LabeledMolecule}
    (φ : MoleculeDataIso literal.molecule.data out.molecule.data)
    (readback : TopPieceReadback literal Mtop) : TopPieceReadback out Mtop := by
  obtain ⟨χ⟩ := readback
  have same : (literal.molecule.data.layers.bounds.top).1 =
      (out.molecule.data.layers.bounds.top).1 := by
    change literal.molecule.data.layers.bounds.ellHi = out.molecule.data.layers.bounds.ellHi
    rw [φ.bounds_eq]
  exact Nonempty.intro ((MoleculeDataIso.Section5LayerCut.dataIso φ _ _ same
    literal.molecule.wellFormed out.molecule.wellFormed).symm.trans χ)

section Actual

variable {parameters : Proposition325Parameters} {i : PositiveCumulantLayerIndex parameters.L}
  {s : ℕ} (nextBound : i.1 + 1 ≤ parameters.L)

/-- **The actual top-piece readback of the appended truncation source**: the
native top cut of the decorated whole molecule is the top representative. -/
theorem decorated_topPieceReadback (M : Definition57OneLayerMolecule (i.1 + 1))
    (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
    (topFull : M.molecule.data.IsFull)
    (H : RetainedSets M.molecule.data.incidence.lineCount)
    (source : FullSource parameters i H.1) :
    TopPieceReadback (actualPositiveLayerTruncationDecorated nextBound M roots H source)
      M.molecule := by
  let regular := Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1
  let S := actualJointBirthSequence nextBound M roots H source
  have allFull : ∀ piece, (S.pieces piece).1.data.IsFull := by
    intro piece
    change (appendPiece regular nextBound (actualJointBirthTop M roots) M.isSingleLayerAt
      piece).1.data.IsFull
    by_cases bounded : piece.1 ≤ i.1
    · rw [appendPiece_lower regular nextBound (actualJointBirthTop M roots) M.isSingleLayerAt
        piece bounded]
      exact source.2 (priorIndex nextBound piece bounded)
    · rw [appendPiece_terminal regular nextBound (actualJointBirthTop M roots) M.isSingleLayerAt
        piece bounded]
      exact topFull
  have hterm : (S.pieces (equation587TerminalPositiveLayer (nextIndex i nextBound))).1 =
      actualJointBirthTop M roots :=
    appendPiece_terminal regular nextBound (actualJointBirthTop M roots) M.isSingleLayerAt _
      (by change ¬ i.1 + 1 ≤ i.1; omega)
  obtain ⟨iso, -, -⟩ := Section5ExceptionalTerminalCut.full_nativeCut_sourcePiece_dataIso S
    (equation587TerminalPositiveLayer (nextIndex i nextBound)) allFull
  rw [Section15StructuralEngine.equation588CandidateTerminalPieceLayer_eq_top S, hterm] at iso
  exact Nonempty.intro (iso.trans (remark513NormalizedRepresentativeIso M.molecule s roots).dataIso.symm)

variable (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n) {d : ℕ}

/-- The top-piece readback of the literal representative of an actual source. -/
theorem actualSource_topPieceReadback (src : ActualPositiveTruncationSource parameters i nextBound d s) :
    TopPieceReadback (actualPositiveTruncationSourceRepresentative nextBound two src).1
      (Quotient.out src.1.1).1.molecule :=
  decorated_topPieceReadback nextBound (Quotient.out src.1.1).1 (Quotient.out src.1.1).2.2.2.2
    (Quotient.out src.1.1).2.1 src.2.1 src.2.2

/-- The top-piece readback of the quotient-out representative of the whole
class attained by an actual source. -/
theorem actualWholeClass_topPieceReadback
    (src : ActualPositiveTruncationSource parameters i nextBound d s) :
    TopPieceReadback (Quotient.out (actualPositiveTruncationSourceToWholeClass nextBound two src)).1
      (Quotient.out src.1.1).1.molecule := by
  obtain ⟨φ⟩ := Quotient.exact
    (Quotient.out_eq (actualPositiveTruncationSourceToWholeClass nextBound two src))
  exact topPieceReadback_of_dataIso φ.symm.moleculeIso.dataIso
    (actualSource_topPieceReadback nextBound two src)

/-- **The same-E core provenance of an actual class top**: FRONT's provenance
of the top class plus the actual top-piece readback, in the branch
`Γ < ρ(Mℓ)`. -/
theorem topCoreProvenance_of_actualReadback {Gamma : ℕ}
    (src : ActualPositiveTruncationSource parameters i nextBound d s)
    {whole : InitialGainMolecule}
    (readback : TopPieceReadback whole (Quotient.out src.1.1).1.molecule)
    (lowest : 1 ≤ whole.molecule.data.layers.bounds.ellLo)
    (large : TopRecollisionLarge Gamma whole) :
    Nonempty (TopCoreProvenance whole d parameters.epsilon) := by
  obtain ⟨χ⟩ := readback
  obtain ⟨N, current, certificate, query, regular, localBound, index, -, -, -, ⟨padding⟩⟩ :=
    src.1.2
  exact topCoreProvenance_of_padding certificate regular parameters.tau localBound index
    (i.1 + 1) s (Quotient.out src.1.1).1.molecule padding χ lowest
    (topAtoms_nonempty_of_large large)

/-- **`TopCoreProvenance` for the literal representative of an actual
source**, in the branch `Γ < ρ(Mℓ)`. -/
theorem actualSource_topCoreProvenance {Gamma : ℕ}
    (src : ActualPositiveTruncationSource parameters i nextBound d s)
    (large : TopRecollisionLarge Gamma (actualPositiveTruncationSourceRepresentative nextBound two src).1) :
    Nonempty (TopCoreProvenance (actualPositiveTruncationSourceRepresentative nextBound two src).1 d
      parameters.epsilon) :=
  topCoreProvenance_of_actualReadback nextBound src (actualSource_topPieceReadback nextBound two src)
    (le_of_eq (actualPositiveTruncationSourceRepresentative nextBound two src).2.1.1.symm) large

/-- **`TopCoreProvenance` for the quotient-out representative of the whole
class attained by an actual source**, in the branch `Γ < ρ(Mℓ)`. -/
theorem actualWholeClass_topCoreProvenance {Gamma : ℕ}
    (src : ActualPositiveTruncationSource parameters i nextBound d s)
    (large : TopRecollisionLarge Gamma
      (Quotient.out (actualPositiveTruncationSourceToWholeClass nextBound two src)).1) :
    Nonempty (TopCoreProvenance
      (Quotient.out (actualPositiveTruncationSourceToWholeClass nextBound two src)).1 d
      parameters.epsilon) :=
  topCoreProvenance_of_actualReadback nextBound src
    (actualWholeClass_topPieceReadback nextBound two src)
    (le_of_eq (Quotient.out (actualPositiveTruncationSourceToWholeClass nextBound two src)).2.1.1.symm)
    large

end Actual

end
end Boltzmann.Estimates.Section15QuantitativeActualTopPieceReadback

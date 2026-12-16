module

public import Boltzmann.Estimates.Section15QuantitativeTreeAssemblyStatement
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBCore
public import Boltzmann.Estimates.Section92ActualOBornEmptyEnds

/-!
# Section 15 supplied class rate: the exported DOWN branch (named hypothesis)

Locked source: arXiv:2408.07818v3, printed page 178 (proof of Proposition 6.3 assuming
Proposition 15.1: the DOWN alternative, cut `M_ℓ` as free, Proposition 15.1 on the E-word core,
DOWN on `M_{<ℓ}`, with the printed lower bound `υ/2 + (d−1)κ`), and the per-leaf (9.81) of
Section 9.2 (printed p. 90), which reads an Output only through its word, the legality of its
leaves and two per-leaf facts: the (9.23) separation of the `{33B}` components on the goodness
restriction and the absence of O-born empty ends.

The per-class rate of the supplied truncation classes
(`Section15SuppliedClassRateStatement.Section15SuppliedClassRate`) is assembled on the per-leaf
route. Its artificial-root sequences (both alternatives of (3.7)) run the per-leaf engine on the
artificial-root carrier `M°^{+j}` with the PROVED Chapter 15 caps exports
(`Section15Export.c12_section15CapsStatement_noOBorn`, `CapsProducerNoOBorn.perLeaf`). The only
Output it does not have is the DOWN Output with the two per-leaf facts. This module freezes that
named hypothesis:

* `WordPerLeafExports input word`: the two per-leaf facts of a word, stated on the word itself
  (they are, literally, `ThirtyThreeBSeparatedOnRestrictionCore` and `NoOBornEmptyEndCore` of
  every per-leaf core with this word: `WordPerLeafExports.separatedCore`,
  `WordPerLeafExports.noOBornCore`);
* `DownBranchExportedProducer`, `DownBranchExportedStatement`: the published
  `DownBranchProducer` / `DownBranchStatement` (same quantifiers, same order, same premises,
  same ledger `υ/2 + (d−1)κ`), with every DOWN `BranchOutput` carrying `WordPerLeafExports`;
  `downBranchStatement_of_exported` forgets the facts.

Nonclaims: the exported DOWN statement is NOT proved here (it is the DOWN export node); nothing
about a rate is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15SuppliedClassRateExports

open Classical Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.HardSphere.Proposition97Qualified
open Boltzmann.Estimates.Section15QuantitativeCount
open Boltzmann.Estimates.Section15QuantitativeTreeRemoval
open Boltzmann.Estimates.Section15QuantitativeTree
open Boltzmann.Estimates.Section15QuantitativeTreeAssembly
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open Boltzmann.Estimates.Section92ActualOBornEmptyEnds

noncomputable section

/-! ## The two per-leaf facts of a word -/

/-- **The two per-leaf facts of a word read by the Section 9.2 per-leaf engine**, stated on the
word itself: the (9.23) separation of the two atoms of every `{33B}` component of every leaf on
GAIN's goodness restriction, and no deletion prefix of a leaf splicing an empty end. -/
structure WordPerLeafExports {source : InitialGainMolecule} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source .regular d epsilon) (word : Word source d) : Prop where
  separated : ∀ leaf : Leaf word, ∀ state ∈ (goodnessContext input word leaf).restriction,
    ∀ X ∈ outputMolecule word leaf, X.IsThirtyThreeB →
      ∀ x y, X.atoms = {x, y} →
        ThirtyThreeB.SeparatedAt (word.target leaf.1).incidence d epsilon x y state
  noOBorn : ∀ leaf : Leaf word, (word.trace leaf.1).SplicesNoEmptyEnd

section Core

variable {source : InitialGainMolecule} {d : ℕ} {epsilon : ℝ} {constants : Constants}
  {input : QualifiedSourceInput source .regular d epsilon}

/-- The separation fact is `ThirtyThreeBSeparatedOnRestrictionCore` of every per-leaf core with
this word. -/
theorem WordPerLeafExports.separatedCore (output : PerLeafCore constants input)
    (exports : WordPerLeafExports input output.word) :
    ThirtyThreeBSeparatedOnRestrictionCore output :=
  exports.separated

/-- The trace fact is `NoOBornEmptyEndCore` of every per-leaf core with this word. -/
theorem WordPerLeafExports.noOBornCore (output : PerLeafCore constants input)
    (exports : WordPerLeafExports input output.word) :
    NoOBornEmptyEndCore output :=
  exports.noOBorn

end Core

/-! ## The exported DOWN branch -/

/-- **The DOWN producer with the per-leaf facts**: `DownBranchProducer` (same premises, same
quantifier order, same printed lower bound `υ/2 + (d−1)κ(M°)`), where every DOWN
`BranchOutput` on the aligned regular input of `M° = removal M` carries `WordPerLeafExports`. -/
def DownBranchExportedProducer (d Gamma L : ℕ) (constants : Constants) (epsilonZero : ℝ) :
    Prop :=
  ∀ parameters : Proposition325Parameters,
    parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
    parameters.epsilon < epsilonZero →
    ∀ ell : PositiveCumulantLayerIndex parameters.L, ∀ source : InitialGainMolecule,
      TruncationQualified (parameters.fParameters ell) source →
      TopRecollisionLarge parameters.Gamma source →
      LinkQualified source →
      Nonempty (TopCoreProvenance source d parameters.epsilon) →
      ∀ input : QualifiedSourceInput (removal source) .regular d parameters.epsilon,
        ActualInputAligned parameters input →
        ∃ output : BranchOutput constants input
            (RawIncidence.upsilon d / 2 + ((d : ℝ) - 1) * (truncationTopKappa (removal source) : ℝ)),
          WordPerLeafExports input output.word

/-- **The exported DOWN statement** (the named hypothesis of the supplied class rate):
`DownBranchStatement` with the per-leaf facts, with its quantifier order: one case base before
`L`; per `L` constants and `ε₀ ∈ (0, 1]`. -/
def DownBranchExportedStatement (d Gamma : ℕ) : Prop :=
  ∃ caseBase : ℝ, 1 ≤ caseBase ∧ ∀ L : ℕ,
    ∃ constants : Constants, constants.caseBase = caseBase ∧
      ∃ epsilonZero : ℝ, 0 < epsilonZero ∧ epsilonZero ≤ 1 ∧
        DownBranchExportedProducer d Gamma L constants epsilonZero

/-- Forgetting the per-leaf facts gives the published DOWN producer. -/
theorem downBranchProducer_of_exported {d Gamma L : ℕ} {constants : Constants}
    {epsilonZero : ℝ} (exported : DownBranchExportedProducer d Gamma L constants epsilonZero) :
    DownBranchProducer d Gamma L constants epsilonZero := by
  intro parameters compatible sameL sameGamma small ell source qualified large links provenance
    input aligned
  obtain ⟨output, _⟩ := exported parameters compatible sameL sameGamma small ell source qualified
    large links provenance input aligned
  exact ⟨output⟩

/-- Forgetting the per-leaf facts gives the published DOWN statement. -/
theorem downBranchStatement_of_exported {d Gamma : ℕ}
    (exported : DownBranchExportedStatement d Gamma) : DownBranchStatement d Gamma := by
  obtain ⟨caseBase, baseOne, perLayers⟩ := exported
  refine ⟨caseBase, baseOne, fun L => ?_⟩
  obtain ⟨constants, sameBase, epsilonZero, positive, atMostOne, producer⟩ := perLayers L
  exact ⟨constants, sameBase, epsilonZero, positive, atMostOne,
    downBranchProducer_of_exported producer⟩

end

end Boltzmann.Estimates.Section15SuppliedClassRateExports

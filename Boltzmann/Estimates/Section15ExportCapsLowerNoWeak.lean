module

public import Boltzmann.Estimates.Prop97Section15CapsProducer
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBCore

/-!
# Section 15 exports: the Chapter 15 caps Outputs keep the lower no-weak export

Locked arXiv:2408.07818v3: proof of Proposition 6.3 assuming Proposition 15.1,
Case 2 (printed p. 178); Proposition 9.7 (printed pp. 84–85); the lower gaps
(9.23) of Proposition 9.3(2) (printed pp. 78–82).

`c12_prop97_section15Caps_export` (`Prop97Section15CapsProducer`) gives, for
every regular qualified member of the Chapter 15 caps `artificialParameters`
and every aligned input, a qualified `Output` together with GAIN's lower
no-weak export `LowerNoWeakExport`. The statement `c12_section15CapsStatement`
of the same module keeps only an `OutputAtRoots` for each explicit root set.
That structure cannot carry the export, which is typed on `Output`. This module
keeps the `Output` and its export:

* `outputAtRoots`: the `OutputAtRoots` of an `Output` at an explicit root set
  of its source, with the same word. It is the construction of
  `nonempty_outputAtRoots_of_output`, kept as data, so that a consumer reads
  the export and the (9.51) estimate at the roots on one word.
* `CapsProducerLowerNoWeak` and `CapsStatementLowerNoWeak`: twins of the tree
  interface's `Section15CapsProducer` and `Section15CapsStatement` with the same
  constants, threshold and quantifiers. They return an `Output` with the export
  instead of an `OutputAtRoots` for each root set; the root sets come back
  through `outputAtRoots` (`capsProducer_of_lowerNoWeak`,
  `capsStatement_of_lowerNoWeak`).
* `c12_section15CapsStatement_lowerNoWeak`: the twin of
  `c12_section15CapsStatement`, from the same producer and with the same case
  base.
* `separated_of_lowerNoWeak` (probe (e) of the B6.5b study) and
  `CapsProducerLowerNoWeak.separated`: the export gives the Section 9.2
  per-leaf hypothesis `ThirtyThreeBSeparatedOnRestrictionCore` of the Output's
  per-leaf core. The `NoTwoOvSegments` it needs is read from the carrier's
  qualification.

Nonclaims: there is no new producer. Nothing is asserted about the relayering
from the carrier `M°^{+j}` to `M°`, the Section 9.2 rate or Proposition 6.3.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15Export

open Classical Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.HardSphere.Proposition97Qualified
open Boltzmann.Estimates.Section15QuantitativeTree
open Boltzmann.Estimates.Section15QuantitativeTreeArtificialRoot
open Boltzmann.Molecule.MixedFixedRootComposition.Blocks

noncomputable section

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}

/-! ## An Output at explicit roots, with the same word -/

/-- **The `OutputAtRoots` of an `Output`** at an explicit root set of the same
source, with the same word, legality, leaf count, classification and once-gain
ledger. The root count is `rootCard` (`q97_qualified_rootCard_eq`), so the
(9.51) estimate is unchanged. -/
def outputAtRoots {constants : Constants} {input : QualifiedSourceInput source family d epsilon}
    (roots : ExplicitRoots source) (output : Output constants input) :
    OutputAtRoots constants roots input where
  word := output.word
  legal := output.legal
  leafCount := output.leafCount
  classified := output.classified
  paidOnce := output.paidOnce
  estimate leaf := by
    have hroot := q97_qualified_rootCard_eq roots
    have hloss : errorLossAtRoots constants family roots = errorLoss constants family source := by
      cases family <;> simp [errorLossAtRoots, errorLoss, hroot]
    have hest := output.estimate leaf
    unfold NineFiftyOne at hest
    unfold NineFiftyOneAtRoots
    rw [hloss, ← hroot]
    exact hest

@[simp] theorem outputAtRoots_word {constants : Constants}
    {input : QualifiedSourceInput source family d epsilon} (roots : ExplicitRoots source)
    (output : Output constants input) : (outputAtRoots roots output).word = output.word :=
  rfl

/-! ## The Chapter 15 caps statement keeping the export -/

/-- **Twin of `Section15CapsProducer` keeping the export**: every regular
qualified member of the Chapter 15 caps `artificialParameters` and every
aligned regular qualified input admit a qualified `Output` with GAIN's lower
no-weak export. -/
def CapsProducerLowerNoWeak (d Gamma L : ℕ) (constants : Constants) (epsilonZero : ℝ) : Prop :=
  ∀ parameters : Proposition325Parameters,
    parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
    parameters.epsilon < epsilonZero →
    ∀ ell : PositiveCumulantLayerIndex parameters.L, ∀ carrier : InitialGainMolecule,
      QualifiedMember (artificialParameters parameters ell) .regular carrier →
      ∀ input : QualifiedSourceInput carrier .regular d parameters.epsilon,
        ActualInputAligned parameters input →
        ∃ output : Output constants input, LowerNoWeakExport output

/-- **Twin of `Section15CapsStatement` keeping the export**, with its quantifier
order: one `caseBase` before `L`, then constants and `ε₀` before the
parameters, the layer and the carrier. -/
def CapsStatementLowerNoWeak (d Gamma : ℕ) : Prop :=
  ∃ caseBase : ℝ, 1 ≤ caseBase ∧ ∀ L : ℕ,
    ∃ constants : Constants, constants.caseBase = caseBase ∧
      ∃ epsilonZero : ℝ, 0 < epsilonZero ∧ epsilonZero ≤ 1 ∧
        CapsProducerLowerNoWeak d Gamma L constants epsilonZero

/-- Forgetting the export gives the tree interface's `Section15CapsProducer`,
for every explicit root set (`outputAtRoots`). -/
theorem capsProducer_of_lowerNoWeak {d Gamma L : ℕ} {constants : Constants}
    {epsilonZero : ℝ} (caps : CapsProducerLowerNoWeak d Gamma L constants epsilonZero) :
    Section15CapsProducer d Gamma L constants epsilonZero := by
  intro parameters compatible sameL sameGamma small ell carrier member roots input aligned
  obtain ⟨output, _⟩ :=
    caps parameters compatible sameL sameGamma small ell carrier member input aligned
  exact ⟨outputAtRoots roots output⟩

/-- Forgetting the export gives the tree interface's `Section15CapsStatement`
with the same case base, constants and threshold. -/
theorem capsStatement_of_lowerNoWeak {d Gamma : ℕ} (caps : CapsStatementLowerNoWeak d Gamma) :
    Section15CapsStatement d Gamma := by
  obtain ⟨caseBase, baseOne, perLayers⟩ := caps
  refine ⟨caseBase, baseOne, fun L => ?_⟩
  obtain ⟨constants, sameBase, epsilonZero, positive, atMostOne, producer⟩ := perLayers L
  exact ⟨constants, sameBase, epsilonZero, positive, atMostOne,
    capsProducer_of_lowerNoWeak producer⟩

/-- **The Chapter 15 caps statement keeping the export** (twin of
`c12_section15CapsStatement`): the same case base `2^36`, and per `L` the
published constants of `(L + 1, 2Γ)` and the threshold of
`c12_prop97_section15Caps_export`. For `d < 2` there is no qualified input. -/
theorem c12_section15CapsStatement_lowerNoWeak (d Gamma : ℕ) :
    CapsStatementLowerNoWeak d Gamma := by
  refine ⟨68719476736, by norm_num, fun L => ?_⟩
  by_cases dimension : 2 ≤ d
  · obtain ⟨constants, caseBase, epsilonZero, positive, atMostOne, producer⟩ :=
      c12_prop97_section15Caps_export d Gamma L dimension
    exact ⟨constants.toConstants, caseBase, epsilonZero, positive, atMostOne, producer⟩
  · obtain ⟨constants, caseBase, epsilonZero, positive, atMostOne, _⟩ :=
      c12_prop97_section15Caps_export 2 Gamma L le_rfl
    refine ⟨constants.toConstants, caseBase, epsilonZero, positive, atMostOne, ?_⟩
    intro _ _ _ _ _ _ _ _ input _
    exact absurd input.dimension dimension

/-! ## The per-leaf separation hypothesis -/

/-- **The lower no-weak export gives (9.23) on GAIN's goodness restriction** for
the `{33B}` components of every leaf of the Output's per-leaf core. The
`NoTwoOvSegments` of the source is read from its qualification. -/
theorem separated_of_lowerNoWeak {parameters : MoleculeData.Definition320Parameters}
    {constants : Constants} {input : QualifiedSourceInput source family d epsilon}
    (member : QualifiedMember parameters family source) (output : Output constants input)
    (lowerNoWeak : LowerNoWeakExport output) :
    ThirtyThreeBSeparatedOnRestrictionCore output.toPerLeafCore := by
  rw [← thirtyThreeBSeparatedOnRestriction_eq_core]
  exact thirtyThreeBSeparatedOnRestriction_of_lowerNoWeak output member.2.noTwoOvSegments
    lowerNoWeak

/-- **The Chapter 15 caps Outputs satisfy the per-leaf separation hypothesis**:
every Output of the twin producer comes with
`ThirtyThreeBSeparatedOnRestrictionCore` of its per-leaf core. -/
theorem CapsProducerLowerNoWeak.separated {d Gamma L : ℕ} {constants : Constants}
    {epsilonZero : ℝ} (caps : CapsProducerLowerNoWeak d Gamma L constants epsilonZero)
    (parameters : Proposition325Parameters) (compatible : parameters.DimensionCompatible d)
    (sameL : parameters.L = L) (sameGamma : parameters.Gamma = Gamma)
    (small : parameters.epsilon < epsilonZero) (ell : PositiveCumulantLayerIndex parameters.L)
    (carrier : InitialGainMolecule)
    (member : QualifiedMember (artificialParameters parameters ell) .regular carrier)
    (input : QualifiedSourceInput carrier .regular d parameters.epsilon)
    (aligned : ActualInputAligned parameters input) :
    ∃ output : Output constants input, LowerNoWeakExport output ∧
      ThirtyThreeBSeparatedOnRestrictionCore output.toPerLeafCore := by
  obtain ⟨output, lowerNoWeak⟩ :=
    caps parameters compatible sameL sameGamma small ell carrier member input aligned
  exact ⟨output, lowerNoWeak, separated_of_lowerNoWeak member output lowerNoWeak⟩

end

end Boltzmann.Estimates.Section15Export

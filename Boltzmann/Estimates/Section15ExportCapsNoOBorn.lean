module

public import Boltzmann.Estimates.Section15ExportCapsLowerNoWeak
public import Boltzmann.Estimates.Prop97NoOBornExport

/-!
# Section 15 exports: the Chapter 15 caps Outputs splice no empty end

Locked arXiv:2408.07818v3: proof of Proposition 6.3 assuming Proposition 15.1,
Case 2 (printed p. 178); Proposition 9.7 (printed pp. 84–85); Reduction 1
(printed p. 135); Definition 12.8 (the layer refining).

`Prop97NoOBornExport` states, in the namespace `Proposition97Qualified.NoOBorn`,
the twins of the Proposition 9.7 producers at the standard caps. Each Output
there carries, besides the lower no-weak export, the trace conjunct
`∀ β, (output.word.trace β).SplicesNoEmptyEnd`. This module adds the twin of
the Chapter 15 caps producer:

* `NoOBorn.c12_prop97_section15Caps_export`: the twin of
  `Proposition97Qualified.c12_prop97_section15Caps_export` with the same
  constants, threshold and quantifiers. Its proof is the original proof, with
  the twins of Reduction 1 (`NoOBorn.c12_reduction_one_complementary_export`),
  of the small-root range (`NoOBorn.c12_small_root_export`) and of the
  large-root Output (`NoOBorn.c12_largeRoot_output_export`) in place of the
  originals.
* `CapsProducerNoOBorn` and `CapsStatementNoOBorn`: the statement twins of the
  tree interface's `Section15CapsProducer` and `Section15CapsStatement` with
  the two exports. `c12_section15CapsStatement_noOBorn` proves the statement;
  `capsStatementLowerNoWeak_of_noOBorn` forgets the traces.
* `CapsProducerNoOBorn.perLeaf`: every Output of the twin producer comes with
  the two Section 9.2 per-leaf hypotheses `ThirtyThreeBSeparatedOnRestrictionCore`
  and `NoOBornEmptyEndCore` of its per-leaf core.

Nonclaims: there is no new producer. Nothing is asserted about the relayering
from the carrier `M°^{+j}` to `M°`, the Section 9.2 rate or Proposition 6.3.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified.NoOBorn

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.HardSphere.Proposition97ErrorFinale Boltzmann.HardSphere.Proposition97LargeRoot
open Boltzmann.Estimates.Section15QuantitativeTreeArtificialRoot

noncomputable section

/-- **Proposition 9.7 at the Chapter 15 caps for the regular family, with the
lower no-weak export and no O-born empty end**, for the published constants of
`(L + 1, 2Γ)` and one threshold. The twin of
`Proposition97Qualified.c12_prop97_section15Caps_export`, with the same proof
and the twins of its three producers. -/
theorem c12_prop97_section15Caps_export (d Gamma L : ℕ) (dimension : 2 ≤ d) :
    ∃ constants : CombinationConstants,
      constants.caseBase = (68719476736 : ℝ) ∧
      ∃ epsilonZero : ℝ, 0 < epsilonZero ∧ epsilonZero ≤ 1 ∧
        ∀ parameters : Proposition325Parameters,
          parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
          parameters.epsilon < epsilonZero →
          ∀ (ell : PositiveCumulantLayerIndex parameters.L) (carrier : InitialGainMolecule),
            QualifiedMember (artificialParameters parameters ell) .regular carrier →
            ∀ input : QualifiedSourceInput carrier .regular d parameters.epsilon,
              ActualInputAligned parameters input →
              ∃ output : Output constants.toConstants input,
                Boltzmann.Molecule.MixedFixedRootComposition.Blocks.LowerNoWeakExport output ∧
                  ∀ β, (output.word.trace β).SplicesNoEmptyEnd := by
  obtain ⟨constants, caseBase, thirteen, _relation, largeRootGain, epsilonZero, positive, small,
    complementary⟩ := c12_reduction_one_complementary_export d (L + 1) (2 * Gamma) dimension
      (Nat.succ_pos L)
  have hbase : 2 ≤ constants.caseBase := by
    rw [caseBase]
    norm_num
  obtain ⟨epsilonOne, onePositive, oneLe, smallRoot⟩ := c12_small_root_export d (L + 1)
    (2 * Gamma) dimension constants thirteen epsilonZero positive complementary
  refine ⟨constants, caseBase, min epsilonOne (Real.exp (-2)),
    lt_min onePositive (Real.exp_pos _), (min_le_left _ _).trans (oneLe.trans small), ?_⟩
  intro parameters compatible sameL sameGamma epsilonSmall ell carrier member input aligned
  have logTwo : (2 : ℝ) ≤ |Real.log parameters.epsilon| := by
    have below : parameters.epsilon < Real.exp (-2) := epsilonSmall.trans_le (min_le_right _ _)
    have logBound : Real.log parameters.epsilon ≤ -2 :=
      (Real.log_le_iff_le_exp parameters.epsilon_positive).mpr below.le
    rw [abs_of_nonpos (by linarith)]
    linarith
  by_cases range : (rootCard carrier : ℝ) < constants.cTwelve⁻¹ * (carrier.definition71Rho : ℝ)
  · have terminalTwo : 2 ≤ parameters.A parameters.L :=
      (parameters.A_terminal_spec 2).2 (by exact_mod_cast logTwo)
    have sameDimension : parameters.scaleDimension = d := compatible
    have positiveDimension : 1 ≤ parameters.scaleDimension := by omega
    have gammaPositive : 1 ≤ 2 * parameters.Gamma := by
      have one := parameters.Gamma_positive
      omega
    have clauses := section15_smallRootClauses_shift parameters positiveDimension terminalTwo
      gammaPositive ell (SmallRootClauses.of_regular member)
    exact smallRoot (section15ShiftParameters parameters (2 * parameters.Gamma) gammaPositive)
      compatible (by show parameters.L + 1 = L + 1; rw [sameL])
      (by show 2 * parameters.Gamma = 2 * Gamma; rw [sameGamma])
      (epsilonSmall.trans_le (min_le_left _ _))
      (section15ShiftLayer parameters (2 * parameters.Gamma) gammaPositive ell) carrier clauses
      range input aligned
  · exact c12_largeRoot_output_export constants hbase largeRootGain member (le_of_not_gt range)
      (by linarith) input

end

end Boltzmann.HardSphere.Proposition97Qualified.NoOBorn

namespace Boltzmann.Estimates.Section15Export

open Classical Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.HardSphere.Proposition97Qualified
open Boltzmann.Estimates.Section15QuantitativeTree
open Boltzmann.Estimates.Section15QuantitativeTreeArtificialRoot
open Boltzmann.Estimates.Section92ActualOBornEmptyEnds
open Boltzmann.Molecule.MixedFixedRootComposition.Blocks

noncomputable section

/-! ## The Chapter 15 caps statement with both exports -/

/-- **Twin of `Section15CapsProducer` with both exports**: every regular
qualified member of the Chapter 15 caps `artificialParameters` and every
aligned regular qualified input admit a qualified `Output` with GAIN's lower
no-weak export whose deletion prefixes splice no empty end. -/
def CapsProducerNoOBorn (d Gamma L : ℕ) (constants : Constants) (epsilonZero : ℝ) : Prop :=
  ∀ parameters : Proposition325Parameters,
    parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
    parameters.epsilon < epsilonZero →
    ∀ ell : PositiveCumulantLayerIndex parameters.L, ∀ carrier : InitialGainMolecule,
      QualifiedMember (artificialParameters parameters ell) .regular carrier →
      ∀ input : QualifiedSourceInput carrier .regular d parameters.epsilon,
        ActualInputAligned parameters input →
        ∃ output : Output constants input, LowerNoWeakExport output ∧
          ∀ β, (output.word.trace β).SplicesNoEmptyEnd

/-- **Twin of `Section15CapsStatement` with both exports**, with its quantifier
order. -/
def CapsStatementNoOBorn (d Gamma : ℕ) : Prop :=
  ∃ caseBase : ℝ, 1 ≤ caseBase ∧ ∀ L : ℕ,
    ∃ constants : Constants, constants.caseBase = caseBase ∧
      ∃ epsilonZero : ℝ, 0 < epsilonZero ∧ epsilonZero ≤ 1 ∧
        CapsProducerNoOBorn d Gamma L constants epsilonZero

/-- Forgetting the traces gives the producer with the lower no-weak export. -/
theorem capsProducerLowerNoWeak_of_noOBorn {d Gamma L : ℕ} {constants : Constants}
    {epsilonZero : ℝ} (caps : CapsProducerNoOBorn d Gamma L constants epsilonZero) :
    CapsProducerLowerNoWeak d Gamma L constants epsilonZero := by
  intro parameters compatible sameL sameGamma small ell carrier member input aligned
  obtain ⟨output, lowerNoWeak, _⟩ :=
    caps parameters compatible sameL sameGamma small ell carrier member input aligned
  exact ⟨output, lowerNoWeak⟩

/-- Forgetting the traces gives the statement with the lower no-weak export,
with the same case base, constants and threshold. -/
theorem capsStatementLowerNoWeak_of_noOBorn {d Gamma : ℕ} (caps : CapsStatementNoOBorn d Gamma) :
    CapsStatementLowerNoWeak d Gamma := by
  obtain ⟨caseBase, baseOne, perLayers⟩ := caps
  refine ⟨caseBase, baseOne, fun L => ?_⟩
  obtain ⟨constants, sameBase, epsilonZero, positive, atMostOne, producer⟩ := perLayers L
  exact ⟨constants, sameBase, epsilonZero, positive, atMostOne,
    capsProducerLowerNoWeak_of_noOBorn producer⟩

/-- **The Chapter 15 caps statement with both exports** (twin of
`c12_section15CapsStatement`), from `NoOBorn.c12_prop97_section15Caps_export`,
with the case base `2^36`. For `d < 2` there is no qualified input. -/
theorem c12_section15CapsStatement_noOBorn (d Gamma : ℕ) : CapsStatementNoOBorn d Gamma := by
  refine ⟨68719476736, by norm_num, fun L => ?_⟩
  by_cases dimension : 2 ≤ d
  · obtain ⟨constants, caseBase, epsilonZero, positive, atMostOne, producer⟩ :=
      NoOBorn.c12_prop97_section15Caps_export d Gamma L dimension
    exact ⟨constants.toConstants, caseBase, epsilonZero, positive, atMostOne, producer⟩
  · obtain ⟨constants, caseBase, epsilonZero, positive, atMostOne, _⟩ :=
      NoOBorn.c12_prop97_section15Caps_export 2 Gamma L le_rfl
    refine ⟨constants.toConstants, caseBase, epsilonZero, positive, atMostOne, ?_⟩
    intro _ _ _ _ _ _ _ _ input _
    exact absurd input.dimension dimension

/-! ## The per-leaf hypotheses -/

/-- **The Chapter 15 caps Outputs satisfy both per-leaf hypotheses**: every
Output of the twin producer comes with `ThirtyThreeBSeparatedOnRestrictionCore`
and `NoOBornEmptyEndCore` of its per-leaf core. -/
theorem CapsProducerNoOBorn.perLeaf {d Gamma L : ℕ} {constants : Constants}
    {epsilonZero : ℝ} (caps : CapsProducerNoOBorn d Gamma L constants epsilonZero)
    (parameters : Proposition325Parameters) (compatible : parameters.DimensionCompatible d)
    (sameL : parameters.L = L) (sameGamma : parameters.Gamma = Gamma)
    (small : parameters.epsilon < epsilonZero) (ell : PositiveCumulantLayerIndex parameters.L)
    (carrier : InitialGainMolecule)
    (member : QualifiedMember (artificialParameters parameters ell) .regular carrier)
    (input : QualifiedSourceInput carrier .regular d parameters.epsilon)
    (aligned : ActualInputAligned parameters input) :
    ∃ output : Output constants input, LowerNoWeakExport output ∧
      (∀ β, (output.word.trace β).SplicesNoEmptyEnd) ∧
      ThirtyThreeBSeparatedOnRestrictionCore output.toPerLeafCore ∧
      NoOBornEmptyEndCore output.toPerLeafCore := by
  obtain ⟨output, lowerNoWeak, traces⟩ :=
    caps parameters compatible sameL sameGamma small ell carrier member input aligned
  exact ⟨output, lowerNoWeak, traces, separated_of_lowerNoWeak member output lowerNoWeak,
    NoOBorn.noOBornEmptyEndCore_of_traces_output output traces⟩

end

end Boltzmann.Estimates.Section15Export

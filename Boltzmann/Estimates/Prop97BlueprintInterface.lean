module

public import Boltzmann.Molecule.ActualOperationWord
public import Boltzmann.Molecule.InitialGainErrorRepresentative
public import Boltzmann.Molecule.Cutting.InitialGainAllocation
public import Boltzmann.Estimates.Prop1218ActualInitialGainPrefix
public import Boltzmann.Estimates.Section6InitialGainProfile
public import Boltzmann.Molecule.Section10.RealScaleSource

/-!
# I2: the two-family Proposition 9.7 interface

This is a target and a conditional composition interface, not a production
proof of Proposition 9.7. The same Def 8.10 word is chosen before any phase
or clock. Its leaves partition the entire original variable space. The
classification reads the original PLUS-Q support, the actual deletion
transport and the same inherited links, layers and selected gain ends.

The named producers below remain open. In particular an all-33A-good
assumption is not a producer for Reduction 1. Its required source is Lemma
12.6 together with the global primitive/strong exception budget.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Blueprint

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.Molecule.ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

inductive Family where
  | regular
  | error

def Member (parameters : MoleculeData.Definition320Parameters)
    (family : Family) (source : InitialGainMolecule) : Prop :=
  match family with
  | .regular => source.ExactIsFRepresentative parameters
  | .error => source.ExactIsFErrorRepresentative parameters

/-- The bounded attained-image consumer is distinct from the literal target. -/
def BoundedMember (parameters : MoleculeData.Definition320Parameters)
    (family : Family) (source : InitialGainMolecule) : Prop :=
  match family with
  | .regular => source.ExactIsFRepresentative parameters
  | .error => source.ExactIsFErrorRepresentativeBounded parameters

theorem member_of_bounded {parameters : MoleculeData.Definition320Parameters}
    {family : Family} {source : InitialGainMolecule}
    (member : BoundedMember parameters family source) : Member parameters family source := by
  cases family with
  | regular => exact member
  | error => exact member.1

/-- These constants are chosen before epsilon, the source and the variable. -/
structure Constants where
  caseBase : ℝ
  caseBase_one : 1 ≤ caseBase
  cStar : ℝ
  cStar_one : 1 ≤ cStar
  cThirteen : ℝ
  cThirteen_pos : 0 < cThirteen

/-- The actual full-source PLUS input; Q is not an arbitrary replacement. -/
structure SourceInput (source : InitialGainMolecule) (d : ℕ) (epsilon : ℝ) where
  dimension : 2 ≤ d
  full : source.molecule.data.IsFull
  lowest : 1 ≤ source.molecule.data.layers.bounds.ellLo
  labels : NormalizedLineLabeling source.molecule.data.incidence
  tau : PositiveLayerWidth
  fA : ApproximateOneParticleDensity d
  initialLinks : AdmissibleInitialLinkFactor (d := d)
    source.molecule.wellFormed labels epsilon
  presentations : source.molecule.data.incidence.Definition73AtomBranchPresentationFamily

variable {source : InitialGainMolecule} {d : ℕ} {epsilon : ℝ}

def SourceInput.originalPlusQ (input : SourceInput source d epsilon) :
    Definition73RealAssociatedVariables d source.molecule.data.incidence → ℝ :=
  fun state => source.gain.factor d epsilon * definition73RealTimeZeroExtension
    (definition73FullProofPlusRawInput input.full input.lowest input.labels
      input.tau input.fA input.initialLinks) state

/-- Delta's actual regular-contact support is retained with the original Q. -/
def SourceInput.support (input : SourceInput source d epsilon) :
    Set (Definition73RealAssociatedVariables d source.molecule.data.incidence) :=
  {state | input.originalPlusQ state ≠ 0 ∧
    ∀ atom, definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full state ∈
      (input.presentations atom).definition73RegularContactStateSet epsilon}

abbrev Word (source : InitialGainMolecule) (d : ℕ) :=
  LegalWord source.molecule.data d

abbrev Leaf (word : Word source d) :=
  Σ first : RawIncidence.OperationTree.Branch word.preSplit,
    RawIncidence.OperationTree.Branch (word.tree first)

/-- Deleted clocks stay in the original cell; no pointwise cut is selected. -/
def originalCell (input : SourceInput source d epsilon) (word : Word source d)
    (leaf : Leaf word) :
    Set (Definition73RealAssociatedVariables d source.molecule.data.incidence) :=
  RawIncidence.OperationTree.P818.Branch.cells leaf.1 ∩
    stageMap (word.trace leaf.1) input.full ⁻¹'
      RawIncidence.OperationTree.P818.Branch.cells leaf.2

theorem measurableSet_originalCell (input : SourceInput source d epsilon)
    (word : Word source d) (leaf : Leaf word) :
    MeasurableSet (originalCell input word leaf) :=
  (RawIncidence.OperationTree.P818.Branch.measurableSet_cells
    word.preSplit_certified leaf.1).inter
      ((RawIncidence.OperationTree.P818.Branch.measurableSet_cells
        (word.tree_certified leaf.1) leaf.2).preimage
          (measurable_stageMap (word.trace leaf.1) input.full))

/-- One globally fixed word partitions all original phases and clocks. -/
theorem originalCell_existsUnique (input : SourceInput source d epsilon)
    (word : Word source d)
    (state : Definition73RealAssociatedVariables d source.molecule.data.incidence) :
    ∃! leaf : Leaf word, state ∈ originalCell input word leaf := by
  obtain ⟨first, inside, uniqueFirst⟩ :=
    cells_existsUnique word.preSplit word.preSplit_certified state
  obtain ⟨second, after, uniqueSecond⟩ := cells_existsUnique
    (word.tree first) (word.tree_certified first)
      (stageMap (word.trace first) input.full state)
  refine ⟨⟨first, second⟩, ⟨inside, after⟩, ?_⟩
  rintro ⟨otherFirst, otherSecond⟩ ⟨before, afterOther⟩
  have sameFirst : otherFirst = first := uniqueFirst otherFirst before
  subst otherFirst
  exact congrArg (Sigma.mk first) (uniqueSecond otherSecond afterOther)

/-- The same partition also covers the literal ALL-edge/real-clock carrier. -/
theorem allEdge_originalCell_existsUnique (input : SourceInput source d epsilon)
    (word : Word source d)
    (state : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :
    ∃! leaf : Leaf word,
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm state ∈
        originalCell input word leaf :=
  originalCell_existsUnique input word _

/-- Atom-free sources start with no fictitious atom component. -/
def initialState (data : MoleculeData) :
    RawIncidence.OperationTree.State data.incidence
      (Definition73RealAssociatedVariables d data.incidence) :=
  ⟨CutMolecule.optional (CutComponent.remainderOf data.incidence Finset.univ), Set.univ⟩

def outputMolecule (word : Word source d) (leaf : Leaf word) :
    (word.target leaf.1).incidence.CutMolecule :=
  (leaf.2.run (initialState (word.target leaf.1))).molecule

/-- No gain set is recomputed after surgery or cutting. -/
def inheritedGain (word : Word source d) (leaf : Leaf word) :
    InitialGainSet (word.target leaf.1) :=
  q1218ActualInitialGain (word.trace leaf.1) source.gain

def goodnessContext (input : SourceInput source d epsilon) (word : Word source d)
    (leaf : Leaf word) : GoodnessContext d (word.target leaf.1).incidence where
  epsilon := epsilon
  restriction := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      ((word.trace leaf.1).target_isFull input.full) ''
    (stageMap (word.trace leaf.1) input.full ''
      (input.support ∩ originalCell input word leaf))
  links := (word.target leaf.1).links
  layers := (word.target leaf.1).layers

def Classified (input : SourceInput source d epsilon) (word : Word source d)
    (leaf : Leaf word) : Prop :=
  ∀ i X, (outputMolecule word leaf)[i]? = some X →
    InitialGainGoodness.Component.IsGood (inheritedGain word leaf)
        (goodnessContext input word leaf) ((outputMolecule word leaf).take i) X ∨
      InitialGainGoodness.Component.IsNormal (inheritedGain word leaf)
        (goodnessContext input word leaf) ((outputMolecule word leaf).take i) X ∨
      GoodnessContext.IsBad X

def goodComponentCount (input : SourceInput source d epsilon) (word : Word source d)
    (leaf : Leaf word) : ℕ :=
  ((List.range (outputMolecule word leaf).length).filter fun i =>
    ∃ X, (outputMolecule word leaf)[i]? = some X ∧
      InitialGainGoodness.Component.IsGood (inheritedGain word leaf)
        (goodnessContext input word leaf) ((outputMolecule word leaf).take i) X).length

def goodEmptyCount (input : SourceInput source d epsilon) (word : Word source d)
    (leaf : Leaf word) : ℕ :=
  ((word.target leaf.1).incidence.edgeFinset.filter fun edge =>
    InitialGainGoodness.Component.IsGoodEmptyEnd (inheritedGain word leaf)
      (goodnessContext input word leaf) edge).card

def goodCount (input : SourceInput source d epsilon) (word : Word source d)
    (leaf : Leaf word) : ℕ :=
  goodComponentCount input word leaf + goodEmptyCount input word leaf

def badCount (word : Word source d) (leaf : Leaf word) : ℕ :=
  GoodnessContext.fourCount (outputMolecule word leaf) +
    GoodnessContext.emptyEndCount (word.target leaf.1).incidence

def rootCard (source : InitialGainMolecule) : ℕ :=
  (source.molecule.data.layers.linesCrossingAt source.molecule.data.layers.bounds.top).card

def errorLoss (constants : Constants) (family : Family) (source : InitialGainMolecule) : ℝ :=
  match family with
  | .regular => 0
  | .error => constants.cStar * rootCard source

/-- The same (9.51); Ferror retains the printed negative root term. -/
def NineFiftyOne (constants : Constants) (family : Family)
    (input : SourceInput source d epsilon) (word : Word source d) (leaf : Leaf word) : Prop :=
  constants.cThirteen⁻¹ * (source.definition71Rho : ℝ) - errorLoss constants family source ≤
    (upsilon d / 2) * (goodCount input word leaf : ℝ) +
      ((d : ℝ) - 1) * ((rootCard source : ℝ) - (badCount word leaf : ℝ))

/-- Literal once-only payment, including original gains made EMPTY by deletion. -/
def GainPaidOnce (_input : SourceInput source d epsilon) (word : Word source d)
    (leaf : Leaf word) : Prop :=
  (outputMolecule word leaf).Pairwise (fun first second => Disjoint first.atoms second.atoms) ∧
    (outputMolecule word leaf).foldl (fun atoms piece => atoms ∪ piece.atoms) ∅ = Finset.univ ∧
    source.gain.factor d epsilon =
      InitialGainAllocation.weight d epsilon (InitialGainAllocation.onEmpty (inheritedGain word leaf)) *
        ((outputMolecule word leaf).map fun piece => InitialGainAllocation.weight d epsilon
          (InitialGainAllocation.onAtoms (inheritedGain word leaf) piece.atoms)).prod

/-- A complete global output. Existence is still to be produced by GAIN. -/
structure Output (constants : Constants) (family : Family)
    (input : SourceInput source d epsilon) where
  word : Word source d
  legal : ∀ leaf : Leaf word, leaf.2.Legal (initialState (word.target leaf.1))
  leafCount : (Fintype.card (Leaf word) : ℝ) ≤
    constants.caseBase ^ source.molecule.data.incidence.atomCount *
      Real.rpow |Real.log epsilon| (constants.cStar * (source.definition71Rho : ℝ))
  classified : ∀ leaf : Leaf word, Classified input word leaf
  paidOnce : ∀ leaf : Leaf word, GainPaidOnce input word leaf
  estimate : ∀ leaf : Leaf word, NineFiftyOne constants family input word leaf

/-- I2's final quantifier order, with one set of constants for both families. -/
def actualParameters (scaleDimension L Gamma : ℕ) (epsilon : ℝ)
    (ell : PositiveCumulantLayerIndex L) : MoleculeData.Definition320Parameters :=
  (Boltzmann.Molecule.Section10.RealScaleSequence.ofParameters scaleDimension L epsilon).ceilParameters
    Gamma ell

/-- The plain case base is chosen before L. The starred constants and
epsilon threshold may depend on L, but are chosen before epsilon and its
actual caps. This states a ceiling-parameter target; equivalence to an
original real-scale family is not asserted here. -/
def Proposition97Statement (d scaleDimension Gamma : ℕ) : Prop :=
  ∃ caseBase : ℝ, 1 ≤ caseBase ∧ ∀ L : ℕ,
    ∃ constants : Constants, constants.caseBase = caseBase ∧
      ∃ epsilonZero : ℝ, 0 < epsilonZero ∧ epsilonZero ≤ 1 ∧
        ∀ epsilon : ℝ, 0 < epsilon → epsilon < epsilonZero →
          ∀ ell : PositiveCumulantLayerIndex L, ∀ family : Family, ∀ source : InitialGainMolecule,
            Member (actualParameters scaleDimension L Gamma epsilon ell) family source →
              ∀ input : SourceInput source d epsilon, Nonempty (Output constants family input)

def BoundedProposition97Statement (d scaleDimension Gamma : ℕ) : Prop :=
  ∃ caseBase : ℝ, 1 ≤ caseBase ∧ ∀ L : ℕ,
    ∃ constants : Constants, constants.caseBase = caseBase ∧
      ∃ epsilonZero : ℝ, 0 < epsilonZero ∧ epsilonZero ≤ 1 ∧
        ∀ epsilon : ℝ, 0 < epsilon → epsilon < epsilonZero →
          ∀ ell : PositiveCumulantLayerIndex L, ∀ family : Family, ∀ source : InitialGainMolecule,
            BoundedMember (actualParameters scaleDimension L Gamma epsilon ell) family source →
              ∀ input : SourceInput source d epsilon, Nonempty (Output constants family input)

theorem bounded_of_literal (d scaleDimension Gamma : ℕ)
    (literal : Proposition97Statement d scaleDimension Gamma) :
    BoundedProposition97Statement d scaleDimension Gamma := by
  obtain ⟨caseBase, baseOne, layers⟩ := literal
  refine ⟨caseBase, baseOne, ?_⟩
  intro L
  obtain ⟨constants, sameBase, epsilonZero, positive, small, producer⟩ := layers L
  refine ⟨constants, sameBase, epsilonZero, positive, small, ?_⟩
  intro epsilon epsilonPositive epsilonSmall ell family source member input
  exact producer epsilon epsilonPositive epsilonSmall ell family source
    (member_of_bounded member) input

/-- The numerical constants of the Section 12 case split, also fixed first. -/
structure CombinationConstants extends Constants where
  cTwelve : ℝ
  cTwelve_pos : 0 < cTwelve

/-- The WHOLE small-root combination target: 12.5, 12.11, corrected
12.15/12.17, the regular nonweak case, Ferror replay and global count must
all be produced internally. This is not a claim that local 12.15/17 suffices. -/
def SmallRootCombinationProducer (d scaleDimension L Gamma : ℕ)
    (constants : CombinationConstants) (epsilonZero : ℝ) : Prop :=
  ∀ epsilon : ℝ, 0 < epsilon → epsilon < epsilonZero →
    ∀ ell : PositiveCumulantLayerIndex L, ∀ family : Family, ∀ source : InitialGainMolecule,
      Member (actualParameters scaleDimension L Gamma epsilon ell) family source →
        (rootCard source : ℝ) < constants.cTwelve⁻¹ * (source.definition71Rho : ℝ) →
          ∀ input : SourceInput source d epsilon,
            Nonempty (Output constants.toConstants family input)

/-- Required 12.3 gain/UP producer. It includes a tree and the global count. -/
def LargeRootProducer (d scaleDimension L Gamma : ℕ)
    (constants : CombinationConstants) (epsilonZero : ℝ) : Prop :=
  ∀ epsilon : ℝ, 0 < epsilon → epsilon < epsilonZero →
    ∀ ell : PositiveCumulantLayerIndex L, ∀ family : Family, ∀ source : InitialGainMolecule,
      Member (actualParameters scaleDimension L Gamma epsilon ell) family source →
        constants.cTwelve⁻¹ * (source.definition71Rho : ℝ) ≤ (rootCard source : ℝ) →
          ∀ input : SourceInput source d epsilon,
            Nonempty (Output constants.toConstants family input)

/-- Named conditional assembly only: neither producer is asserted here. -/
theorem proposition97_of_named_producers
    (d scaleDimension Gamma : ℕ) (caseBase : ℝ) (baseOne : 1 ≤ caseBase)
    (producers : ∀ L : ℕ, ∃ constants : CombinationConstants,
      constants.caseBase = caseBase ∧ ∃ epsilonZero : ℝ,
        0 < epsilonZero ∧ epsilonZero ≤ 1 ∧
          LargeRootProducer d scaleDimension L Gamma constants epsilonZero ∧
          SmallRootCombinationProducer d scaleDimension L Gamma constants epsilonZero) :
    Proposition97Statement d scaleDimension Gamma := by
  refine ⟨caseBase, baseOne, ?_⟩
  intro L
  obtain ⟨constants, sameBase, epsilonZero, positive, small, largeRoot12_3, smallRoot12x⟩ :=
    producers L
  refine ⟨constants.toConstants, sameBase, epsilonZero, positive, small, ?_⟩
  intro epsilon epsilonPositive epsilonSmall ell family source member input
  by_cases large : constants.cTwelve⁻¹ * (source.definition71Rho : ℝ) ≤ (rootCard source : ℝ)
  · exact largeRoot12_3 epsilon epsilonPositive epsilonSmall ell family source member large input
  · exact smallRoot12x epsilon epsilonPositive epsilonSmall ell family source member
      (lt_of_not_ge large) input

end
end Boltzmann.HardSphere.Proposition97Blueprint

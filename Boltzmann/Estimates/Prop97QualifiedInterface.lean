module

public import Boltzmann.Estimates.Prop97BlueprintInterface
public import Boltzmann.Molecule.Section10.InitialLinkRelaxedFactor
public import Boltzmann.Molecule.Cutting.Prop123Count

/-!
# Proposition 9.7 on qualified actual sources

The regular family reads the relaxed links of Proposition 10.1 on the
source's literal link identities. The error family retains its original
admissible initial-link factor. Both use the original PLUS magnitude with
the same physical epsilon, full real variables, original PLUS shift, gain
scalar and Definition 7.1 rho.

These are qualified production contracts. No normalization candidate is
identified with a new molecule, and no class producer is asserted here.
The explicit root-set variant is bound to the same source's natural labels.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.Molecule.ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev Family := Proposition97Blueprint.Family
abbrev Constants := Proposition97Blueprint.Constants
abbrev CombinationConstants := Proposition97Blueprint.CombinationConstants
abbrev BoundedMember := Proposition97Blueprint.BoundedMember

/-- Both endpoint conditions concern the source's actual `data.links`. -/
structure RegularLinkQualification (source : InitialGainMolecule) : Prop where
  atMostTwo : source.molecule.data.AtMostTwoLinksPerEnd
  gainOrLinks : ∀ bottom : source.molecule.data.incidence.BottomEnd,
    source.gain.LineHasInitialSupport source.molecule.wellFormed
        (source.molecule.data.incidence.lineOfEdge bottom.val) →
      bottom ∈ source.gain.ends ∨
        (source.molecule.data.linksAt bottom).card = 1 ∨
        (source.molecule.data.linksAt bottom).card = 2

/-- Error sources have no extra Proposition 10.4(8) qualification. -/
structure SourceQualification (family : Family) (source : InitialGainMolecule) : Prop where
  noTwoOvSegments : source.molecule.data.incidence.NoTwoOvSegments
  regularLinks : match family with
    | .regular => RegularLinkQualification source
    | .error => True

def QualifiedMember (parameters : MoleculeData.Definition320Parameters)
    (family : Family) (source : InitialGainMolecule) : Prop :=
  BoundedMember parameters family source ∧ SourceQualification family source

/-- The links context changes only the regular distance factor. -/
structure QualifiedSourceInput (source : InitialGainMolecule)
    (family : Family) (d : ℕ) (epsilon : ℝ) where
  dimension : 2 ≤ d
  full : source.molecule.data.IsFull
  lowest : 1 ≤ source.molecule.data.layers.bounds.ellLo
  labels : NormalizedLineLabeling source.molecule.data.incidence
  tau : PositiveLayerWidth
  fA : ApproximateOneParticleDensity d
  initialLinks : match family with
    | .regular => source.molecule.data.incidence.Link → InitialLinkBoundaryConvention
    | .error => AdmissibleInitialLinkFactor (d := d)
        source.molecule.wellFormed labels epsilon
  presentations : source.molecule.data.incidence.Definition73AtomBranchPresentationFamily

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}

/-- The regular far value is still the original epsilon's far value. -/
def QualifiedSourceInput.linkValue (input : QualifiedSourceInput source family d epsilon)
    (z : Boltzmann.Configuration d source.molecule.data.incidence.lineCount) : ℝ := by
  cases family with
  | regular =>
      exact (∏ link : source.molecule.data.incidence.Link,
        Boltzmann.Molecule.Section10.initialLinkRelaxedFactor
          (input.initialLinks link) d epsilon
          (initialLinkDistance source.molecule.wellFormed input.labels z link))
  | error => exact input.initialLinks.value z

/-- Exactly the published PLUS bottom weight, with the specified links context. -/
def QualifiedSourceInput.bottomWeight (input : QualifiedSourceInput source family d epsilon)
    (bottom : Definition73BottomEndPhaseConfiguration d source.molecule.data.incidence) : ℝ :=
  input.linkValue
      (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
        source.molecule.wellFormed.lineEndWellFormed input.labels d bottom) *
    ∏ endEdge : source.molecule.data.incidence.BottomEnd,
      |input.fA (definition73BottomEndStartTime input.lowest input.tau endEdge)
        ((bottom endEdge).1 +
          (definition73BottomEndStartTime input.lowest input.tau endEdge : ℝ) •
            (bottom endEdge).2,
          (bottom endEdge).2)|

/-- The original PLUS magnitude, with all clocks and absolute density factors
on the same full real chart. This is not the signed raw-value input. -/
def QualifiedSourceInput.originalPlusQ (input : QualifiedSourceInput source family d epsilon) :
    Definition73RealAssociatedVariables d source.molecule.data.incidence → ℝ :=
  fun state => source.gain.factor d epsilon *
    if state.2 ∈ definition73RealAssociatedTimeDomain source.molecule.data.layers input.tau then
      input.bottomWeight (definition73BottomEndPhaseRestriction
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full state).1)
    else 0

def QualifiedSourceInput.support (input : QualifiedSourceInput source family d epsilon) :
    Set (Definition73RealAssociatedVariables d source.molecule.data.incidence) :=
  {state | input.originalPlusQ state ≠ 0 ∧
    ∀ atom, definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full state ∈
      (input.presentations atom).definition73RegularContactStateSet epsilon}

abbrev Word := Proposition97Blueprint.Word
abbrev Leaf := @Proposition97Blueprint.Leaf
abbrev initialState := @Proposition97Blueprint.initialState
abbrev outputMolecule := @Proposition97Blueprint.outputMolecule
abbrev inheritedGain := @Proposition97Blueprint.inheritedGain
abbrev badCount := @Proposition97Blueprint.badCount
abbrev rootCard := Proposition97Blueprint.rootCard

def originalCell (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word) :
    Set (Definition73RealAssociatedVariables d source.molecule.data.incidence) :=
  RawIncidence.OperationTree.P818.Branch.cells leaf.1 ∩
    stageMap (word.trace leaf.1) input.full ⁻¹'
      RawIncidence.OperationTree.P818.Branch.cells leaf.2

theorem measurableSet_originalCell (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word) :
    MeasurableSet (originalCell input word leaf) :=
  (RawIncidence.OperationTree.P818.Branch.measurableSet_cells
    word.preSplit_certified leaf.1).inter
      ((RawIncidence.OperationTree.P818.Branch.measurableSet_cells
        (word.tree_certified leaf.1) leaf.2).preimage
          (measurable_stageMap (word.trace leaf.1) input.full))

/-- The word is fixed before the state and partitions the whole variable space. -/
theorem originalCell_existsUnique (input : QualifiedSourceInput source family d epsilon)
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

def goodnessContext (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word) :
    GoodnessContext d (word.target leaf.1).incidence where
  epsilon := epsilon
  restriction := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      ((word.trace leaf.1).target_isFull input.full) ''
    (stageMap (word.trace leaf.1) input.full ''
      (input.support ∩ originalCell input word leaf))
  links := (word.target leaf.1).links
  layers := (word.target leaf.1).layers

def Classified (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word) : Prop :=
  ∀ i X, (outputMolecule word leaf)[i]? = some X →
    InitialGainGoodness.Component.IsGood (inheritedGain word leaf)
        (goodnessContext input word leaf) ((outputMolecule word leaf).take i) X ∨
      InitialGainGoodness.Component.IsNormal (inheritedGain word leaf)
        (goodnessContext input word leaf) ((outputMolecule word leaf).take i) X ∨
      GoodnessContext.IsBad X

def goodComponentCount (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word) : ℕ :=
  ((List.range (outputMolecule word leaf).length).filter fun i =>
    ∃ X, (outputMolecule word leaf)[i]? = some X ∧
      InitialGainGoodness.Component.IsGood (inheritedGain word leaf)
        (goodnessContext input word leaf) ((outputMolecule word leaf).take i) X).length

def goodEmptyCount (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word) : ℕ :=
  ((word.target leaf.1).incidence.edgeFinset.filter fun edge =>
    InitialGainGoodness.Component.IsGoodEmptyEnd (inheritedGain word leaf)
      (goodnessContext input word leaf) edge).card

def goodCount (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word) : ℕ :=
  goodComponentCount input word leaf + goodEmptyCount input word leaf

def errorLoss (constants : Constants) (family : Family) (source : InitialGainMolecule) : ℝ :=
  match family with
  | .regular => 0
  | .error => constants.cStar * rootCard source

def NineFiftyOne (constants : Constants) (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word) : Prop :=
  constants.cThirteen⁻¹ * (source.definition71Rho : ℝ) - errorLoss constants family source ≤
    (upsilon d / 2) * (goodCount input word leaf : ℝ) +
      ((d : ℝ) - 1) * ((rootCard source : ℝ) - (badCount word leaf : ℝ))

/-- The original once-gain equation does not depend on an admissible links witness. -/
def GainPaidOnce (word : Word source d) (leaf : Leaf word) : Prop :=
  (outputMolecule word leaf).Pairwise (fun first second => Disjoint first.atoms second.atoms) ∧
    (outputMolecule word leaf).foldl (fun atoms piece => atoms ∪ piece.atoms) ∅ = Finset.univ ∧
    source.gain.factor d epsilon =
      InitialGainAllocation.weight d epsilon (InitialGainAllocation.onEmpty (inheritedGain word leaf)) *
        ((outputMolecule word leaf).map fun piece => InitialGainAllocation.weight d epsilon
          (InitialGainAllocation.onAtoms (inheritedGain word leaf) piece.atoms)).prod

structure Output (constants : Constants) (input : QualifiedSourceInput source family d epsilon) where
  word : Word source d
  legal : ∀ leaf : Leaf word, leaf.2.Legal (initialState (word.target leaf.1))
  leafCount : (Fintype.card (Leaf word) : ℝ) ≤
    constants.caseBase ^ source.molecule.data.incidence.atomCount *
      Real.rpow |Real.log epsilon| (constants.cStar * (source.definition71Rho : ℝ))
  classified : ∀ leaf : Leaf word, Classified input word leaf
  paidOnce : ∀ leaf : Leaf word, GainPaidOnce (epsilon := epsilon) word leaf
  estimate : ∀ leaf : Leaf word, NineFiftyOne constants input word leaf

/-- A conditional, per-parameter contract; arbitrary caps are not given a uniform threshold. -/
def ConditionalClassProducer (parameters : MoleculeData.Definition320Parameters)
    (d : ℕ) (epsilon : ℝ) (constants : Constants) : Prop :=
  ∀ family : Family, ∀ source : InitialGainMolecule,
    QualifiedMember parameters family source →
      ∀ input : QualifiedSourceInput source family d epsilon, Nonempty (Output constants input)

def ActualInputAligned (parameters : Proposition325Parameters)
    (input : QualifiedSourceInput source family d parameters.epsilon) : Prop :=
  input.tau = parameters.tau

def ActualBoundedProposition97Statement (d Gamma : ℕ) : Prop :=
  ∃ caseBase : ℝ, 1 ≤ caseBase ∧ ∀ L : ℕ,
    ∃ constants : Constants, constants.caseBase = caseBase ∧
      ∃ epsilonZero : ℝ, 0 < epsilonZero ∧ epsilonZero ≤ 1 ∧
        ∀ parameters : Proposition325Parameters,
          parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
          parameters.epsilon < epsilonZero →
          ∀ ell : PositiveCumulantLayerIndex parameters.L,
            ∀ family : Family, ∀ source : InitialGainMolecule,
              QualifiedMember (parameters.fParameters ell) family source →
              ∀ input : QualifiedSourceInput source family d parameters.epsilon,
                ActualInputAligned parameters input → Nonempty (Output constants input)

def ActualSmallRootCombinationProducer (d L Gamma : ℕ)
    (constants : CombinationConstants) (epsilonZero : ℝ) : Prop :=
  ∀ parameters : Proposition325Parameters,
    parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
    parameters.epsilon < epsilonZero →
    ∀ ell : PositiveCumulantLayerIndex parameters.L, ∀ family : Family,
      ∀ source : InitialGainMolecule,
        QualifiedMember (parameters.fParameters ell) family source →
        (rootCard source : ℝ) < constants.cTwelve⁻¹ * (source.definition71Rho : ℝ) →
        ∀ input : QualifiedSourceInput source family d parameters.epsilon,
          ActualInputAligned parameters input → Nonempty (Output constants.toConstants input)

def ActualLargeRootProducer (d L Gamma : ℕ)
    (constants : CombinationConstants) (epsilonZero : ℝ) : Prop :=
  ∀ parameters : Proposition325Parameters,
    parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
    parameters.epsilon < epsilonZero →
    ∀ ell : PositiveCumulantLayerIndex parameters.L, ∀ family : Family,
      ∀ source : InitialGainMolecule,
        QualifiedMember (parameters.fParameters ell) family source →
        constants.cTwelve⁻¹ * (source.definition71Rho : ℝ) ≤ (rootCard source : ℝ) →
        ∀ input : QualifiedSourceInput source family d parameters.epsilon,
          ActualInputAligned parameters input → Nonempty (Output constants.toConstants input)

/-- Natural root labels of the SAME actual source, including a genuinely added root. -/
structure ExplicitRoots (source : InitialGainMolecule) where
  labels : Finset ℕ
  sameSource : source.molecule.labels.rootLabelSet source.molecule.data.layers = labels

theorem q97_qualified_rootCard_eq (roots : ExplicitRoots source) :
    rootCard source = roots.labels.card := by
  unfold rootCard Proposition97Blueprint.rootCard
  rw [LayerData.linesCrossingAt_top_eq_rootLines]
  calc
    source.molecule.data.layers.rootLines.card =
        (source.molecule.labels.rootLabelSet source.molecule.data.layers).card :=
      (LineLabeling.card_rootLabelSet source.molecule.labels source.molecule.data.layers).symm
    _ = roots.labels.card := congrArg Finset.card roots.sameSource

def errorLossAtRoots (constants : Constants) (family : Family)
    (roots : ExplicitRoots source) : ℝ :=
  match family with
  | .regular => 0
  | .error => constants.cStar * roots.labels.card

def NineFiftyOneAtRoots (constants : Constants) (roots : ExplicitRoots source)
    (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word) : Prop :=
  constants.cThirteen⁻¹ * (source.definition71Rho : ℝ) - errorLossAtRoots constants family roots ≤
    (upsilon d / 2) * (goodCount input word leaf : ℝ) +
      ((d : ℝ) - 1) * ((roots.labels.card : ℝ) - (badCount word leaf : ℝ))

structure OutputAtRoots (constants : Constants) (roots : ExplicitRoots source)
    (input : QualifiedSourceInput source family d epsilon) where
  word : Word source d
  legal : ∀ leaf : Leaf word, leaf.2.Legal (initialState (word.target leaf.1))
  leafCount : (Fintype.card (Leaf word) : ℝ) ≤
    constants.caseBase ^ source.molecule.data.incidence.atomCount *
      Real.rpow |Real.log epsilon| (constants.cStar * (source.definition71Rho : ℝ))
  classified : ∀ leaf : Leaf word, Classified input word leaf
  paidOnce : ∀ leaf : Leaf word, GainPaidOnce (epsilon := epsilon) word leaf
  estimate : ∀ leaf : Leaf word, NineFiftyOneAtRoots constants roots input word leaf

def ConditionalRootSetClassProducer (parameters : MoleculeData.Definition320Parameters)
    (d : ℕ) (epsilon : ℝ) (constants : Constants) : Prop :=
  ∀ family : Family, ∀ source : InitialGainMolecule,
    QualifiedMember parameters family source → ∀ roots : ExplicitRoots source,
      ∀ input : QualifiedSourceInput source family d epsilon,
        Nonempty (OutputAtRoots constants roots input)

end
end Boltzmann.HardSphere.Proposition97Qualified

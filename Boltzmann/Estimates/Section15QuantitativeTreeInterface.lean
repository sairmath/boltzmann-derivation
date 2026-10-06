module

public import Boltzmann.Estimates.Prop97QualifiedInterface
public import Boltzmann.Estimates.Section15QuantitativeTreeArtificialRootStatement
public import Boltzmann.Estimates.Section15QuantitativeTreeArithmetic
public import Boltzmann.Estimates.Section15QuantitativeTreeClassified
public import Boltzmann.Estimates.Section15QuantitativeTreeTopMolecule
public import Boltzmann.Estimates.Section15QuantitativeTreeIncidenceMatch
public import Boltzmann.Molecule.Cutting.Section15WordNativeSource

/-!
# Section 15 trees: the interface consumed by the Section 9.2 rate

Source: arXiv:2408.07818v3, printed page 178, proof of Proposition 6.3
assuming Proposition 15.1:

> "By the same proof of Proposition 6.2 (in Section 9.2), we know that
> Proposition 6.3 holds, provided that there exists an operation sequence on
> `M` that produces at most `C^{|M|} |log ε|^{C* ρ}` sub-cases, and for each
> sub-case we have only good, normal, and bad elementary molecules in `M′`,
> and the following analog of (9.51) in Proposition 9.7 holds: (15.2)."
>
> "If a particle line `p ∈ r(Mℓ) = [s]` is an empty end in `M` and
> `p ∉ r(Mℓ−1)`, then we remove it from `M`, which does not change the value
> of (15.2) (an empty end counts as a bad molecule by Definition 9.4), so
> below we will assume no such particle line exists."

**Output.**  `Section15Output` has the fields of GAIN's qualified
`Proposition97Qualified.Output` (one Definition 8.10 `LegalWord` on the actual
source; legal leaves; leaves partitioning the whole original variable space;
qualified good/normal/bad classification; once-only gain payment), with the
per-leaf ledger (15.2')

  `2υ/5 + (υ/(20d))(C13⁻¹ρ' + κ) ≤ (υ/2)·#good + (d-1)(s - #bad)`

in place of (9.51).  Here `ρ' = truncationLowerRho` and `κ = truncationTopKappa`
are the page-178 parameters of the output's source and `#good`, `#bad`, `s`
are GAIN's qualified leaf counters.  The leaf count is
`C^{|M|} |log ε|^{C*(1 + ρ' + κ)}`, the form the page-178 class count uses.

**Removal.**  The page-178 removal is the class-level `M° = removal M` of tree
file 9 (`Section15QuantitativeTreeRemovalStatement`).  The target takes the
actual class `M` with its literal qualifications and produces the output on
`M°`.  The factor between the whole objects of `M` and `M°` is HUB's
`RemovalWholeIdentity`, consumed at the class-rate level; it is not a premise
of anything here.

**Target.**  `Section15TreeStatement`: constants before `ε`; for every actual
class `M` with the literal Definition 3.20(4) pair `TruncationQualified`
(main's `ExactIsFTruncationErrorRepresentative`, by
`exactIsFTruncationErrorRepresentative_iff` of tree file 9), in the branch
`Γ < ρ(Mℓ)`, with `NoTwoOvSegments` and GAIN's regular link qualification
(`LinkQualified`) and the same-E provenance of its top (`TopCoreProvenance`),
and for every aligned regular qualified input of `M°`, a `Section15Output`.

**Conditional assembly.**  `section15TreeStatement_of_named_producers`
selects, for every class, ONE whole sequence -- the one whose printed lower
bound `C13⁻¹ρ' - 2(d-1)` (artificial roots) or `υ/2 + (d-1)κ` (DOWN) is the
larger -- and proves (15.2') for every leaf of that one sequence from the
proved optimization `strong_le_max_twoRoots`.  Its premises are the two
branch producers, which are NOT proved here:

* `DownBranchProducer` -- cut `Mℓ` as free, Proposition 15.1 on the E-word
  core, DOWN on `M<ℓ`: cc, tree files 4b--8;
* `ArtificialRootBranchProducer` -- Proposition 9.7 on `M°^{+j}`, `j = 2 - κ`;
  `artificialRootBranchProducer_of_named_producers` derives it from GAIN's
  `Section15CapsProducer` (Proposition 9.7 with explicit roots for the
  relaxed caps `artificialParameters` of tree file 10), the composite
  `ArtificialRootComposite` (A5) of tree file 10 and cc's transport
  `ArtificialRootTransport` (tree file 11).

Nonclaims: no branch producer, Proposition 9.7 variant, selection, removal,
provenance, transport, word or ledger is constructed, and nothing about
Proposition 6.3 or the Section 9.2 rate is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTree

open Classical Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.HardSphere.Proposition97Qualified
open Boltzmann.Estimates.Section15QuantitativeCount
open Boltzmann.Estimates.Section15QuantitativeTreeRemoval
open Boltzmann.Estimates.Section15QuantitativeTreeArtificialRoot
open Boltzmann.Molecule.Section15Quantitative
open scoped NNReal

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-! ## The per-leaf ledger -/

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}

/-- The left side `X = (υ/2)·#good + (d-1)(s - #bad)` of (15.2) on one leaf,
read by GAIN's qualified counters of the same leaf. -/
def ledger (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (leaf : Leaf word) : ℝ :=
  RawIncidence.upsilon d / 2 * (goodCount input word leaf : ℝ) +
    ((d : ℝ) - 1) * ((rootCard source : ℝ) - (badCount word leaf : ℝ))

/-- The ledger is the existing `budget` of the (15.2') arithmetic. -/
theorem ledger_eq_budget (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word) :
    ledger input word leaf =
      budget (RawIncidence.upsilon d) d (goodCount input word leaf) (rootCard source)
        (badCount word leaf) :=
  rfl

/-- **(15.2') on one leaf**, with `C13 = constants.cThirteen` and the
page-178 parameters `ρ'`, `κ` of the leaf's source. -/
def FifteenTwoPrime (constants : Constants) (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word) : Prop :=
  2 * RawIncidence.upsilon d / 5 + strongCoefficient (RawIncidence.upsilon d) d *
      (constants.cThirteen⁻¹ * (truncationLowerRho source : ℝ) + (truncationTopKappa source : ℝ)) ≤
    ledger input word leaf

/-- The page-178 leaf count `C^{|M|} |log ε|^{C*(1 + ρ' + κ)}`. -/
def LeafCountBound (constants : Constants) (epsilon : ℝ) (word : Word source d) : Prop :=
  (Fintype.card (Leaf word) : ℝ) ≤
    constants.caseBase ^ source.molecule.data.incidence.atomCount *
      Real.rpow |Real.log epsilon|
        (constants.cStar * (1 + (truncationLowerRho source : ℝ) + (truncationTopKappa source : ℝ)))

/-- **One whole Chapter 15 sequence** whose every leaf has ledger at least
`lower`.  The other fields are those of GAIN's qualified `Output`. -/
structure BranchOutput (constants : Constants) (input : QualifiedSourceInput source family d epsilon)
    (lower : ℝ) where
  word : Word source d
  legal : ∀ leaf : Leaf word, leaf.2.Legal (initialState (word.target leaf.1))
  leafCount : LeafCountBound constants epsilon word
  classified : ∀ leaf : Leaf word, Classified input word leaf
  paidOnce : ∀ leaf : Leaf word, GainPaidOnce (epsilon := epsilon) word leaf
  estimate : ∀ leaf : Leaf word, lower ≤ ledger input word leaf

/-- **The Chapter 15 output**: GAIN's qualified `Output` with the (15.2')
ledger in place of (9.51). -/
structure Section15Output (constants : Constants)
    (input : QualifiedSourceInput source family d epsilon) where
  word : Word source d
  legal : ∀ leaf : Leaf word, leaf.2.Legal (initialState (word.target leaf.1))
  leafCount : LeafCountBound constants epsilon word
  classified : ∀ leaf : Leaf word, Classified input word leaf
  paidOnce : ∀ leaf : Leaf word, GainPaidOnce (epsilon := epsilon) word leaf
  estimate : ∀ leaf : Leaf word, FifteenTwoPrime constants input word leaf

/-! ## Class qualifications -/

/-- The literal Definition 3.20(4) pair: the page-178 count clauses and the
author-corrected (link-or-gain) clause (1d) below the top.  It is main's
`InitialGainMolecule.ExactIsFTruncationErrorRepresentative` by
`exactIsFTruncationErrorRepresentative_iff` of tree file 9. -/
def TruncationQualified (parameters : MoleculeData.Definition320Parameters)
    (source : InitialGainMolecule) : Prop :=
  TruncationCountClauses parameters source ∧ LowerClauseD parameters source

/-- The branch `ρ(Mℓ) > Γ` of page 178: Definition 3.13's recollision number
of the top layer `atomsAt top` exceeds `Γ`. -/
def TopRecollisionLarge (Gamma : ℕ) (source : InitialGainMolecule) : Prop :=
  (Gamma : ℤ) < source.molecule.data.incidence.recollisionNumber
    source.molecule.wellFormed.bondOrientation
    (source.molecule.data.layers.atomsAt source.molecule.data.layers.bounds.top)

/-- `NoTwoOvSegments` (its violation contributes zero, HUB) and GAIN's regular
link qualification (the Proposition 10.1 normalization, HUB's candidate
transfer): exactly GAIN's `SourceQualification .regular`. -/
def LinkQualified (source : InitialGainMolecule) : Prop :=
  source.molecule.data.incidence.NoTwoOvSegments ∧ RegularLinkQualification source

theorem linkQualified_iff_sourceQualification (source : InitialGainMolecule) :
    LinkQualified source ↔ SourceQualification .regular source :=
  ⟨fun links => ⟨links.1, links.2⟩,
    fun qualification => ⟨qualification.noTwoOvSegments, qualification.regularLinks⟩⟩

/-- **Same-E provenance of the top, E-word core route.**  The original
extended-dynamics certificate, a regular trajectory and an actual
including-event word component (on FRONT's route the first-bad core
`section15FirstBadRootComponent`), on which Proposition 15.1 runs through
`section15WordComponent_native_gain`, together with an incidence match
(`IncidenceMatch`: atoms, ports and edges with the same kinds, forms,
incidences and sides; particle lines and initial links are not compared) of
that core with `N₂` (the top layer of the class without its empty-root
spectators) which shifts every atom layer by one constant.  The shift is what
the layer alternative of a `{33A}` reads; no value of the word's own layer
number `ell` is imposed.  Producer: FRONT's
`originalExtendedTopProvenance` (padded core isomorphic to the top
representative) with cc's unpadding and whole-class top readback (tree file
4c). -/
structure TopCoreProvenance (source : InitialGainMolecule) (d : ℕ) (epsilon : ℝ) where
  N : ℕ
  initial : Boltzmann.Configuration d N
  certificate : ExtendedDynamicsCertificate epsilon initial
  query : ℝ≥0
  regular : RegularTrajectoryOn epsilon certificate.trajectory query
  ell : ℕ
  ellPositive : 1 ≤ ell
  tau : PositiveLayerWidth
  queryBound : query ≤ (ell : ℝ≥0) * tau.1
  noTerminal : ¬ CollisionAt epsilon certificate.trajectory query
  component : (regular.strictPastCollisionWordMoleculeData ell ellPositive tau
    queryBound).incidence.MoleculeComponent
  coreMatch : IncidenceMatch
    (componentRestrictionData (regular.strictPastCollisionWordMoleculeData ell ellPositive tau
        queryBound)
      (regular.strictPastCollisionWordMoleculeData_wellFormed ell ellPositive tau queryBound)
      {component}).incidence
    (TopMolecule.topMolecule source.molecule.data source.molecule.wellFormed).incidence
  layerShift : ℕ
  atomLayer_shift : ∀ atom,
    ((TopMolecule.topMolecule source.molecule.data source.molecule.wellFormed).layers.atomLayer
        (coreMatch.atomEquiv atom)).1 =
      ((componentRestrictionData (regular.strictPastCollisionWordMoleculeData ell ellPositive tau
          queryBound)
        (regular.strictPastCollisionWordMoleculeData_wellFormed ell ellPositive tau queryBound)
        {component}).layers.atomLayer atom).1 + layerShift

/-! ## The target -/

/-- **The Chapter 15 tree target** for one positive layer in the branch
`ρ(Mℓ) > Γ`: constants before `ε`; then every actual class `M` with the
literal qualifications and same-E top, and every aligned regular qualified
input of `M° = removal M`, admit a `Section15Output`. -/
def Section15TreeStatement (d Gamma : ℕ) : Prop :=
  ∃ caseBase : ℝ, 1 ≤ caseBase ∧ ∀ L : ℕ,
    ∃ constants : Constants, constants.caseBase = caseBase ∧
      ∃ epsilonZero : ℝ, 0 < epsilonZero ∧ epsilonZero ≤ 1 ∧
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
              Nonempty (Section15Output constants input)

/-! ## The two branch producers -/

/-- **Producer of the DOWN sequence** on `M°` (cut `Mℓ` as free,
Proposition 15.1 on the E-word core, DOWN on `M<ℓ`), with its printed lower
bound `υ/2 + (d-1)κ`.  Producer: cc, tree files 4b--8.  Not proved here. -/
def DownBranchProducer (d Gamma L : ℕ) (constants : Constants) (epsilonZero : ℝ) : Prop :=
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
        Nonempty (BranchOutput constants input
          (RawIncidence.upsilon d / 2 + ((d : ℝ) - 1) * (truncationTopKappa (removal source) : ℝ)))

/-- **Producer of the artificial-root sequence** on `M°` (Proposition 9.7 on
`M°^{+j}`, `j = 2 - κ ≤ 2`), with the printed lower bound `C13⁻¹ρ' - 2(d-1)`.
See `artificialRootBranchProducer_of_named_producers`.  Not proved here. -/
def ArtificialRootBranchProducer (d Gamma L : ℕ) (constants : Constants)
    (epsilonZero : ℝ) : Prop :=
  ∀ parameters : Proposition325Parameters,
    parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
    parameters.epsilon < epsilonZero →
    ∀ ell : PositiveCumulantLayerIndex parameters.L, ∀ source : InitialGainMolecule,
      TruncationQualified (parameters.fParameters ell) source →
      TopRecollisionLarge parameters.Gamma source →
      LinkQualified source →
      ∀ input : QualifiedSourceInput (removal source) .regular d parameters.epsilon,
        ActualInputAligned parameters input →
        Nonempty (BranchOutput constants input
          (constants.cThirteen⁻¹ * (truncationLowerRho (removal source) : ℝ) -
            2 * ((d : ℝ) - 1)))

/-! ## The selection of one whole sequence -/

private theorem upsilon_le_one (d : ℕ) : RawIncidence.upsilon d ≤ 1 := by
  rw [RawIncidence.upsilon_eq]
  apply inv_le_one_of_one_le₀
  exact one_le_pow₀ (by norm_num)

/-- From one whole sequence whose every leaf satisfies the larger printed
lower bound, (15.2') on every leaf of that same sequence. -/
private def section15Output_of_branch (constants : Constants)
    (input : QualifiedSourceInput source family d epsilon) {lower : ℝ}
    (selected : max (constants.cThirteen⁻¹ * (truncationLowerRho source : ℝ) - 2 * ((d : ℝ) - 1))
      (RawIncidence.upsilon d / 2 + ((d : ℝ) - 1) * (truncationTopKappa source : ℝ)) ≤ lower)
    (branch : BranchOutput constants input lower) : Section15Output constants input where
  word := branch.word
  legal := branch.legal
  leafCount := branch.leafCount
  classified := branch.classified
  paidOnce := branch.paidOnce
  estimate leaf := by
    have hrho : 0 ≤ constants.cThirteen⁻¹ * (truncationLowerRho source : ℝ) :=
      mul_nonneg (inv_nonneg.mpr constants.cThirteen_pos.le) (Nat.cast_nonneg _)
    exact (strong_le_max_twoRoots input.dimension (RawIncidence.upsilon_pos d).le
      (upsilon_le_one d) hrho (Nat.cast_nonneg _)).trans (selected.trans (branch.estimate leaf))

/-- **The whole-sequence selection.**  For the class at hand the printed lower
bounds `C13⁻¹ρ' - 2(d-1)` and `υ/2 + (d-1)κ` are compared, and ONE sequence is
used: the artificial-root sequence if its bound is at least the other, the
DOWN sequence otherwise.  Only the chosen producer's word is returned. -/
theorem section15Output_of_selection (constants : Constants)
    (input : QualifiedSourceInput source family d epsilon)
    (artificial : (RawIncidence.upsilon d / 2 + ((d : ℝ) - 1) * (truncationTopKappa source : ℝ) ≤
        constants.cThirteen⁻¹ * (truncationLowerRho source : ℝ) - 2 * ((d : ℝ) - 1)) →
      Nonempty (BranchOutput constants input
        (constants.cThirteen⁻¹ * (truncationLowerRho source : ℝ) - 2 * ((d : ℝ) - 1))))
    (down : (constants.cThirteen⁻¹ * (truncationLowerRho source : ℝ) - 2 * ((d : ℝ) - 1) <
        RawIncidence.upsilon d / 2 + ((d : ℝ) - 1) * (truncationTopKappa source : ℝ)) →
      Nonempty (BranchOutput constants input
        (RawIncidence.upsilon d / 2 + ((d : ℝ) - 1) * (truncationTopKappa source : ℝ)))) :
    Nonempty (Section15Output constants input) := by
  by_cases hsel : RawIncidence.upsilon d / 2 + ((d : ℝ) - 1) * (truncationTopKappa source : ℝ) ≤
      constants.cThirteen⁻¹ * (truncationLowerRho source : ℝ) - 2 * ((d : ℝ) - 1)
  · obtain ⟨branch⟩ := artificial hsel
    exact ⟨section15Output_of_branch constants input (le_of_eq (max_eq_left hsel)) branch⟩
  · have hlt := lt_of_not_ge hsel
    obtain ⟨branch⟩ := down hlt
    exact ⟨section15Output_of_branch constants input (le_of_eq (max_eq_right hlt.le)) branch⟩

/-- **Conditional assembly of the tree target** from the two named branch
producers, with one set of constants per `L` chosen before `ε`.  The
producers are premises, not results. -/
theorem section15TreeStatement_of_named_producers (d Gamma : ℕ)
    (caseBase : ℝ) (baseOne : 1 ≤ caseBase)
    (producers : ∀ L : ℕ, ∃ constants : Constants, constants.caseBase = caseBase ∧
      ∃ epsilonZero : ℝ, 0 < epsilonZero ∧ epsilonZero ≤ 1 ∧
        DownBranchProducer d Gamma L constants epsilonZero ∧
        ArtificialRootBranchProducer d Gamma L constants epsilonZero) :
    Section15TreeStatement d Gamma := by
  refine ⟨caseBase, baseOne, ?_⟩
  intro L
  obtain ⟨constants, sameBase, epsilonZero, positive, small, down, artificial⟩ := producers L
  refine ⟨constants, sameBase, epsilonZero, positive, small, ?_⟩
  intro parameters compatible sameL sameGamma epsilonSmall ell source qualified large links
    provenance input aligned
  exact section15Output_of_selection constants input
    (fun _ => artificial parameters compatible sameL sameGamma epsilonSmall ell source qualified
      large links input aligned)
    (fun _ => down parameters compatible sameL sameGamma epsilonSmall ell source qualified
      large links provenance input aligned)

/-! ## The artificial-root chain -/

/-- **GAIN's Proposition 9.7 for the Chapter 15 caps, regular family, with
explicit roots** (per `L`; ROOT 10:21 `Section15Caps`): every regular
qualified member for the relaxed caps `artificialParameters`, its explicit
root labels `H′` (the actual root-label set of the same source) and every
aligned regular qualified input admit an `OutputAtRoots`, whose (9.51) reads
`C13⁻¹ρ - 0 ≤ (υ/2)·#good + (d-1)(|H′| - #bad)`.  Producer: GAIN.  Not proved
here. -/
def Section15CapsProducer (d Gamma L : ℕ) (constants : Constants) (epsilonZero : ℝ) : Prop :=
  ∀ parameters : Proposition325Parameters,
    parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
    parameters.epsilon < epsilonZero →
    ∀ ell : PositiveCumulantLayerIndex parameters.L, ∀ carrier : InitialGainMolecule,
      QualifiedMember (artificialParameters parameters ell) .regular carrier →
      ∀ roots : ExplicitRoots carrier,
      ∀ input : QualifiedSourceInput carrier .regular d parameters.epsilon,
        ActualInputAligned parameters input → Nonempty (OutputAtRoots constants roots input)

/-- GAIN's statement with its quantifier order: one `caseBase` before `L`,
then constants and `ε₀` before the parameters, the layer and the source. -/
def Section15CapsStatement (d Gamma : ℕ) : Prop :=
  ∃ caseBase : ℝ, 1 ≤ caseBase ∧ ∀ L : ℕ,
    ∃ constants : Constants, constants.caseBase = caseBase ∧
      ∃ epsilonZero : ℝ, 0 < epsilonZero ∧ epsilonZero ≤ 1 ∧
        Section15CapsProducer d Gamma L constants epsilonZero

/-- **cc's transport** (tree file 11): for a selection on `M°` with the facts
of the composite (A5) other than the qualification, every family of
Proposition 9.7 outputs on the artificial-root carrier `M°^{+j}` (all explicit
roots, all aligned carrier inputs) gives one sequence on `M°` itself, for
every aligned input of `M°`, with ledger at least `C13⁻¹ρ' - 2(d-1)`.  Not
proved here. -/
def ArtificialRootTransport (d Gamma L : ℕ) (gainConstants constants : Constants)
    (epsilonZero : ℝ) : Prop :=
  ∀ parameters : Proposition325Parameters,
    parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
    parameters.epsilon < epsilonZero →
    ∀ ell : PositiveCumulantLayerIndex parameters.L, ∀ source : InitialGainMolecule,
      TruncationQualified (parameters.fParameters ell) source →
      TopRecollisionLarge parameters.Gamma source →
      LinkQualified source →
      ∀ selection : ArtificialSelection (removal source),
        Proposition97Blueprint.rootCard (artificialRoot (removal source) selection.lines) +
            (isoLines source).card =
          Proposition97Blueprint.rootCard source + (2 - truncationTopKappa source) →
        truncationLowerRho (artificialRoot (removal source) selection.lines) =
          truncationLowerRho source →
        truncationLowerRho source ≤
          (artificialRoot (removal source) selection.lines).definition71Rho →
        (artificialRoot (removal source) selection.lines).definition71Rho ≤
          2 * truncationLowerRho source + truncationTopKappa source + 2 + 2 * parameters.Gamma →
        ∀ input : QualifiedSourceInput (removal source) .regular d parameters.epsilon,
          ActualInputAligned parameters input →
          (∀ roots : ExplicitRoots (artificialRoot (removal source) selection.lines),
            ∀ carrierInput : QualifiedSourceInput (artificialRoot (removal source) selection.lines)
                .regular d parameters.epsilon,
              ActualInputAligned parameters carrierInput →
              Nonempty (OutputAtRoots gainConstants roots carrierInput)) →
          Nonempty (BranchOutput constants input
            (constants.cThirteen⁻¹ * (truncationLowerRho (removal source) : ℝ) -
              2 * ((d : ℝ) - 1)))

/-- **Conditional assembly of the artificial-root producer** from GAIN's
Chapter 15 caps producer, the composite (A5) of tree file 10 and cc's
transport.  The selection, its qualified carrier and its counts come from
(A5); the carrier outputs from GAIN; the producers are premises. -/
theorem artificialRootBranchProducer_of_named_producers (d Gamma L : ℕ)
    (gainConstants constants : Constants) (epsilonZero : ℝ)
    (caps : Section15CapsProducer d Gamma L gainConstants epsilonZero)
    (composite : ArtificialRootComposite)
    (transport : ArtificialRootTransport d Gamma L gainConstants constants epsilonZero) :
    ArtificialRootBranchProducer d Gamma L constants epsilonZero := by
  intro parameters compatible sameL sameGamma epsilonSmall ell source qualified large links
    input aligned
  obtain ⟨selection, member, roots, sameLower, lower, upper⟩ :=
    composite parameters ell source qualified.1 qualified.2 large links.1 links.2
  exact transport parameters compatible sameL sameGamma epsilonSmall ell source qualified large
    links selection roots sameLower lower upper input aligned
    fun explicit carrierInput carrierAligned =>
      caps parameters compatible sameL sameGamma epsilonSmall ell _ member explicit carrierInput
        carrierAligned

end
end Boltzmann.Estimates.Section15QuantitativeTree

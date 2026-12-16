module

public import Boltzmann.Molecule.ActualOperationAssembly
public import Boltzmann.Molecule.Definition818RegularIntegralSplitting

/-!
# legal operation words with splittings at every stage

Definition 8.10 (arXiv:2408.07818v3, printed p. 71): deletions precede
cuttings, while splittings may occur at any stage.  A legal word is
therefore

1. a splitting tree on the ORIGINAL full molecule (no cut: `NoCut`), whose
   branches `β` carry cells of the original real associated variables;
   a splitting performed between two deletions is represented here by the
   pullback of its cell to the original variables through the actual state
   transport of the deletions performed before it (`pullbackCell`), so that
   it stays inside the original observable `Q_M 1_P` and is restored, with
   every deleted clock, by `restoredObservable`;
2. for each `β`, a certified deletion prefix `trace β` to a target molecule;
3. for each `β`, a certified operation tree of cuts and splittings on that
   target, whose branches `b` carry the actual cut trees `Branch.toCutTree`.

`literal_indicator_eq_sum_word` is the double branch sum of (8.9) for such a
word, obtained from the regular splitting identity of Definition 8.9 on the
original integral followed by `literal_indicator_eq_sum_branches` on every
original branch.  `LegalWord.corresponds` records that, when every target
branch is legal in the legacy sense, its actual tree corresponds to the
legacy run.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualProfileCutTree.P818

open Classical MeasureTheory Set Filter
open ActualProfileCutTree ActualTerminalDistributionRealization
open ActualODeletionPrefixClockBlock NonfullFixedCoordinateTransfer
open RawIncidence RawIncidence.OperationTree RawIncidence.OperationTree.P818
open scoped ENNReal

noncomputable section

variable {V : Type}

/-! ## 1. Splitting-only trees -/

/-- An operation tree without cuts: only splittings. -/
def NoCut {M : RawIncidence} : OperationTree M V → Prop
  | .leaf => True
  | .cut _ _ _ => False
  | .split _ _ next => ∀ j, NoCut (next j)

/-- A branch of a splitting-only tree performs no cut. -/
theorem cutList_eq_nil_of_noCut {M : RawIncidence} :
    ∀ {t : OperationTree M V}, NoCut t → ∀ b : Branch t, Branch.cutList b = []
  | .leaf, _, Branch.leaf => rfl
  | .cut _ _ _, h, _ => False.elim h
  | .split _ _ _, h, Branch.split j b => cutList_eq_nil_of_noCut (h j) b

/-! ## 2. Pulling a later-stage cell back to the original variables -/

section Pullback

variable {source middle : MoleculeData} {d : ℕ}

/-- The original real associated variables read at a later deletion stage:
the actual state transport of the prefix, between the full charts. -/
def stageMap (trace : ODeletionPrefix source middle) (hfull : source.IsFull) :
    Definition73RealAssociatedVariables d source.incidence →
      Definition73RealAssociatedVariables d middle.incidence :=
  fun input =>
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d)
      (trace.target_isFull hfull)).symm
      (trace.stateTransport
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) hfull input))

theorem measurable_stageMap (trace : ODeletionPrefix source middle) (hfull : source.IsFull) :
    Measurable (stageMap (d := d) trace hfull) :=
  (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
    (trace.target_isFull hfull)).symm.measurable.comp
    ((trace.measurable_stateTransport (d := d)).comp
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).measurable)

/-- The cell of a splitting performed after the deletions `trace`, read in
the original variables.  It depends on the deleted clocks only through the
actual transport, and is kept inside the original observable. -/
def pullbackCell (trace : ODeletionPrefix source middle) (hfull : source.IsFull)
    (cell : Set (Definition73RealAssociatedVariables d middle.incidence)) :
    Set (Definition73RealAssociatedVariables d source.incidence) :=
  stageMap trace hfull ⁻¹' cell

theorem measurableSet_pullbackCell (trace : ODeletionPrefix source middle)
    (hfull : source.IsFull)
    {cell : Set (Definition73RealAssociatedVariables d middle.incidence)}
    (hcell : MeasurableSet cell) :
    MeasurableSet (pullbackCell (d := d) trace hfull cell) :=
  hcell.preimage (measurable_stageMap trace hfull)

end Pullback

/-! ## 3. Legal words -/

/-- The analytic choices of one target branch: schedule, presentation family
and an admissible profile family for its terminal measure. -/
structure BranchChoices (target : MoleculeData) (d : ℕ) where
  schedule : target.incidence.Definition73AtomLinearization
  presentations : target.incidence.Definition73AtomBranchPresentationFamily
  vectorProfiles : target.incidence.Atom → Bool → PhasePoint d → ℝ
  radialProfiles : target.incidence.Atom → ℝ → ℝ
  vectorNonnegative : ∀ atom branch point, 0 ≤ vectorProfiles atom branch point
  radialNonnegative : ∀ atom radius, 0 ≤ radialProfiles atom radius
  vectorCompact : ∀ atom branch, HasCompactSupport (vectorProfiles atom branch)
  radialCompact : ∀ atom, HasCompactSupport (radialProfiles atom)
  vectorMass : ∀ atom branch, ∫ point : PhasePoint d, vectorProfiles atom branch point = 1
  radialMass : ∀ atom, ∫ radius : ℝ, radialProfiles atom radius = 1

/-- The actual terminal joint measure of a cut tree under these choices. -/
def BranchChoices.measure {target : MoleculeData} {d : ℕ} (c : BranchChoices target d)
    {wf : target.WellFormed} (tree : CutTree target wf) (hd : 0 < d) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) :
    Measure (Definition73RealAssociatedVariables d target.incidence ×
      Definition73FixedPhaseConfiguration d target.incidence) :=
  terminalDistributionMeasure tree c.schedule c.presentations hd hepsilon
    c.vectorProfiles c.radialProfiles c.vectorNonnegative c.radialNonnegative
    c.vectorCompact c.radialCompact c.vectorMass c.radialMass

/-- **A legal operation word (Definition 8.10).**  Splittings on the
original molecule (including pulled-back later-stage splittings), then, on
every original branch, a deletion prefix and a certified tree of cuts and
splittings on its target. -/
structure LegalWord (source : MoleculeData) (d : ℕ) where
  /-- The splittings performed on the original molecule. -/
  preSplit : OperationTree source.incidence (Definition73RealAssociatedVariables d source.incidence)
  /-- Deletions precede every cut: no cut before the deletions. -/
  preSplit_noCut : NoCut preSplit
  /-- Every original splitting decomposes `1` into measurable cells. -/
  preSplit_certified : SplitCertified preSplit
  /-- The molecule reached by the deletions of each original branch. -/
  target : Branch preSplit → MoleculeData
  /-- The certified deletions of each original branch. -/
  trace : ∀ β, ODeletionPrefix source (target β)
  /-- The cuts and splittings performed after the deletions of each branch. -/
  tree : ∀ β, OperationTree (target β).incidence
    (Definition73RealAssociatedVariables d (target β).incidence)
  /-- Every later splitting decomposes `1` into measurable cells. -/
  tree_certified : ∀ β, SplitCertified (tree β)

/-- Every cut of every target branch is legal in the legacy sense. -/
def LegalWord.IsLegal {source : MoleculeData} {d : ℕ} (w : LegalWord source d) : Prop :=
  ∀ (β : Branch w.preSplit) (b : Branch (w.tree β)),
    b.Legal (initialState (w.target β).incidence _)

/-- The actual cut tree of a target branch. -/
def LegalWord.cutTree {source : MoleculeData} {d : ℕ} (w : LegalWord source d)
    (β : Branch w.preSplit) (b : Branch (w.tree β)) :
    CutTree (w.target β) (w.trace β).target_wellFormed :=
  Branch.toCutTree (w.trace β).target_wellFormed b

/-- For a legal word the actual tree of every target branch corresponds to
its legacy run (Section 1 of the branch module). -/
theorem LegalWord.corresponds {source : MoleculeData} {d : ℕ} (w : LegalWord source d)
    (hlegal : w.IsLegal) (β : Branch w.preSplit)
    (hne : (Finset.univ : Finset (w.target β).incidence.Atom) ≠ ∅) (b : Branch (w.tree β)) :
    Corresponds (w.cutTree β b) (Branch.run b (initialState (w.target β).incidence _)).molecule :=
  corresponds_toCutTree (w.trace β).target_wellFormed b hne (hlegal β b)

/-! ## 4. (8.9) for a legal word -/

section Word

variable {source : MoleculeData} {d : ℕ}

/-- **(8.9) for a legal word.**  The original full regular integral of
`Q_M 1_P` is the double sum, over the original splitting branches `β` and
the target branches `b`, of the restored observable of `Q_M 1_{P ∩ cell β}`
on the cell of `b`, against the actual terminal joint measure of the actual
cut tree of `b`. -/
theorem literal_indicator_eq_sum_word (w : LegalWord source d)
    (choices : ∀ β, BranchChoices (w.target β) d)
    (hfull : source.IsFull) (sourceWf : source.WellFormed)
    (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) {epsilon : ℝ}
    (initialLinks : AdmissibleInitialLinkFactor (d := d) sourceWf labels epsilon)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) (hepsilon : 0 < epsilon)
    (event : Set (Definition73RealAssociatedVariables d source.incidence))
    (hevent : MeasurableSet event) :
    let literalQ := fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input hfull lowest labels tau fA initialLinks) input)
    let allEdgeQ := fun (β : Branch w.preSplit)
      (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) =>
      (Branch.cells β ∩ event).indicator literalQ
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm state)
    sourceSchedule.definition73FullRegularAssociatedLIntegral hfull
        sourceWf.linePathWellFormed sourcePresentations epsilon (event.indicator literalQ) =
      ∑ β : Branch w.preSplit, ∑ b : Branch (w.tree β), ∫⁻ joint,
        {input | input.1 ∈ Branch.cells b}.indicator
          (fun input => restoredObservable (w.trace β) sourceSchedule sourcePresentations epsilon
            (allEdgeQ β)
            ((nonfullFixedCoordinateMeasurableEquiv (d := d)
              (M := (w.target β).incidence)).symm input))
          joint
          ∂(choices β).measure (w.cutTree β b) hd hepsilon := by
  intro literalQ allEdgeQ
  have measurableLiteral : Measurable literalQ :=
    ENNReal.measurable_ofReal.comp
      (measurable_definition73RealTimeZeroExtension
        (measurable_definition73FullLiteralEquation78Input
          hfull lowest labels tau fA initialLinks))
  have split := sourceSchedule.definition73FullRegularAssociatedLIntegral_eq_sum_indicator hfull
    sourceWf.linePathWellFormed sourcePresentations epsilon
    (Finset.univ : Finset (Branch w.preSplit)) Branch.cells
    (fun β _ => Branch.measurableSet_cells w.preSplit_certified β)
    (fun β _ β' _ hne => cells_disjoint w.preSplit_certified hne)
    (measurableLiteral.indicator hevent)
    (by
      intro input _
      obtain ⟨β, hβ, -⟩ := cells_existsUnique w.preSplit w.preSplit_certified input
      exact Set.mem_iUnion₂.mpr ⟨β, Finset.mem_univ β, hβ⟩)
  refine split.trans (Finset.sum_congr rfl fun β _ => ?_)
  have hindicator : (Branch.cells β).indicator (event.indicator literalQ) =
      (Branch.cells β ∩ event).indicator literalQ :=
    Set.indicator_indicator _ _ _
  rw [hindicator]
  exact literal_indicator_eq_sum_branches (w.trace β) hfull lowest labels tau fA initialLinks
    sourceSchedule (choices β).schedule sourcePresentations (choices β).presentations hd hepsilon
    (choices β).vectorProfiles (choices β).radialProfiles (choices β).vectorNonnegative
    (choices β).radialNonnegative (choices β).vectorCompact (choices β).radialCompact
    (choices β).vectorMass (choices β).radialMass (Branch.cells β ∩ event)
    ((Branch.measurableSet_cells w.preSplit_certified β).inter hevent)
    (w.tree β) (w.tree_certified β)

end Word

end

end Boltzmann.Molecule.ActualProfileCutTree.P818

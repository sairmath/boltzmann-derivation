module

public import Boltzmann.Estimates.Section15QuantitativeTreeTransportPrefix
public import Boltzmann.Estimates.Section15QuantitativeTreeArtificialRootCounts

/-!
# Section 15 tree, file 11: relayering a legal word from `M°^{+j}` to `M°`

Locked source: arXiv:2408.07818v3, Definition 8.10 (legal operation words,
printed page 84), Definition 9.4 (printed page 92) and the proof of
Proposition 6.3, Case 2 (printed page 178).

A legal word on a molecule is relayered by keeping its splitting tree, its
cut trees and its cells, and relayering every deletion target together with
its deletion prefix (`relayerWord`). For the carrier `C = M°^{+j}` and the
finish values of `M°`, the relayered molecule is literally `M°`: only the
finish values of the `j` chosen lines change, from the root sentinel back to
their physical top layer, which contains every layer (`carrier_dominates`).

On the same leaves, the relayered word has literally the same legality,
initial states, cells, state transports, output molecules, inherited gain
ends, support restriction and counters. The goodness context differs only in
its finish values, which Definition 9.4 never reads (it reads atom layers
only). The carrier input is the `M°` input itself (`carrierInput`): the
incidence, links, labels, presentations, `τ` and `f^A` are those of `M°`.

Nonclaims: no ledger, leaf-count or constant comparison is made here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTreeTransport

open Classical Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.HardSphere.Proposition97Qualified
open Boltzmann.Estimates.Section15QuantitativeCount
open Boltzmann.Estimates.Section15QuantitativeTreeRemoval
open Boltzmann.Estimates.Section15QuantitativeTreeArtificialRoot
open Boltzmann.Molecule.ActualProfileCutTree.P818

noncomputable section

/-! ## Relayering a legal word -/

/-- A legal word relayered: the trees and cells are kept, every deletion
target and prefix is relayered. -/
abbrev relayerWord {source : MoleculeData} {d : ℕ} (word : LegalWord source d)
    (finish : source.incidence.Line → FinishLayer source.layers.bounds)
    (dominates : FinishDominates source finish) : LegalWord (withFinish source finish) d where
  preSplit := word.preSplit
  preSplit_noCut := word.preSplit_noCut
  preSplit_certified := word.preSplit_certified
  target branch := withFinish (word.target branch) (pushFinishPrefix (word.trace branch) finish)
  trace branch := relayerPrefix (word.trace branch) finish dominates
  tree branch := word.tree branch
  tree_certified branch := word.tree_certified branch

/-! ## The carrier `M°^{+j}` and its relayering to `M°` -/

section Carrier

variable (source : InitialGainMolecule) (selection : ArtificialSelection (removal source))

/-- The artificial-root carrier `C = M°^{+j}`. -/
abbrev carrier : InitialGainMolecule := artificialRoot (removal source) selection.lines

/-- The finish values of `M°` dominate those of the carrier. -/
theorem carrier_dominates :
    FinishDominates (carrier source selection).molecule.data
      (removal source).molecule.data.layers.finishLayer := by
  intro line layer contains
  by_cases member : line ∈ selection.lines
  · rw [finishLayer_eq_top_of_chosen (selection.chosenTopLines (removal source)) member]
    exact AtomLayer.le_upper layer
  · have same : (carrier source selection).molecule.data.layers.finishLayer line =
        (removal source).molecule.data.layers.finishLayer line := ite_eq_right member
    rw [same] at contains
    exact contains

/-- Relayering the carrier by the finish values of `M°` gives `M°`. -/
theorem withFinish_carrier :
    withFinish (carrier source selection).molecule.data
        (removal source).molecule.data.layers.finishLayer =
      (removal source).molecule.data :=
  rfl

variable {source selection}

/-- A word on the carrier, relayered to a word on `M°`. -/
abbrev relayeredWord {d : ℕ} (word : Word (carrier source selection) d) :
    Word (removal source) d :=
  relayerWord word (removal source).molecule.data.layers.finishLayer
    (carrier_dominates source selection)

/-- The `M°` input read on the carrier: the same data. -/
abbrev carrierInput {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput (removal source) .regular d epsilon) :
    QualifiedSourceInput (carrier source selection) .regular d epsilon where
  dimension := input.dimension
  full := input.full
  lowest := input.lowest
  labels := input.labels
  tau := input.tau
  fA := input.fA
  initialLinks := input.initialLinks
  presentations := input.presentations

theorem carrierInput_aligned {d : ℕ} {parameters : Proposition325Parameters}
    (input : QualifiedSourceInput (removal source) .regular d parameters.epsilon)
    (aligned : ActualInputAligned parameters input) :
    ActualInputAligned parameters (carrierInput (selection := selection) input) :=
  aligned

/-! ## The relayered word reads the same leaves -/

variable {d : ℕ} {epsilon : ℝ}

theorem relayered_trace (word : Word (carrier source selection) d)
    (branch : RawIncidence.OperationTree.Branch word.preSplit) :
    (relayeredWord word).trace branch =
      relayerPrefix (word.trace branch) (removal source).molecule.data.layers.finishLayer
        (carrier_dominates source selection) :=
  rfl

/-- The relayered word keeps the splitting tree on the original variables. -/
theorem relayeredWord_preSplit (word : Word (carrier source selection) d) :
    (relayeredWord word).preSplit = word.preSplit :=
  rfl

/-- The relayered word keeps every cut tree. -/
theorem relayeredWord_tree (word : Word (carrier source selection) d)
    (branch : RawIncidence.OperationTree.Branch word.preSplit) :
    (relayeredWord word).tree branch = word.tree branch :=
  rfl

/-- Only the deletion targets are relayered. -/
theorem relayeredWord_target (word : Word (carrier source selection) d)
    (branch : RawIncidence.OperationTree.Branch word.preSplit) :
    (relayeredWord word).target branch =
      withFinish (word.target branch)
        (pushFinishPrefix (word.trace branch) (removal source).molecule.data.layers.finishLayer) :=
  rfl

theorem relayered_legal (word : Word (carrier source selection) d)
    (legal : ∀ leaf : Leaf word, leaf.2.Legal (initialState (word.target leaf.1)))
    (leaf : Leaf (relayeredWord word)) :
    leaf.2.Legal (initialState ((relayeredWord word).target leaf.1)) :=
  legal leaf

theorem relayered_card_leaf (word : Word (carrier source selection) d) :
    Fintype.card (Leaf (relayeredWord word)) = Fintype.card (Leaf word) :=
  rfl

theorem relayered_badCount (word : Word (carrier source selection) d)
    (leaf : Leaf (relayeredWord word)) :
    badCount (relayeredWord word) leaf = badCount word leaf :=
  rfl

/-- The inherited gain ends of the relayered word are those of the word. -/
theorem relayered_inheritedGain_ends (word : Word (carrier source selection) d)
    (leaf : Leaf (relayeredWord word)) :
    (inheritedGain (relayeredWord word) leaf).ends = (inheritedGain word leaf).ends := by
  change (removal source).gain.ends.map (q1218_actual_prefix_bottomEndEquiv
      (relayerPrefix (word.trace leaf.1) (removal source).molecule.data.layers.finishLayer
        (carrier_dominates source selection))).toEmbedding =
    (carrier source selection).gain.ends.map
      (q1218_actual_prefix_bottomEndEquiv (word.trace leaf.1)).toEmbedding
  rw [relayerPrefix_bottomEndEquiv]
  rfl

end Carrier

/-! ## Stage maps and goodness contexts -/

theorem stageMap_relayer {source target : MoleculeData} {d : ℕ}
    (trace : ODeletionPrefix source target)
    (finish : source.incidence.Line → FinishLayer source.layers.bounds)
    (dominates : FinishDominates source finish) (hfull : source.IsFull) :
    stageMap (d := d) (relayerPrefix trace finish dominates) hfull = stageMap trace hfull := by
  unfold stageMap
  rw [relayerPrefix_stateTransport]

/-- A goodness context with replaced finish values. -/
def relayerContext {d : ℕ} {M : RawIncidence} (ctx : RawIncidence.GoodnessContext d M)
    (finish : M.Line → FinishLayer ctx.layers.bounds) : RawIncidence.GoodnessContext d M :=
  { ctx with layers := { ctx.layers with finishLayer := finish } }

section Goodness

variable {d : ℕ} {target : MoleculeData}
  {finish : target.incidence.Line → FinishLayer target.layers.bounds}
  (gain' : InitialGainSet (withFinish target finish)) (gain : InitialGainSet target)
  (ends : gain'.ends = gain.ends) (ctx : RawIncidence.GoodnessContext d target.incidence)
  (other : target.incidence.Line → FinishLayer ctx.layers.bounds)
include ends

theorem hasGainAt_relayer (atoms : Finset target.incidence.Atom) :
    InitialGainGoodness.HasGainAt gain' atoms ↔ InitialGainGoodness.HasGainAt gain atoms := by
  unfold InitialGainGoodness.HasGainAt
  rw [ends]

theorem hasGainEdge_relayer (edge : target.incidence.Edge) :
    InitialGainGoodness.HasGainEdge gain' edge ↔ InitialGainGoodness.HasGainEdge gain edge := by
  unfold InitialGainGoodness.HasGainEdge
  rw [ends]

/-- Definition 9.4 with the initial-gain branch does not read finish values. -/
theorem isGood_relayer (earlier : target.incidence.CutMolecule) (X : target.incidence.CutComponent) :
    InitialGainGoodness.Component.IsGood gain' (relayerContext ctx other) earlier X ↔
      InitialGainGoodness.Component.IsGood gain ctx earlier X := by
  unfold InitialGainGoodness.Component.IsGood
  rw [hasGainAt_relayer gain' gain ends]
  exact Iff.rfl

theorem isGoodThree_relayer (earlier : target.incidence.CutMolecule)
    (X : target.incidence.CutComponent) :
    InitialGainGoodness.Component.IsGoodThree gain' (relayerContext ctx other) earlier X ↔
      InitialGainGoodness.Component.IsGoodThree gain ctx earlier X := by
  unfold InitialGainGoodness.Component.IsGoodThree
  rw [hasGainAt_relayer gain' gain ends]
  exact Iff.rfl

theorem isNormal_relayer (earlier : target.incidence.CutMolecule)
    (X : target.incidence.CutComponent) :
    InitialGainGoodness.Component.IsNormal gain' (relayerContext ctx other) earlier X ↔
      InitialGainGoodness.Component.IsNormal gain ctx earlier X := by
  unfold InitialGainGoodness.Component.IsNormal
  rw [isGoodThree_relayer gain' gain ends]
  exact Iff.rfl

theorem isGoodEmptyEnd_relayer (edge : target.incidence.Edge) :
    InitialGainGoodness.Component.IsGoodEmptyEnd gain' (relayerContext ctx other) edge ↔
      InitialGainGoodness.Component.IsGoodEmptyEnd gain ctx edge := by
  unfold InitialGainGoodness.Component.IsGoodEmptyEnd
  rw [hasGainEdge_relayer gain' gain ends]
  exact Iff.rfl

end Goodness

/-! ## Classification, payment and counters on the relayered word -/

section Readback

variable {source : InitialGainMolecule} {selection : ArtificialSelection (removal source)}
  {d : ℕ} {epsilon : ℝ}

theorem relayered_goodnessContext
    (input : QualifiedSourceInput (removal source) .regular d epsilon)
    (word : Word (carrier source selection) d) (leaf : Leaf (relayeredWord word)) :
    goodnessContext input (relayeredWord word) leaf =
      relayerContext (goodnessContext (carrierInput input) word leaf)
        (pushFinishPrefix (word.trace leaf.1) (removal source).molecule.data.layers.finishLayer) := by
  have stage : stageMap (d := d) ((relayeredWord word).trace leaf.1) input.full =
      stageMap (word.trace leaf.1) input.full :=
    stageMap_relayer (word.trace leaf.1) (removal source).molecule.data.layers.finishLayer
      (carrier_dominates source selection) input.full
  unfold goodnessContext relayerContext originalCell
  rw [stage]
  rfl

/-- The relayered word has literally the same cells on the original variables:
the leaf partition of the whole variable space is unchanged. -/
theorem relayered_originalCell (input : QualifiedSourceInput (removal source) .regular d epsilon)
    (word : Word (carrier source selection) d) (leaf : Leaf (relayeredWord word)) :
    originalCell input (relayeredWord word) leaf = originalCell (carrierInput input) word leaf := by
  have stage : stageMap (d := d) ((relayeredWord word).trace leaf.1) input.full =
      stageMap (word.trace leaf.1) input.full :=
    stageMap_relayer (word.trace leaf.1) (removal source).molecule.data.layers.finishLayer
      (carrier_dominates source selection) input.full
  unfold originalCell
  rw [stage]

theorem relayered_classified (input : QualifiedSourceInput (removal source) .regular d epsilon)
    (word : Word (carrier source selection) d) (leaf : Leaf (relayeredWord word))
    (classified : Classified (carrierInput input) word leaf) :
    Classified input (relayeredWord word) leaf := by
  intro i X member
  rw [relayered_goodnessContext]
  rcases classified i X member with good | normal | bad
  · exact Or.inl ((isGood_relayer _ _ (relayered_inheritedGain_ends word leaf) _ _ _ _).mpr good)
  · exact Or.inr (Or.inl ((isNormal_relayer _ _ (relayered_inheritedGain_ends word leaf) _ _ _ _).mpr
      normal))
  · exact Or.inr (Or.inr bad)

theorem relayered_goodCount (input : QualifiedSourceInput (removal source) .regular d epsilon)
    (word : Word (carrier source selection) d) (leaf : Leaf (relayeredWord word)) :
    goodCount input (relayeredWord word) leaf = goodCount (carrierInput input) word leaf := by
  unfold goodCount goodComponentCount goodEmptyCount
  rw [relayered_goodnessContext]
  congr 1
  · congr 1
    apply List.filter_congr
    intro i _
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨X, member, good⟩
      exact ⟨X, member,
        (isGood_relayer _ _ (relayered_inheritedGain_ends word leaf) _ _ _ _).mp good⟩
    · rintro ⟨X, member, good⟩
      exact ⟨X, member,
        (isGood_relayer _ _ (relayered_inheritedGain_ends word leaf) _ _ _ _).mpr good⟩
  · congr 1
    apply Finset.filter_congr
    intro edge _
    exact isGoodEmptyEnd_relayer _ _ (relayered_inheritedGain_ends word leaf) _ _ edge

theorem relayered_paidOnce (word : Word (carrier source selection) d)
    (leaf : Leaf (relayeredWord word))
    (paid : GainPaidOnce (epsilon := epsilon) word leaf) :
    GainPaidOnce (epsilon := epsilon) (relayeredWord word) leaf := by
  obtain ⟨disjoint, cover, factor⟩ := paid
  refine ⟨disjoint, cover, ?_⟩
  have empty : InitialGainAllocation.onEmpty (inheritedGain (relayeredWord word) leaf) =
      InitialGainAllocation.onEmpty (inheritedGain word leaf) := by
    unfold InitialGainAllocation.onEmpty
    rw [relayered_inheritedGain_ends]
  have atoms : ∀ atoms, InitialGainAllocation.onAtoms (inheritedGain (relayeredWord word) leaf) atoms =
      InitialGainAllocation.onAtoms (inheritedGain word leaf) atoms := by
    intro atoms
    unfold InitialGainAllocation.onAtoms
    rw [relayered_inheritedGain_ends]
    rfl
  change (carrier source selection).gain.factor d epsilon = _
  rw [empty]
  simp only [atoms]
  exact factor

end Readback


end

end Boltzmann.Estimates.Section15QuantitativeTreeTransport

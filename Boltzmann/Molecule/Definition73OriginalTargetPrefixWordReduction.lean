module

public import Boltzmann.Molecule.Definition73OriginalTargetPrefixWordCells
public import Boltzmann.Molecule.Definition73OriginalTargetPrefixWordState
public import Boltzmann.Molecule.Definition73AssembledAssociatedReduction
public import Boltzmann.Molecule.AssociatedReductionIsoTransport
public import Boltzmann.HardSphere.CanonicalPositiveBandPrescribedReduction

/-!
# A genuine auxiliary reduction of the actual original-prefix word

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 3.17,
including Footnote 6, Definition 3.22 and Remark 3.24, Definition 7.3
and Remark 7.4(1), printed pages 27--30, 32--33 and 64--65.

The SAME actual word is temporarily given one layer of width query.
Every retained original event has time strictly between zero and query,
so the already constructed word state lies in its genuine whole strict
domain. Its regular-contact conditions, parent order and injective clocks
are proved by the preceding literal original-to-word construction.

The existing complete AssociatedTopologicalReduction constructor supplies
the actual global maximal-piece equivalence, collision bijection and every
incidence field. The auxiliary lowest layer is one, hence its clock-origin
change is exactly the identity on BOTH phases and times. The proved whole
assembly identity transports this genuine reduction to the original closed
history's incoming free continuation. Its horizon is exactly query.

No dynamics certificate, reduction, phase alignment, noGrid, contact
separation or future-flight law is assumed. The original first layer one,
C-kind, complete regular state, whole D and injective times stay explicit;
dimension at least two and a positive query are the additional geometric
requirements. No original upper-layer-one or fullness premise is needed.

This is an AUXILIARY associated reduction at width query. It is not yet the
printed prescribed reduction at the original tau: the actual prescribed
layers, terminal band and all final window obligations remain for a
separate explicit relayer. No oracle acceptance, zero-band resolution or
unrestricted original-future identity is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.WellFormed

open Boltzmann.HardSphere Classical
open scoped NNReal

noncomputable section

variable {target : MoleculeData} {d : ℕ}
    (hWF : target.WellFormed) (hC : target.IsCMolecule)
    (firstLayer : target.layers.bounds.ellLo = 1)
    (labels : NormalizedLineLabeling target.incidence)
    (presentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d target.incidence)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (hD : state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau)
    (hinjective : Function.Injective state.2) (query : ℝ≥0)

local notation "Regular" =>
  RawIncidence.LinePathWellFormed.regularTrajectoryOn_definition73AssembledTrajectory_of_allRegular
    (MoleculeData.WellFormed.linePathWellFormed hWF) labels presentations hepsilon state hregular
      (And.right hD) hinjective query
local notation "Word" => RegularTrajectoryOn.strictPastCollisionOrderedPairs Regular
local notation "WordRaw" => physicalCollisionWordRawIncidence Word
local notation "AtomEquiv" => definition73OriginalTargetPrefixAtomEquiv
  hWF hC firstLayer labels presentations tau hepsilon state hregular hD hinjective query
local notation "WordState" => definition73OriginalTargetPrefixWordState
  hWF hC firstLayer labels presentations tau hepsilon state hregular hD hinjective query
local notation "WordLabels" => RegularTrajectoryOn.strictPastCollisionWordLineLabeling Regular
local notation "WordPresentations" => physicalCollisionWordAtomBranchPresentationFamily Word
local notation "WordC" => physicalCollisionWordRawIncidence_isCMolecule Word
local notation "Continuation" => historyFreeContinuation (restrictTrajectory
  (RawIncidence.LinePathWellFormed.definition73AssembledTrajectory
    (MoleculeData.WellFormed.linePathWellFormed hWF) labels (Prod.fst state) (Prod.snd state)) query)

variable (hd : 2 ≤ d) (queryPos : 0 < query)

local notation "AuxWidth" => (Subtype.mk query queryPos : PositiveLayerWidth)
local notation "AuxData" =>
  RegularTrajectoryOn.strictPastCollisionWordPrescribedMoleculeData Regular 1 (by omega) AuxWidth
local notation "AuxWF" =>
  RegularTrajectoryOn.strictPastCollisionWordPrescribedMoleculeData_wellFormed
    Regular 1 (by omega) AuxWidth
local notation "Shifted" => MeasurableEquiv.symm (definition73AllEdgeClockOriginMeasurableEquiv
  (((LayerBounds.ellLo (LayerData.bounds (MoleculeData.layers AuxData)) : ℝ) - 1) *
    ((Subtype.val AuxWidth : ℝ≥0) : ℝ))) WordState

private theorem auxiliaryWordDomain :
    (WordState).2 ∈ definition73RealAssociatedTimeDomain (AuxData).layers AuxWidth := by
  constructor
  · intro atom
    have layerOne : ((AuxData).layers.atomLayer atom).1 = 1 := by
      have lower := AtomLayer.lower_le ((AuxData).layers.atomLayer atom)
      have upper := AtomLayer.le_upper ((AuxData).layers.atomLayer atom)
      change 1 ≤ ((AuxData).layers.atomLayer atom).1 at lower
      change ((AuxData).layers.atomLayer atom).1 ≤ 1 at upper
      omega
    rw [layerOne]
    simp only [Nat.cast_one, sub_self, zero_mul, one_mul]
    have sourcePositive : 0 < state.2 ((AtomEquiv) atom).1 := by
      have localBounds := definition73AllEdgeClockOrigin_symm_time_mem_localWindows
        target tau state hD ((AtomEquiv) atom).1
      have positive := localBounds.2.1
      change 0 < state.2 ((AtomEquiv) atom).1 -
        ((target.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ) at positive
      simpa only [firstLayer, Nat.cast_one, sub_self, zero_mul, sub_zero] using positive
    exact ⟨sourcePositive, ((AtomEquiv) atom).2⟩
  · exact definition73OriginalTargetPrefixWordState_parent_time hWF hC firstLayer labels
      presentations tau hepsilon state hregular hD hinjective query

private theorem auxiliaryWordZeroOrigin : Shifted = WordState := by
  have origin : (((AuxData).layers.bounds.ellLo : ℝ) - 1) * ((AuxWidth).1 : ℝ) = 0 := by
    change (((1 : ℕ) : ℝ) - 1) * (query : ℝ) = 0
    simp only [Nat.cast_one, sub_self, zero_mul]
  rw [origin]
  apply Prod.ext
  · funext edge
    change Kinetic.freeTransport 0 ((WordState).1 edge) = (WordState).1 edge
    exact Kinetic.freeTransport_zero _
  · funext atom
    change (WordState).2 atom - 0 = (WordState).2 atom
    exact sub_zero _

/-- The one-layer engineering horizon is literally the supplied query,
not the original tau and not a rounded or shortened history endpoint. -/
theorem definition73OriginalTargetPrefixWordReduction_horizon :
    associatedTransportTime AuxData (AuxWidth).1 = query := by
  change (((1 - 1 + 1 : ℕ) : ℝ≥0) * query) = query
  simp only [Nat.sub_self, Nat.zero_add, Nat.cast_one, one_mul]

/-- Construct the EXISTING complete associated reduction on the actual
one-layer auxiliary WORD. All geometry is derived from its literal state;
the exact whole-trajectory equality supplies only an equality transport. -/
def definition73OriginalTargetPrefixWordReduction :
    AssociatedTopologicalReduction AuxData epsilon Continuation (AuxWidth).1 := by
  have wordRegular : ∀ atom, WordState ∈
      (WordPresentations atom).definition73RegularContactStateSet epsilon := by
    intro atom
    exact definition73OriginalTargetPrefixWordState_regular hWF hC firstLayer labels
      presentations tau hepsilon state hregular hD hinjective query (WordPresentations atom)
  let reduction := (AuxWF).definition73AssembledAssociatedReduction hd (by exact le_rfl)
    WordLabels WordPresentations AuxWidth hepsilon WordState WordC wordRegular
    (auxiliaryWordDomain hWF hC firstLayer labels presentations tau hepsilon state
      hregular hD hinjective query queryPos)
    (definition73OriginalTargetPrefixWordState_time_injective hWF hC firstLayer labels
      presentations tau hepsilon state hregular hD hinjective query)
  have assembly : (AuxWF).linePathWellFormed.definition73AssembledTrajectory
      WordLabels (Shifted).1 (Shifted).2 = Continuation := by
    rw [auxiliaryWordZeroOrigin hWF hC firstLayer labels presentations tau hepsilon
      state hregular hD hinjective query queryPos]
    exact definition73OriginalTargetPrefixWordState_assembledTrajectory_eq_historyFreeContinuation
      hWF hC firstLayer labels presentations tau hepsilon state hregular hD hinjective query
  exact reduction.trajectoryCast assembly

/-- Every stored event time is the SAME actual strict-word collision clock
after the zero-origin and whole-trajectory equality transports. -/
theorem definition73OriginalTargetPrefixWordReduction_eventTime
    (atom : (WordRaw).Atom) :
    (definition73OriginalTargetPrefixWordReduction hWF hC firstLayer labels presentations
      tau hepsilon state hregular hD hinjective query hd queryPos).events.eventTime atom =
        (Regular).strictPastCollisionWordAtomTime atom := by
  apply Subtype.ext
  unfold definition73OriginalTargetPrefixWordReduction
  rw [AssociatedTopologicalReduction.trajectoryCast_events_eventTime]
  change (WordState).2 atom - (((1 : ℕ) : ℝ) - 1) * (query : ℝ) = _
  rw [Nat.cast_one, sub_self, zero_mul, sub_zero]
  exact definition73OriginalTargetPrefixWordState_collisionTime hWF hC firstLayer labels
    presentations tau hepsilon state hregular hD hinjective query atom

/-- The genuine maximal-piece chart retains the SAME word C-edge's literal
physical owner and entire incidence time cell, including unbounded final
pieces and untouched physical lines. -/
theorem definition73OriginalTargetPrefixWordReduction_segmentPieceEquiv_spec
    (segment : (WordRaw).MaximalOvSegment) :
    let edge := (WordC).cSkeletonEdgeEquivEdge segment
    let piece := (definition73OriginalTargetPrefixWordReduction hWF hC firstLayer labels
      presentations tau hepsilon state hregular hD hinjective query hd queryPos).segmentPieceEquiv
        segment
    piece.1.particle = WordLabels ((WordRaw).lineOfEdge edge) ∧
      piece.1.times = definition73EdgeTimeCell (WordState).2 edge := by
  have wordRegular : ∀ atom, WordState ∈
      (WordPresentations atom).definition73RegularContactStateSet epsilon := by
    intro atom
    exact definition73OriginalTargetPrefixWordState_regular hWF hC firstLayer labels
      presentations tau hepsilon state hregular hD hinjective query (WordPresentations atom)
  let reduction := (AuxWF).definition73AssembledAssociatedReduction hd (by exact le_rfl)
    WordLabels WordPresentations AuxWidth hepsilon WordState WordC wordRegular
    (auxiliaryWordDomain hWF hC firstLayer labels presentations tau hepsilon state
      hregular hD hinjective query queryPos)
    (definition73OriginalTargetPrefixWordState_time_injective hWF hC firstLayer labels
      presentations tau hepsilon state hregular hD hinjective query)
  have assembly : (AuxWF).linePathWellFormed.definition73AssembledTrajectory
      WordLabels (Shifted).1 (Shifted).2 = Continuation := by
    rw [auxiliaryWordZeroOrigin hWF hC firstLayer labels presentations tau hepsilon
      state hregular hD hinjective query queryPos]
    exact definition73OriginalTargetPrefixWordState_assembledTrajectory_eq_historyFreeContinuation
      hWF hC firstLayer labels presentations tau hepsilon state hregular hD hinjective query
  have spec := (AuxWF).definition73AssembledAssociatedReduction_segmentPieceEquiv_spec
    hd (by exact le_rfl) WordLabels WordPresentations AuxWidth hepsilon WordState WordC
    wordRegular (auxiliaryWordDomain hWF hC firstLayer labels presentations tau hepsilon
      state hregular hD hinjective query queryPos)
    (definition73OriginalTargetPrefixWordState_time_injective hWF hC firstLayer labels
      presentations tau hepsilon state hregular hD hinjective query) segment
  have cellEq := congrArg
    (fun s : Definition73AllEdgeRealAssociatedVariables d WordRaw =>
      definition73EdgeTimeCell s.2 ((WordC).cSkeletonEdgeEquivEdge segment))
    (auxiliaryWordZeroOrigin hWF hC firstLayer labels presentations tau hepsilon
      state hregular hD hinjective query queryPos)
  exact ⟨(AssociatedTopologicalReduction.trajectoryCast_segmentPieceEquiv_particle
    assembly reduction segment).trans spec.1,
    (AssociatedTopologicalReduction.trajectoryCast_segmentPieceEquiv_times
      assembly reduction segment).trans (spec.2.1.trans cellEq)⟩

end

end Boltzmann.Molecule.MoleculeData.WellFormed

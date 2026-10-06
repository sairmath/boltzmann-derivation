module

public import Boltzmann.Molecule.Definition812GeneralCutAnchorFree
public import Boltzmann.Molecule.Definition814FixedTopGeneralCutBoundary
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Native inherited-top blocks and actual copied fixed-top parameters

This first terminal-cut coordinate subpackage works for arbitrary selections.
It partitions ORIGINAL complementary top lines by the actual allocation of
their inherited whole-cut top ends. Both native volumes, including every
original empty line, are retained with coefficient one.

The supplied original fixed-top tuple determines all original fixed phases
only under the explicit fixedAreTop premise. Each ACTUAL output fixed top
then reads either that same inherited input or its actual free-output anchor.
These joint readers are measurable and agree with the existing source chart.

The allocated original blocks are NOT yet identified with the entire actual
OUTPUT complementary-top carriers. That terminal/all-C endpoint-completeness
theorem is separate, as is any comparison of singular source measures.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TerminalCutTopCoordinates

open Classical MeasureTheory
open RetainedFixedTopDisintegration
open RawIncidence.OvSegment GeneralCutInheritedEnds GeneralCutFixedData
open GeneralCutPhaseReader GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputVolume
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutAnchorFree
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom) {d : ℕ}

local notation "M" => data.incidence
local notation "hp" => wellFormed.linePathWellFormed
local notation "ha" => wellFormed.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wellFormed selection)
local notation "Out" side => MoleculeData.incidence (generalCutOutputData data wellFormed selection side)

/-- Reclassify each literal original fixed edge as a fixed TOP, using only
the explicit top-only boundary hypothesis. -/
def fixedEdgeAsTop
    (fixedAreTop : ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
    (edge : Definition73FixedEdge M) : FixedTopEdge M :=
  ⟨⟨edge.val, fixedAreTop edge.val edge.property⟩, edge.property⟩

/-- No original fixed coordinate is integrated or chosen: it is supplied
by the same edge in the fixed-top tuple. -/
def fixedTopToAllFixed
    (fixedAreTop : ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
    (fixed : FixedTopPhase d M) : Definition73FixedPhaseConfiguration d M :=
  fun edge => fixed (fixedEdgeAsTop data fixedAreTop edge)

theorem measurable_fixedTopToAllFixed
    (fixedAreTop : ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge) :
    Measurable (fixedTopToAllFixed (d := d) data fixedAreTop) :=
  measurable_pi_lambda _ fun edge => measurable_pi_apply (fixedEdgeAsTop data fixedAreTop edge)

theorem fixedTopToAllFixed_readback
    (fixedAreTop : ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    fixedTopToAllFixed data fixedAreTop (fixedTopReader state) =
      definition73RestrictFixedPhase d M state.1 := rfl

/-- Decode an actual output fixed TOP to the SAME whole-cut fixed edge.
Its top status is not inferred for any other fixed edge. -/
def outputFixedTopWholeEdge (side : Bool) (edge : FixedTopEdge (Out side)) :
    Definition73FixedEdge Whole :=
  ⟨(generalCutOutputEdgeEquiv data wellFormed selection side edge.val.val).val,
    (generalCutOutputEdgeEquiv_fixed_iff data wellFormed selection side edge.val.val).mp
      edge.property⟩

/-- Inherited original input and literal new free anchor, evaluated on
the ACTUAL output fixed-top carrier. -/
def outputFixedTopFromFree (side : Bool)
    (fixedAreTop : ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
    (fixed : FixedTopPhase d M)
    (free : Definition73StarPhaseConfiguration d (Out true)) : FixedTopPhase d (Out side) :=
  fun edge => generalCutFixedPhaseFromFree data wellFormed selection d
    (fixedTopToAllFixed data fixedAreTop fixed) free
    (outputFixedTopWholeEdge data wellFormed selection side edge)

theorem outputFixedTopFromFree_inherited (side : Bool)
    (fixedAreTop : ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
    (fixed : FixedTopPhase d M)
    (free : Definition73StarPhaseConfiguration d (Out true))
    (edge : FixedTopEdge (Out side)) (original : Definition73FixedEdge M)
    (inherited : generalCutFixedEdgeEquiv hp ha selection
      (outputFixedTopWholeEdge data wellFormed selection side edge) = Sum.inl original) :
    outputFixedTopFromFree data wellFormed selection side fixedAreTop fixed free edge =
      fixed (fixedEdgeAsTop data fixedAreTop original) := by
  unfold outputFixedTopFromFree generalCutFixedPhaseFromFree
  rw [inherited]
  rfl

theorem outputFixedTopFromFree_new (side : Bool)
    (fixedAreTop : ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
    (fixed : FixedTopPhase d M)
    (free : Definition73StarPhaseConfiguration d (Out true))
    (edge : FixedTopEdge (Out side))
    (edgeClass : AffectedSegmentPorts.AffectedOriginalClass hp selection)
    (copy : AffectedFixedCopy hp ha selection edgeClass)
    (newCopy : generalCutFixedEdgeEquiv hp ha selection
      (outputFixedTopWholeEdge data wellFormed selection side edge) =
        Sum.inr ⟨edgeClass, copy⟩) :
    outputFixedTopFromFree data wellFormed selection side fixedAreTop fixed free edge =
      free (generalCutAnchorFreeStar data wellFormed selection edgeClass) := by
  unfold outputFixedTopFromFree generalCutFixedPhaseFromFree
  rw [newCopy]

/-- Joint parameter measurability is derived coordinatewise, without any
law or independence hypothesis for the supplied parameter blocks. -/
theorem measurable_outputFixedTopFromFree (side : Bool)
    (fixedAreTop : ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge) :
    Measurable (fun pair : FixedTopPhase d M ×
      Definition73StarPhaseConfiguration d (Out true) =>
        outputFixedTopFromFree data wellFormed selection side fixedAreTop pair.1 pair.2) := by
  apply measurable_pi_lambda
  intro edge
  unfold outputFixedTopFromFree generalCutFixedPhaseFromFree
  cases generalCutFixedEdgeEquiv hp ha selection
      (outputFixedTopWholeEdge data wellFormed selection side edge) with
  | inl original =>
      exact (measurable_pi_apply (fixedEdgeAsTop data fixedAreTop original)).comp measurable_fst
  | inr block =>
      exact (measurable_pi_apply
        (generalCutAnchorFreeStar data wellFormed selection block.1)).comp measurable_snd

/-- The caller supplies a true free-output state; its signed clocks are
not altered and do not enter this phase parameter reader. -/
def outputFixedTopFromFreeState (side : Bool)
    (fixedAreTop : ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
    (fixed : FixedTopPhase d M)
    (free : Definition73AllEdgeRealAssociatedVariables d (Out true)) :
    FixedTopPhase d (Out side) :=
  outputFixedTopFromFree data wellFormed selection side fixedAreTop fixed
    (definition73RestrictStarPhase d (Out true) free.1)

theorem measurable_outputFixedTopFromFreeState (side : Bool)
    (fixedAreTop : ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
    (fixed : FixedTopPhase d M) :
    Measurable (outputFixedTopFromFreeState data wellFormed selection side fixedAreTop fixed) :=
  (measurable_outputFixedTopFromFree data wellFormed selection side fixedAreTop).comp
    (measurable_const.prodMk
      ((measurable_definition73RestrictStarPhase d (Out true)).comp measurable_fst))

/-- SAME original fixed-top parameters and the established original-star
split reproduce the actual output top reader at every source assignment. -/
theorem outputFixedTopFromFree_source (side : Bool)
    (fixedAreTop : ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    outputFixedTopFromFree data wellFormed selection side fixedAreTop
        (fixedTopReader state)
        (generalCutOutputPhaseMeasurableEquiv data wellFormed selection d
          (definition73RestrictStarPhase d M state.1)).1 =
      fixedTopReader (generalCutOutputState data wellFormed selection side
        (generalCutOriginalState hp ha selection state)) := by
  funext edge
  unfold outputFixedTopFromFree
  rw [fixedTopToAllFixed_readback]
  exact generalCutFixedPhaseFromFree_phaseReader data wellFormed selection d state.1
    (outputFixedTopWholeEdge data wellFormed selection side edge)

/-- The actual free output's integrated phases are literally the previously
proved original-star split, for every original raw assignment. -/
theorem freeStarPhase_actualOutput
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    definition73RestrictStarPhase d (Out true)
        (generalCutOutputState data wellFormed selection true
          (generalCutOriginalState hp ha selection state)).1 =
      (generalCutOutputPhaseMeasurableEquiv data wellFormed selection d
        (definition73RestrictStarPhase d M state.1)).1 := by
  funext edge
  have star := generalCutPhaseReader_star hp ha selection d state.1
    (generalCutOutputStarSumEquiv data wellFormed selection (Sum.inl edge))
  have split := generalCutOutputRealAssociatedMeasurableEquiv_free_phase
    data wellFormed selection d (definition73RestrictStarPhase d M state.1, fun _ => 0) edge
  change (generalCutOutputPhaseMeasurableEquiv data wellFormed selection d
      (definition73RestrictStarPhase d M state.1)).1 edge =
    state.1 (generalCutOutputOriginalStarSumEquiv data wellFormed selection (Sum.inl edge)).val
      at split
  change generalCutPhaseReader hp ha selection d state.1
      (generalCutOutputEdgeEquiv data wellFormed selection true edge.val).val = _
  rw [generalCutOutputStarSumEquiv_inl_val] at star
  exact star.trans split.symm

/-- The copied fixed-top tuple reads from the TRUE free output state,
with the original supplied top tuple kept unchanged. -/
theorem outputFixedTopFromFreeState_source (side : Bool)
    (fixedAreTop : ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    outputFixedTopFromFreeState data wellFormed selection side fixedAreTop
        (fixedTopReader state)
        (generalCutOutputState data wellFormed selection true
          (generalCutOriginalState hp ha selection state)) =
      fixedTopReader (generalCutOutputState data wellFormed selection side
        (generalCutOriginalState hp ha selection state)) := by
  unfold outputFixedTopFromFreeState
  rw [freeStarPhase_actualOutput]
  exact outputFixedTopFromFree_source data wellFormed selection side fixedAreTop state

/-- Actual allocation of the inherited top of an ORIGINAL complementary
line. This predicate refers to the constructed cut, not to a chosen split. -/
def OriginalComplementTopFree (line : ComplementTopLine hp) : Prop :=
  GeneralCutEdgeFree data wellFormed selection
    (generalCutTopEndEmbedding hp ha selection (wellFormed.linePathWellFormed.lineEnds.topEndOf line.val)).val

abbrev FreeOriginalComplementTop :=
  {line : ComplementTopLine hp // OriginalComplementTopFree data wellFormed selection line}

abbrev FixedOriginalComplementTop :=
  {line : ComplementTopLine hp // ¬ OriginalComplementTopFree data wellFormed selection line}

/-- Every original empty line goes to the FREE block, not to a removed
or artificially normalized spectator block. -/
theorem originalComplementTopFree_of_empty (line : ComplementTopLine hp)
    (empty : data.incidence.edgeForm (wellFormed.linePathWellFormed.lineEnds.topEndOf line.val).val = .emptyEnd) :
    OriginalComplementTopFree data wellFormed selection line := by
  exact generalCutEdgeFree_of_emptyEnd data wellFormed selection _
    ((generalCutTopEndEmbedding_form hp ha selection (wellFormed.linePathWellFormed.lineEnds.topEndOf line.val)).trans empty)

/-- Exact native coordinate partition of the ORIGINAL complementary top
tuple by actual inherited-end allocation. Output-carrier completeness is
deliberately not asserted by this equivalence. -/
def nativeComplementTopSplit (d : ℕ) : ComplementTopPhase d hp ≃ᵐ
    ((FreeOriginalComplementTop data wellFormed selection → PhasePoint d) ×
      (FixedOriginalComplementTop data wellFormed selection → PhasePoint d)) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ComplementTopLine hp => PhasePoint d)
    (OriginalComplementTopFree data wellFormed selection)

theorem nativeComplementTopSplit_apply (phases : ComplementTopPhase d hp) :
    nativeComplementTopSplit data wellFormed selection d phases =
      ((fun line => phases line.val), fun line => phases line.val) := rfl

theorem nativeComplementTopSplit_symm_free
    (free : FreeOriginalComplementTop data wellFormed selection → PhasePoint d)
    (fixed : FixedOriginalComplementTop data wellFormed selection → PhasePoint d)
    (line : FreeOriginalComplementTop data wellFormed selection) :
    (nativeComplementTopSplit data wellFormed selection d).symm (free, fixed) line.val =
      free line := by
  have readback := (nativeComplementTopSplit data wellFormed selection d).apply_symm_apply (free, fixed)
  rw [nativeComplementTopSplit_apply] at readback
  exact congrFun (congrArg Prod.fst readback) line

theorem nativeComplementTopSplit_symm_fixed
    (free : FreeOriginalComplementTop data wellFormed selection → PhasePoint d)
    (fixed : FixedOriginalComplementTop data wellFormed selection → PhasePoint d)
    (line : FixedOriginalComplementTop data wellFormed selection) :
    (nativeComplementTopSplit data wellFormed selection d).symm (free, fixed) line.val =
      fixed line := by
  have readback := (nativeComplementTopSplit data wellFormed selection d).apply_symm_apply (free, fixed)
  rw [nativeComplementTopSplit_apply] at readback
  exact congrFun (congrArg Prod.snd readback) line

private instance phaseVolume_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

/-- Scalar-one native-volume split, with both possibly empty original
coordinate blocks retained. No contact-conditioned marginal is used. -/
theorem measurePreserving_nativeComplementTopSplit (d : ℕ) :
    MeasurePreserving (nativeComplementTopSplit data wellFormed selection d)
      (volume : Measure (ComplementTopPhase d hp))
      ((volume : Measure (FreeOriginalComplementTop data wellFormed selection → PhasePoint d)).prod
        (volume : Measure (FixedOriginalComplementTop data wellFormed selection → PhasePoint d))) :=
  volume_preserving_piEquivPiSubtypeProd (fun _ : ComplementTopLine hp => PhasePoint d)
    (OriginalComplementTopFree data wellFormed selection)

/-- Arbitrary JOINT test: allocated-free native coordinates outside,
allocated-fixed native coordinates inside, retaining infinite values. -/
theorem lintegral_nativeComplementTopSplit
    {Q : ((FreeOriginalComplementTop data wellFormed selection → PhasePoint d) ×
      (FixedOriginalComplementTop data wellFormed selection → PhasePoint d)) → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ phases, Q (nativeComplementTopSplit data wellFormed selection d phases)
      ∂(volume : Measure (ComplementTopPhase d hp))) =
      ∫⁻ free, ∫⁻ fixed, Q (free, fixed)
        ∂(volume : Measure (FixedOriginalComplementTop data wellFormed selection → PhasePoint d))
        ∂(volume : Measure (FreeOriginalComplementTop data wellFormed selection → PhasePoint d)) := by
  letI : SigmaFinite (volume : Measure
      (FixedOriginalComplementTop data wellFormed selection → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  exact (measurePreserving_nativeComplementTopSplit data wellFormed selection d).lintegral_comp hQ
    |>.trans (lintegral_prod Q hQ.aemeasurable)

end
end Boltzmann.Molecule.TerminalCutTopCoordinates

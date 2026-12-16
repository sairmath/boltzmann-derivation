module

public import Boltzmann.Estimates.Proposition72LayeredCodeCompatibility
public import Boltzmann.HardSphere.Proposition72ActualMatchingOwnerRecovery
public import Boltzmann.Molecule.LayerOccurrenceQuotient

/-!
# Actual truncation code matches recover every original particle line

Common full cut-code coordinates and equality of the actual adjacent pair
graphs preserve the genuine same-line adjacent occurrence relation. The
existing interval-connectivity quotient and original lifespan coverage
then recover a bijection of ALL original raw lines, including empty lines.
No regular top clause or whole-line reconstruction premise is supplied.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10
open Classical Boltzmann.HardSphere
noncomputable section
namespace RealScaleTruncationFClauses

variable {scales : RealScaleSequence} {Gamma : ℕ}
variable {ell : PositiveCumulantLayerIndex scales.layers} {M N : LabeledMolecule}
variable (source : Proposition72LayeredCodeGeometry ell M)
variable (codes : PositiveCumulantLayerIndex ell.1 → Proposition72RealizedIncidenceCode)
variable (same : ∀ k, proposition72ActualCutIncidenceCode M (source.physicalLayer k) = (codes k).1)

/-- The existing actual presentation in one fixed common incidence fiber. -/
def codeFiber (k : PositiveCumulantLayerIndex ell.1) : Proposition72PresentationOfCode (codes k) :=
  ⟨proposition72ActualCutPresentation M (source.physicalLayer k), same k⟩

/-- Every actual adjacent pair, on the SAME two common code line carriers. -/
def codeMatchingGraph (previous current : PositiveCumulantLayerIndex ell.1)
    (adjacent : previous.1 + 1 = current.1) : Finset ((codes previous).Line × (codes current).Line) :=
  proposition72MatchingGraph
    (proposition72ActualAdjacentLayerMatching M.data (source.physicalLayer previous)
      (source.physicalLayer current) adjacent)
    ((codeFiber source) codes same previous).lines ((codeFiber source) codes same current).lines

/-- Complete common code-line occurrences decode to the original physical
occurrence carrier by existing fixed cut naming and the exact layer index. -/
def codeOccurrenceDecode : (Σ k, (codes k).Line) ≃ M.data.LayerOccurrence :=
  Equiv.sigmaCongr source.physicalLayerEquiv fun k =>
    ((codeFiber source) codes same k).lines.symm.trans
      (M.data.layerCutLineEquivIdentity (source.physicalLayer k)).symm

variable (target : Proposition72LayeredCodeGeometry ell N)
variable (sameTarget : ∀ k, proposition72ActualCutIncidenceCode N (target.physicalLayer k) = (codes k).1)
variable (graphs : ∀ (previous current : PositiveCumulantLayerIndex ell.1)
  (adjacent : previous.1 + 1 = current.1),
  (codeMatchingGraph source) codes same previous current adjacent =
    (codeMatchingGraph target) codes sameTarget previous current adjacent)

/-- Common code coordinates determine an actual bijection of occurrences. -/
def codeOccurrenceEquiv : M.data.LayerOccurrence ≃ N.data.LayerOccurrence :=
  ((codeOccurrenceDecode source) codes same).symm.trans ((codeOccurrenceDecode target) codes sameTarget)

include graphs in
/-- The existing actual matching graph proves the same original adjacent
step in BOTH sources; no matching square or owner relation is an input. -/
theorem codeOccurrenceDecode_step_iff (first second : Σ k, (codes k).Line) :
    M.data.AdjacentLayerOccurrenceStep ((codeOccurrenceDecode source) codes same first)
      ((codeOccurrenceDecode source) codes same second) ↔
    N.data.AdjacentLayerOccurrenceStep ((codeOccurrenceDecode target) codes sameTarget first)
      ((codeOccurrenceDecode target) codes sameTarget second) := by
  rcases first with ⟨previous, lower⟩
  rcases second with ⟨current, upper⟩
  change
    ((((M.data.layerCutLineEquivIdentity (source.physicalLayer previous)).symm
        (((codeFiber source) codes same previous).lines.symm lower)).1 =
      ((M.data.layerCutLineEquivIdentity (source.physicalLayer current)).symm
        (((codeFiber source) codes same current).lines.symm upper)).1) ∧ previous.1 + 1 = current.1) ↔
    ((((N.data.layerCutLineEquivIdentity (target.physicalLayer previous)).symm
        (((codeFiber target) codes sameTarget previous).lines.symm lower)).1 =
      ((N.data.layerCutLineEquivIdentity (target.physicalLayer current)).symm
        (((codeFiber target) codes sameTarget current).lines.symm upper)).1) ∧ previous.1 + 1 = current.1)
  by_cases adjacent : previous.1 + 1 = current.1
  · have owners := proposition72ActualMatchingGraphs_eq_owner_iff M N
      (source.physicalLayer previous) (source.physicalLayer current)
      (target.physicalLayer previous) (target.physicalLayer current) adjacent adjacent
      ((codeFiber source) codes same previous).lines ((codeFiber source) codes same current).lines
      ((codeFiber target) codes sameTarget previous).lines ((codeFiber target) codes sameTarget current).lines
      (graphs previous current adjacent)
      (((codeFiber source) codes same previous).lines.symm lower)
      (((codeFiber source) codes same current).lines.symm upper)
    have lowerCancel := congrArg (fun coordinate : (codes previous).Line =>
      ((N.data.layerCutLineEquivIdentity (target.physicalLayer previous)).symm
        (((codeFiber target) codes sameTarget previous).lines.symm coordinate)).1)
      (((codeFiber source) codes same previous).lines.apply_symm_apply lower)
    have upperCancel := congrArg (fun coordinate : (codes current).Line =>
      ((N.data.layerCutLineEquivIdentity (target.physicalLayer current)).symm
        (((codeFiber target) codes sameTarget current).lines.symm coordinate)).1)
      (((codeFiber source) codes same current).lines.apply_symm_apply upper)
    constructor
    · intro step
      exact ⟨lowerCancel.symm.trans ((owners.mp step.1).trans upperCancel), step.2⟩
    · intro step
      exact ⟨owners.mpr (lowerCancel.trans (step.1.trans upperCancel.symm)), step.2⟩
  · simp only [adjacent, and_false]

include graphs in
/-- The decoded occurrence bijection preserves exactly the actual generator. -/
theorem codeOccurrenceEquiv_step_iff (first second : M.data.LayerOccurrence) :
    M.data.AdjacentLayerOccurrenceStep first second ↔
      N.data.AdjacentLayerOccurrenceStep
        ((codeOccurrenceEquiv source) codes same target sameTarget first)
        ((codeOccurrenceEquiv source) codes same target sameTarget second) := by
  have result := (codeOccurrenceDecode_step_iff source) codes same target sameTarget graphs
    (((codeOccurrenceDecode source) codes same).symm first)
    (((codeOccurrenceDecode source) codes same).symm second)
  change M.data.AdjacentLayerOccurrenceStep first second ↔
    N.data.AdjacentLayerOccurrenceStep
      ((codeOccurrenceDecode target) codes sameTarget (((codeOccurrenceDecode source) codes same).symm first))
      ((codeOccurrenceDecode target) codes sameTarget (((codeOccurrenceDecode source) codes same).symm second))
  simpa only [Equiv.apply_symm_apply] using result

private theorem generatedMap {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (map : α → β) (preserves : ∀ a b, r a b → s (map a) (map b))
    {first second : α} (related : Relation.EqvGen r first second) :
    Relation.EqvGen s (map first) (map second) := by
  induction related with
  | rel first second step => exact Relation.EqvGen.rel _ _ (preserves first second step)
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ firstIH secondIH => exact Relation.EqvGen.trans _ _ _ firstIH secondIH

include graphs in
/-- Full generated occurrence equivalence follows from the proved genuine
adjacent relation, retaining every original intermediate occurrence. -/
theorem codeOccurrenceEquiv_generated_iff (first second : M.data.LayerOccurrence) :
    Relation.EqvGen M.data.AdjacentLayerOccurrenceStep first second ↔
      Relation.EqvGen N.data.AdjacentLayerOccurrenceStep
        ((codeOccurrenceEquiv source) codes same target sameTarget first)
        ((codeOccurrenceEquiv source) codes same target sameTarget second) := by
  let bridge := (codeOccurrenceEquiv source) codes same target sameTarget
  constructor
  · exact generatedMap bridge fun a b =>
      ((codeOccurrenceEquiv_step_iff source) codes same target sameTarget graphs a b).mp
  · intro related
    have reflects (a b : N.data.LayerOccurrence) (step : N.data.AdjacentLayerOccurrenceStep a b) :
        M.data.AdjacentLayerOccurrenceStep (bridge.symm a) (bridge.symm b) := by
      apply ((codeOccurrenceEquiv_step_iff source) codes same target sameTarget graphs _ _).mpr
      simpa only [bridge, Equiv.apply_symm_apply] using step
    have result := generatedMap bridge.symm reflects related
    simpa only [bridge, Equiv.symm_apply_apply] using result

/-- ALL original raw particle lines are recovered from actual cut-code and
matching equality through the EXISTING occurrence quotient, including empty
lines. The original source and target supply complete lifespan coverage. -/
def codeLineEquiv : M.data.incidence.Line ≃ N.data.incidence.Line :=
  (M.data.layerOccurrenceQuotientEquivLine source.lifespans).symm.trans
    ((Quotient.congr ((codeOccurrenceEquiv source) codes same target sameTarget)
      ((codeOccurrenceEquiv_generated_iff source) codes same target sameTarget graphs)).trans
      (N.data.layerOccurrenceQuotientEquivLine target.lifespans))

/-- At every common code occurrence the recovered global line is exactly
its actual original target owner, not a bijection chosen from cardinalities. -/
theorem codeLineEquiv_decode (coordinate : Σ k, (codes k).Line) :
    (codeLineEquiv source) codes same target sameTarget graphs
      ((codeOccurrenceDecode source) codes same coordinate).2.1 =
        ((codeOccurrenceDecode target) codes sameTarget coordinate).2.1 := by
  have represented : (M.data.layerOccurrenceQuotientEquivLine source.lifespans).symm
      ((codeOccurrenceDecode source) codes same coordinate).2.1 =
        M.data.layerOccurrenceMk ((codeOccurrenceDecode source) codes same coordinate) := by
    apply (M.data.layerOccurrenceQuotientEquivLine source.lifespans).injective
    rw [Equiv.apply_symm_apply]
    rfl
  change N.data.layerOccurrenceOwner
    ((Quotient.congr ((codeOccurrenceEquiv source) codes same target sameTarget)
      ((codeOccurrenceEquiv_generated_iff source) codes same target sameTarget graphs))
      ((M.data.layerOccurrenceQuotientEquivLine source.lifespans).symm _)) = _
  rw [represented]
  change ((codeOccurrenceDecode target) codes sameTarget
    (((codeOccurrenceDecode source) codes same).symm ((codeOccurrenceDecode source) codes same coordinate))).2.1 = _
  rw [Equiv.symm_apply_apply]

end RealScaleTruncationFClauses
end
end Boltzmann.Molecule.Section10

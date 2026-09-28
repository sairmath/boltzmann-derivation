import Boltzmann.Estimates.Proposition72RealTruncationFiniteLayers
import Boltzmann.HardSphere.Proposition72ActualMatchingOwnerRecovery
import Boltzmann.Molecule.LayerOccurrenceQuotient

/-!
# Actual truncation code matches recover every original particle line

Common full cut-code coordinates and equality of the actual adjacent pair
graphs preserve the genuine same-line adjacent occurrence relation. The
existing interval-connectivity quotient and original lifespan coverage
then recover a bijection of ALL original raw lines, including empty lines.
No regular top clause or whole-line reconstruction premise is supplied.
-/
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10
open Classical Boltzmann.HardSphere
noncomputable section
namespace RealScaleTruncationFClauses

variable {scales : RealScaleSequence} {Gamma : ℕ}
variable {ell : PositiveCumulantLayerIndex scales.layers} {M N : LabeledMolecule}
variable (source : RealScaleTruncationFClauses scales Gamma ell M)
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
    (source.codeFiber codes same previous).lines (source.codeFiber codes same current).lines

/-- Complete common code-line occurrences decode to the original physical
occurrence carrier by existing fixed cut naming and the exact layer index. -/
def codeOccurrenceDecode : (Σ k, (codes k).Line) ≃ M.data.LayerOccurrence :=
  Equiv.sigmaCongr source.physicalLayerEquiv fun k =>
    (source.codeFiber codes same k).lines.symm.trans
      (M.data.layerCutLineEquivIdentity (source.physicalLayer k)).symm

variable (target : RealScaleTruncationFClauses scales Gamma ell N)
variable (sameTarget : ∀ k, proposition72ActualCutIncidenceCode N (target.physicalLayer k) = (codes k).1)
variable (graphs : ∀ (previous current : PositiveCumulantLayerIndex ell.1)
  (adjacent : previous.1 + 1 = current.1),
  source.codeMatchingGraph codes same previous current adjacent =
    target.codeMatchingGraph codes sameTarget previous current adjacent)

/-- Common code coordinates determine an actual bijection of occurrences. -/
def codeOccurrenceEquiv : M.data.LayerOccurrence ≃ N.data.LayerOccurrence :=
  (source.codeOccurrenceDecode codes same).symm.trans (target.codeOccurrenceDecode codes sameTarget)

include graphs in
/-- The existing actual matching graph proves the same original adjacent
step in BOTH sources; no matching square or owner relation is an input. -/
theorem codeOccurrenceDecode_step_iff (first second : Σ k, (codes k).Line) :
    M.data.AdjacentLayerOccurrenceStep (source.codeOccurrenceDecode codes same first)
      (source.codeOccurrenceDecode codes same second) ↔
    N.data.AdjacentLayerOccurrenceStep (target.codeOccurrenceDecode codes sameTarget first)
      (target.codeOccurrenceDecode codes sameTarget second) := by
  rcases first with ⟨previous, lower⟩
  rcases second with ⟨current, upper⟩
  change
    ((((M.data.layerCutLineEquivIdentity (source.physicalLayer previous)).symm
        ((source.codeFiber codes same previous).lines.symm lower)).1 =
      ((M.data.layerCutLineEquivIdentity (source.physicalLayer current)).symm
        ((source.codeFiber codes same current).lines.symm upper)).1) ∧ previous.1 + 1 = current.1) ↔
    ((((N.data.layerCutLineEquivIdentity (target.physicalLayer previous)).symm
        ((target.codeFiber codes sameTarget previous).lines.symm lower)).1 =
      ((N.data.layerCutLineEquivIdentity (target.physicalLayer current)).symm
        ((target.codeFiber codes sameTarget current).lines.symm upper)).1) ∧ previous.1 + 1 = current.1)
  by_cases adjacent : previous.1 + 1 = current.1
  · have owners := proposition72ActualMatchingGraphs_eq_owner_iff M N
      (source.physicalLayer previous) (source.physicalLayer current)
      (target.physicalLayer previous) (target.physicalLayer current) adjacent adjacent
      (source.codeFiber codes same previous).lines (source.codeFiber codes same current).lines
      (target.codeFiber codes sameTarget previous).lines (target.codeFiber codes sameTarget current).lines
      (graphs previous current adjacent)
      ((source.codeFiber codes same previous).lines.symm lower)
      ((source.codeFiber codes same current).lines.symm upper)
    have lowerCancel := congrArg (fun coordinate : (codes previous).Line =>
      ((N.data.layerCutLineEquivIdentity (target.physicalLayer previous)).symm
        ((target.codeFiber codes sameTarget previous).lines.symm coordinate)).1)
      ((source.codeFiber codes same previous).lines.apply_symm_apply lower)
    have upperCancel := congrArg (fun coordinate : (codes current).Line =>
      ((N.data.layerCutLineEquivIdentity (target.physicalLayer current)).symm
        ((target.codeFiber codes sameTarget current).lines.symm coordinate)).1)
      ((source.codeFiber codes same current).lines.apply_symm_apply upper)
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
        (source.codeOccurrenceEquiv codes same target sameTarget first)
        (source.codeOccurrenceEquiv codes same target sameTarget second) := by
  have result := source.codeOccurrenceDecode_step_iff codes same target sameTarget graphs
    ((source.codeOccurrenceDecode codes same).symm first)
    ((source.codeOccurrenceDecode codes same).symm second)
  change M.data.AdjacentLayerOccurrenceStep first second ↔
    N.data.AdjacentLayerOccurrenceStep
      (target.codeOccurrenceDecode codes sameTarget ((source.codeOccurrenceDecode codes same).symm first))
      (target.codeOccurrenceDecode codes sameTarget ((source.codeOccurrenceDecode codes same).symm second))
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
        (source.codeOccurrenceEquiv codes same target sameTarget first)
        (source.codeOccurrenceEquiv codes same target sameTarget second) := by
  let bridge := source.codeOccurrenceEquiv codes same target sameTarget
  constructor
  · exact generatedMap bridge fun a b =>
      (source.codeOccurrenceEquiv_step_iff codes same target sameTarget graphs a b).mp
  · intro related
    have reflects (a b : N.data.LayerOccurrence) (step : N.data.AdjacentLayerOccurrenceStep a b) :
        M.data.AdjacentLayerOccurrenceStep (bridge.symm a) (bridge.symm b) := by
      apply (source.codeOccurrenceEquiv_step_iff codes same target sameTarget graphs _ _).mpr
      simpa only [bridge, Equiv.apply_symm_apply] using step
    have result := generatedMap bridge.symm reflects related
    simpa only [bridge, Equiv.symm_apply_apply] using result

/-- ALL original raw particle lines are recovered from actual cut-code and
matching equality through the EXISTING occurrence quotient, including empty
lines. The original source and target supply complete lifespan coverage. -/
def codeLineEquiv : M.data.incidence.Line ≃ N.data.incidence.Line :=
  (M.data.layerOccurrenceQuotientEquivLine source.lifespans).symm.trans
    ((Quotient.congr (source.codeOccurrenceEquiv codes same target sameTarget)
      (source.codeOccurrenceEquiv_generated_iff codes same target sameTarget graphs)).trans
      (N.data.layerOccurrenceQuotientEquivLine target.lifespans))

/-- At every common code occurrence the recovered global line is exactly
its actual original target owner, not a bijection chosen from cardinalities. -/
theorem codeLineEquiv_decode (coordinate : Σ k, (codes k).Line) :
    source.codeLineEquiv codes same target sameTarget graphs
      (source.codeOccurrenceDecode codes same coordinate).2.1 =
        (target.codeOccurrenceDecode codes sameTarget coordinate).2.1 := by
  have represented : (M.data.layerOccurrenceQuotientEquivLine source.lifespans).symm
      (source.codeOccurrenceDecode codes same coordinate).2.1 =
        M.data.layerOccurrenceMk (source.codeOccurrenceDecode codes same coordinate) := by
    apply (M.data.layerOccurrenceQuotientEquivLine source.lifespans).injective
    rw [Equiv.apply_symm_apply]
    rfl
  change N.data.layerOccurrenceOwner
    ((Quotient.congr (source.codeOccurrenceEquiv codes same target sameTarget)
      (source.codeOccurrenceEquiv_generated_iff codes same target sameTarget graphs))
      ((M.data.layerOccurrenceQuotientEquivLine source.lifespans).symm _)) = _
  rw [represented]
  change (target.codeOccurrenceDecode codes sameTarget
    ((source.codeOccurrenceDecode codes same).symm (source.codeOccurrenceDecode codes same coordinate))).2.1 = _
  rw [Equiv.symm_apply_apply]

end RealScaleTruncationFClauses
end
end Boltzmann.Molecule.Section10

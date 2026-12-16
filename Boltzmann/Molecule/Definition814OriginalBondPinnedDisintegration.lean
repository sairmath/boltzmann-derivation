module

public import Boltzmann.Molecule.Definition814EndpointVectorCopyChain
public import Boltzmann.Molecule.Definition814OverlapFactorCompatibility

/-!
# Exact disintegration of the original chain at any original bond

The root is an arbitrary literal original bond, including the LAST
high-to-low bond supplied by the singleton-lowest endpoint. Starting at
its actual index, two independently recursive residual chains run toward
the two ends of the original ordered bond list. The left recursion uses
the genuine reversed phase-difference Dirac. An explicit measurable reader
restores every original coordinate from those two ordered branches.

Each branch contains a root Dirac at the SAME supplied phase; there is
only ONE root integrated against original phase volume. Both recursive
fiber normalizations are proved exactly. Consequently the actual original
high-to-low chain has an exact root-volume disintegration at the chosen
bond. The joint test retains that same root reader and every original
bond coordinate, without factorization or loss of an endpoint output.

This is a vector-chain measure theorem, not a full contact, fixed-parameter
or global-cut operator identity. It never infers measure equality from
support equality and does not equate the lowest-C outgoing anchor with
the paper's external bottom phase. A chosen original bond requires a
nonempty carrier; no fictitious root is introduced for an empty segment.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment.OriginalBondPinnedDisintegration

open Classical MeasureTheory EndpointVectorCopyChain
open scoped ENNReal

noncomputable section

variable {M : RawIncidence} {d n : ℕ}

/-- One actual reversed residual factor appends the next earlier phase.
This is defined by the original reflected zero-Dirac, not its known value. -/
def pinnedReverseCopyStepMeasure {m : ℕ}
    (phases : Fin (m + 1) → PhasePoint d) :
    Measure (Fin (m + 1 + 1) → PhasePoint d) :=
  (definition814ReversedSerialResidualDirac (phases (Fin.last m))).map
    (fun child => Fin.snoc phases child)

/-- Exact reversed/forward residual normalization has already been proved
with the genuine original-volume-preserving reflection. -/
theorem pinnedReverseCopyStepMeasure_eq_forward {m : ℕ}
    (phases : Fin (m + 1) → PhasePoint d) :
    pinnedReverseCopyStepMeasure phases = definition814CopyChainStepMeasure phases := by
  unfold pinnedReverseCopyStepMeasure definition814CopyChainStepMeasure
  rw [definition814ReversedSerialResidualDirac_eq_serialResidualDirac]

/-- Successive reversed residual factors, retaining the full ordered prefix. -/
def pinnedReverseCopyFiber (d : ℕ) :
    (m : ℕ) → PhasePoint d → Measure (Fin (m + 1) → PhasePoint d)
  | 0, root => Measure.dirac (fun _ : Fin 1 => root)
  | m + 1, root => (pinnedReverseCopyFiber d m root).bind
      (pinnedReverseCopyStepMeasure (d := d) (m := m))

/-- Equality follows from the actual recursive residual factors, not a
comparison of their diagonal supports. -/
theorem pinnedReverseCopyFiber_eq_forward (m : ℕ) (root : PhasePoint d) :
    pinnedReverseCopyFiber d m root = definition814CopyChainFiber d m root := by
  induction m with
  | zero => rfl
  | succ m ih =>
      change (pinnedReverseCopyFiber d m root).bind pinnedReverseCopyStepMeasure =
        (definition814CopyChainFiber d m root).bind definition814CopyChainStepMeasure
      rw [ih]
      congr 1
      funext phases
      exact pinnedReverseCopyStepMeasure_eq_forward phases

/-- Both branch roots are parameters, never independent volume variables. -/
abbrev PinnedOrderedBranches (n : ℕ) (pivot : Fin (n + 1)) (d : ℕ) :=
  (Fin (pivot.val + 1) → PhasePoint d) ×
    (Fin (n - pivot.val + 1) → PhasePoint d)

/-- The actual ordered coordinate restored from the left branch decreases
from the pivot to zero; the right branch increases beyond the pivot. Its
redundant root coordinate is never used to create another original bond. -/
def pinnedOrderedReader (pivot : Fin (n + 1))
    (branches : PinnedOrderedBranches n pivot d) : Fin (n + 1) → PhasePoint d :=
  fun index => if before : index.val ≤ pivot.val then
    branches.1 ⟨pivot.val - index.val, by omega⟩
  else branches.2 ⟨index.val - pivot.val, by omega⟩

/-- Every original output coordinate is a genuine measurable branch reader. -/
theorem measurable_pinnedOrderedReader (pivot : Fin (n + 1)) :
    Measurable (pinnedOrderedReader (d := d) pivot) := by
  apply measurable_pi_iff.mpr
  intro index
  by_cases before : index.val ≤ pivot.val
  · simpa only [pinnedOrderedReader, dite_eq_left before, Function.comp_def] using
      ((measurable_pi_apply (⟨pivot.val - index.val, by omega⟩ : Fin (pivot.val + 1))).comp
        measurable_fst)
  · simpa only [pinnedOrderedReader, dite_eq_right before, Function.comp_def] using
      ((measurable_pi_apply
        (⟨index.val - pivot.val, by omega⟩ : Fin (n - pivot.val + 1))).comp measurable_snd)

/-- The original pivot reads the left root coordinate literally, before
any support or integration statement is invoked. -/
theorem pinnedOrderedReader_pivot (pivot : Fin (n + 1))
    (branches : PinnedOrderedBranches n pivot d) :
    pinnedOrderedReader pivot branches pivot = branches.1 0 := by
  simp only [pinnedOrderedReader, le_refl, dite_eq_left, Nat.sub_self]
  rfl

/-- The same original order is retained on the earlier half of the chain. -/
theorem pinnedOrderedReader_left (pivot : Fin (n + 1))
    (branches : PinnedOrderedBranches n pivot d) (index : Fin (pivot.val + 1)) :
    pinnedOrderedReader pivot branches ⟨pivot.val - index.val, by omega⟩ =
      branches.1 index := by
  rw [pinnedOrderedReader, dite_eq_left (Nat.sub_le _ _)]
  apply congrArg branches.1
  apply Fin.ext
  change pivot.val - (pivot.val - index.val) = index.val
  omega

/-- Each strictly later original coordinate comes from its actual forward
branch index; the unused duplicate root is not counted as another edge. -/
theorem pinnedOrderedReader_right (pivot : Fin (n + 1))
    (branches : PinnedOrderedBranches n pivot d)
    (index : Fin (n - pivot.val + 1)) (positive : 0 < index.val) :
    pinnedOrderedReader pivot branches ⟨pivot.val + index.val, by omega⟩ =
      branches.2 index := by
  rw [pinnedOrderedReader]
  dsimp only [Fin.val_mk]
  rw [dite_eq_right (by omega)]
  apply congrArg branches.2
  apply Fin.ext
  change pivot.val + index.val - pivot.val = index.val
  omega

/-- Reassemble the two genuine outward residual chains on the SAME
original bond carrier, using the original high-to-low coordinate bijection. -/
def pinnedOriginalBondReader (segment : M.OvSegment) (d n : ℕ)
    (lengthEq : (bondEdgesHighToLow segment).length = n + 1)
    (pivot : OriginalBond segment) :
    PinnedOrderedBranches n ((chainBondIndexEquiv segment n lengthEq).symm pivot) d →
      (OriginalBond segment → PhasePoint d) :=
  definition814ChainCoordinateReader (chainBondIndexEquiv segment n lengthEq) ∘
    pinnedOrderedReader ((chainBondIndexEquiv segment n lengthEq).symm pivot)

theorem measurable_pinnedOriginalBondReader (segment : M.OvSegment) (d n : ℕ)
    (lengthEq : (bondEdgesHighToLow segment).length = n + 1)
    (pivot : OriginalBond segment) :
    Measurable (pinnedOriginalBondReader segment d n lengthEq pivot) :=
  (measurable_definition814ChainCoordinateReader _).comp (measurable_pinnedOrderedReader _)

/-- The chosen original edge identity, not merely its position count, reads
the retained root coordinate in the restored original phase tuple. -/
theorem pinnedOriginalBondReader_pivot (segment : M.OvSegment) (d n : ℕ)
    (lengthEq : (bondEdgesHighToLow segment).length = n + 1)
    (pivot : OriginalBond segment)
    (branches : PinnedOrderedBranches n
      ((chainBondIndexEquiv segment n lengthEq).symm pivot) d) :
    pinnedOriginalBondReader segment d n lengthEq pivot branches pivot = branches.1 0 :=
  pinnedOrderedReader_pivot _ _

/-- The conditional measure is built from genuine residual fibers on
both sides of the chosen original bond. It is NOT defined as a Dirac or
as a disintegration of the measure that the subsequent theorem identifies. -/
def pinnedOriginalBondCopyFiber (segment : M.OvSegment) (d n : ℕ)
    (lengthEq : (bondEdgesHighToLow segment).length = n + 1)
    (pivot : OriginalBond segment) (root : PhasePoint d) :
    Measure (OriginalBond segment → PhasePoint d) :=
  let index := (chainBondIndexEquiv segment n lengthEq).symm pivot
  ((pinnedReverseCopyFiber d index.val root).prod
    (definition814CopyChainFiber d (n - index.val) root)).map
      (pinnedOriginalBondReader segment d n lengthEq pivot)

/-- Exact unit normalization of the independently constructed pinned
fiber, using both actual recursion theorems and the literal original reader. -/
theorem pinnedOriginalBondCopyFiber_eq_dirac (segment : M.OvSegment) (d n : ℕ)
    (lengthEq : (bondEdgesHighToLow segment).length = n + 1)
    (pivot : OriginalBond segment) (root : PhasePoint d) :
    pinnedOriginalBondCopyFiber segment d n lengthEq pivot root =
      Measure.dirac (fun _ : OriginalBond segment => root) := by
  unfold pinnedOriginalBondCopyFiber
  dsimp only
  rw [pinnedReverseCopyFiber_eq_forward, definition814CopyChainFiber_eq_dirac,
    definition814CopyChainFiber_eq_dirac, Measure.dirac_prod_dirac,
    Measure.map_dirac' (measurable_pinnedOriginalBondReader segment d n lengthEq pivot)]
  congr 1
  funext bond
  simp only [pinnedOriginalBondReader, Function.comp_apply,
    definition814ChainCoordinateReader, pinnedOrderedReader]
  split <;> rfl

/-- The constructed pinned fiber is measurably parameterized by its one root. -/
theorem measurable_pinnedOriginalBondCopyFiber (segment : M.OvSegment) (d n : ℕ)
    (lengthEq : (bondEdgesHighToLow segment).length = n + 1)
    (pivot : OriginalBond segment) :
    Measurable (pinnedOriginalBondCopyFiber segment d n lengthEq pivot) := by
  have equality : pinnedOriginalBondCopyFiber segment d n lengthEq pivot =
      fun root : PhasePoint d => Measure.dirac (fun _ : OriginalBond segment => root) :=
    funext (pinnedOriginalBondCopyFiber_eq_dirac segment d n lengthEq pivot)
  rw [equality]
  exact Measure.measurable_dirac.comp (measurable_pi_iff.mpr fun _ => measurable_id)

/-- Reading the actual chosen original bond recovers exactly its supplied
root Dirac, with no nonzero-mass or support-normalization assumption. -/
theorem pinnedOriginalBondCopyFiber_map_pivot (segment : M.OvSegment) (d n : ℕ)
    (lengthEq : (bondEdgesHighToLow segment).length = n + 1)
    (pivot : OriginalBond segment) (root : PhasePoint d) :
    (pinnedOriginalBondCopyFiber segment d n lengthEq pivot root).map
      (fun phases => phases pivot) = Measure.dirac root := by
  rw [pinnedOriginalBondCopyFiber_eq_dirac, Measure.map_dirac' (measurable_pi_apply pivot)]

/-- The actual original high-to-low chain disintegrates at ANY literal
original bond against precisely one original phase-space volume. -/
theorem originalChain_eq_bind_pinnedOriginalBondCopyFiber (segment : M.OvSegment) (d n : ℕ)
    (lengthEq : (bondEdgesHighToLow segment).length = n + 1)
    (pivot : OriginalBond segment) :
    definition814ChainMeasureOnCarrier (d := d) (chainBondIndexEquiv segment n lengthEq) =
      (volume : Measure (PhasePoint d)).bind
        (pinnedOriginalBondCopyFiber segment d n lengthEq pivot) := by
  rw [definition814ChainMeasureOnCarrier_eq_diagonal]
  have equality : pinnedOriginalBondCopyFiber segment d n lengthEq pivot =
      fun root : PhasePoint d => Measure.dirac (fun _ : OriginalBond segment => root) :=
    funext (pinnedOriginalBondCopyFiber_eq_dirac segment d n lengthEq pivot)
  rw [equality]
  exact (Measure.bind_dirac_eq_map _ (measurable_pi_iff.mpr fun _ => measurable_id)).symm

/-- An actual chosen bond itself supplies the positive-length source
fact through the existing original-coordinate theorem. No extra chain
length or nonempty-output premise is required of this consumer. -/
theorem exists_originalChain_pinned_disintegration (segment : M.OvSegment) (d : ℕ)
    (pivot : OriginalBond segment) :
    ∃ n : ℕ, ∃ lengthEq : (bondEdgesHighToLow segment).length = n + 1,
      definition814ChainMeasureOnCarrier (d := d) (chainBondIndexEquiv segment n lengthEq) =
        (volume : Measure (PhasePoint d)).bind
          (pinnedOriginalBondCopyFiber segment d n lengthEq pivot) := by
  obtain ⟨n, lengthEq, _⟩ := exists_chainBondIndexEquiv_of_nonempty segment
    ⟨pivot.val, pivot.property⟩
  exact ⟨n, lengthEq, originalChain_eq_bind_pinnedOriginalBondCopyFiber
    segment d n lengthEq pivot⟩

/-- The exact original root marginal is native phase volume. A chosen
original bond supplies nonemptiness; the empty carrier is never assigned
a spurious integrated root. -/
theorem originalChain_map_pivot (segment : M.OvSegment) (d n : ℕ)
    (lengthEq : (bondEdgesHighToLow segment).length = n + 1)
    (pivot : OriginalBond segment) :
    (definition814ChainMeasureOnCarrier (d := d)
      (chainBondIndexEquiv segment n lengthEq)).map (fun phases => phases pivot) =
        (volume : Measure (PhasePoint d)) := by
  have diagonalMeasurable :
      Measurable (fun root : PhasePoint d => fun _ : OriginalBond segment => root) :=
    measurable_pi_iff.mpr fun _ => measurable_id
  rw [definition814ChainMeasureOnCarrier_eq_diagonal,
    Measure.map_map (measurable_pi_apply pivot) diagonalMeasurable]
  exact Measure.map_id

/-- The SAME arbitrary measurable joint test retains the actual original
root coordinate and the complete original bond tuple on both sides. -/
theorem lintegral_originalChain_pinned_disintegration (segment : M.OvSegment) (d n : ℕ)
    (lengthEq : (bondEdgesHighToLow segment).length = n + 1)
    (pivot : OriginalBond segment)
    (Q : PhasePoint d → (OriginalBond segment → PhasePoint d) → ℝ≥0∞)
    (hQ : Measurable (Function.uncurry Q)) :
    (∫⁻ phases, Q (phases pivot) phases
      ∂definition814ChainMeasureOnCarrier (d := d) (chainBondIndexEquiv segment n lengthEq)) =
        ∫⁻ root : PhasePoint d, ∫⁻ phases, Q root phases
          ∂pinnedOriginalBondCopyFiber segment d n lengthEq pivot root := by
  have diagonalMeasurable :
      Measurable (fun root : PhasePoint d => fun _ : OriginalBond segment => root) :=
    measurable_pi_iff.mpr fun _ => measurable_id
  have testMeasurable : Measurable (fun phases => Q (phases pivot) phases) := by
    exact hQ.comp (f := fun phases => (phases pivot, phases))
      ((measurable_pi_apply pivot).prodMk measurable_id)
  rw [definition814ChainMeasureOnCarrier_eq_diagonal,
    lintegral_map testMeasurable diagonalMeasurable]
  apply lintegral_congr
  intro root
  rw [pinnedOriginalBondCopyFiber_eq_dirac, lintegral_dirac]

/-- The endpoint fiber previously constructed from a first-root chain
is exactly the new fiber pinned at the ACTUAL chosen original bond. -/
theorem pinnedOriginalBondCopyFiber_eq_endpoint (segment : M.OvSegment) (d n : ℕ)
    (lengthEq : (bondEdgesHighToLow segment).length = n + 1)
    (pivot : OriginalBond segment) (root : PhasePoint d) :
    pinnedOriginalBondCopyFiber segment d n lengthEq pivot root =
      endpointOriginalBondCopyFiber segment d n lengthEq root := by
  rw [pinnedOriginalBondCopyFiber_eq_dirac, endpointOriginalBondCopyFiber_eq_dirac]

/-- Couple both actual endpoint outputs to the chain pinned at any chosen
original bond. The other branch and the SAME joint test remain intact. -/
theorem lintegral_endpointVector_pinnedOriginalBondCopy (segment : M.OvSegment) (d n : ℕ)
    (lengthEq : (bondEdgesHighToLow segment).length = n + 1)
    (pivot : OriginalBond segment) (kind : AtomKind) (epsilon : ℝ)
    (input : ℝ × (PhasePoint d × PhasePoint d)) (slot : Fin 2)
    (Q : (PhasePoint d × PhasePoint d) → (OriginalBond segment → PhasePoint d) → ℝ≥0∞) :
    (∫⁻ outgoing, ∫⁻ phases, Q outgoing phases
      ∂pinnedOriginalBondCopyFiber segment d n lengthEq pivot
        (definition73PhasePairAtSlot outgoing slot)
      ∂definition73VectorDiracKernel kind epsilon input) =
      Q (definition73SerialOutput kind epsilon input)
        (fun _ => definition73PhasePairAtSlot (definition73SerialOutput kind epsilon input) slot) := by
  simp_rw [pinnedOriginalBondCopyFiber_eq_endpoint]
  exact lintegral_endpointVector_originalBondCopy segment d n lengthEq kind epsilon input slot Q

end
end Boltzmann.Molecule.RawIncidence.OvSegment.OriginalBondPinnedDisintegration

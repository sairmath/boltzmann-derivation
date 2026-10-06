module

public import Boltzmann.Molecule.Definition818TerminalPeelingIntegral
public import Boltzmann.Molecule.Definition73FullRetainedTopSource
public import Boltzmann.Molecule.Definition818RegularIntegralSplitting
public import Boltzmann.HardSphere.Definition57InitialLiteralRegularIntegrability

/-!
# Existing full-source integrals after actual successive terminal cuts

Locked arXiv:2408.07818v3, printed pages 70--75, especially Definition 8.9,
Remark 8.17 and the induction in Proposition 8.18. The independent recursive
operator cuts the actual final atom free and continues on its actual fixed
remainder, retaining the same observable and dependent boundary at each step.
The existing ORIGINAL full-real regular functional equals this operator at
every fuel. The actual finite support partition and genuine initial literal
input retain their original normalization and total bound.

Only the ORIGINAL source is full. Actual intermediate remainders are not
assumed full. The all-C, top-only native regular route does not prove an
arbitrary selected-set cut, unrestricted Delta, a physical-event identity
or the whole of Proposition 8.18. A chosen fuel is not called exhausted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.FullTerminalPeelingIntegral

open Classical MeasureTheory
open RetainedFixedTopDisintegration FullRetainedTopSource TerminalPeelingIntegral
open scoped ENNReal

noncomputable section

private theorem full_fixedAreTop {M : RawIncidence} (hfull : M.IsFull)
    (edge : M.Edge) (fixed : edge ∈ M.fixedEndEdges) : M.IsTopEnd edge := by
  exact False.elim (((M.isFull_iff_no_fixedEnd).mp hfull edge)
    ((M.mem_fixedEndEdges edge).mp fixed))

variable {d : ℕ} {ι : Type*}
variable (fuel : ℕ) (data : MoleculeData) (wellFormed : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
  (hfull : data.incidence.IsFull)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)

local notation "M" => data.incidence

/-- The EXISTING original full regular functional equals the independent
actual recursive cut operator; no intermediate fullness is required. -/
theorem fullRegularAssociatedLIntegral_eq_terminalPeeling
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (fixed : FixedTopPhase d M)
    {Q : Definition73RealAssociatedVariables d M → ℝ≥0∞} (hQ : Measurable Q) :
    schedule.definition73FullRegularAssociatedLIntegral hfull wellFormed.linePathWellFormed
      presentations epsilon Q =
    terminalPeelingIntegral fuel data wellFormed schedule allC (full_fixedAreTop hfull)
      presentations epsilon fixed Q := by
  unfold RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
  rw [lintegral_fullRegularAssociatedMeasure_eq_retainedFixedTop
    schedule hfull wellFormed.linePathWellFormed presentations hd hepsilon fixed hQ]
  exact (terminalPeelingIntegral_eq_normalized fuel data wellFormed schedule allC
    (full_fixedAreTop hfull) presentations hepsilon fixed hQ).symm

/-- The SAME indicator branches retain the genuine recursive native laws,
all signed clocks and exact epsilon factors, including infinite values. -/
theorem fullRegularAssociatedLIntegral_eq_sum_terminalPeeling
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (fixed : FixedTopPhase d M)
    (pieces : Finset ι)
    (cells : ι → Set (Definition73RealAssociatedVariables d M))
    (hmeasurable : ∀ j ∈ pieces, MeasurableSet (cells j))
    (hdisjoint : (pieces : Set ι).PairwiseDisjoint cells)
    {Q : Definition73RealAssociatedVariables d M → ℝ≥0∞} (hQ : Measurable Q)
    (hcover : Function.support Q ⊆ ⋃ j ∈ pieces, cells j) :
    schedule.definition73FullRegularAssociatedLIntegral hfull wellFormed.linePathWellFormed
      presentations epsilon Q =
      ∑ j ∈ pieces,
        terminalPeelingIntegral fuel data wellFormed schedule allC (full_fixedAreTop hfull)
          presentations epsilon fixed ((cells j).indicator Q) := by
  refine (schedule.definition73FullRegularAssociatedLIntegral_eq_sum_indicator
    hfull wellFormed.linePathWellFormed presentations epsilon pieces cells
      hmeasurable hdisjoint hQ hcover).trans ?_
  apply Finset.sum_congr rfl
  intro j hj
  exact fullRegularAssociatedLIntegral_eq_terminalPeeling fuel data wellFormed schedule
    allC hfull presentations hd hepsilon fixed (hQ.indicator (hmeasurable j hj))

variable (lowest : 1 ≤ data.layers.bounds.ellLo)
  (labels : NormalizedLineLabeling data.incidence)
  (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
  {epsilon : ℝ}
  (initialLinks : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)

local notation "literalQ" => definition73RealTimeZeroExtension
  (definition73FullLiteralEquation78Input hfull lowest labels tau fA initialLinks)

/-- Genuine normalized initial data bound the TOTAL actual recursive
subcase integrals, without any input source/branch integrability premise. -/
theorem terminalPeeling_literal_subcase_sum_le_of_initial
    (hd : 0 < d) (hepsilon : 0 < epsilon) (small : epsilon ≤ 1)
    (fixed : FixedTopPhase d M)
    (pieces : Finset ι)
    (cells : ι → Set (Definition73RealAssociatedVariables d M))
    (hmeasurable : ∀ j ∈ pieces, MeasurableSet (cells j))
    (hdisjoint : (pieces : Set ι).PairwiseDisjoint cells)
    (hcover : Function.support literalQ ⊆ ⋃ j ∈ pieces, cells j)
    (f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (initial : ∀ z, fA 0 z = (f0 z).toReal)
    (bottomTime : ∀ edge : data.incidence.BottomEnd,
      definition73BottomEndStartTime lowest tau edge = 0) :
    (∑ j ∈ pieces,
      terminalPeelingIntegral fuel data wellFormed schedule allC (full_fixedAreTop hfull)
        presentations epsilon fixed
          ((cells j).indicator (fun input => ENNReal.ofReal (literalQ input)))) ≤
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) := by
  have sourceFacts :=
    schedule.definition73FullRegularAssociatedIntegral_initial_integrable_and_le
      hfull lowest labels tau fA initialLinks presentations f0 initial bottomTime hepsilon small
  have nonnegative (input : Definition73RealAssociatedVariables d M) :
      0 ≤ literalQ input := by
    rw [definition73RealTimeZeroExtension_literalEquation78_eq_bottomWeight]
    split_ifs
    · exact definition73LiteralEquation78BottomWeight_nonneg
        lowest labels tau fA initialLinks hepsilon _
    · exact le_rfl
  have measurableQ := ENNReal.measurable_ofReal.comp
    (measurable_definition73RealTimeZeroExtension
      (measurable_definition73FullLiteralEquation78Input hfull lowest labels tau fA initialLinks))
  have cover : Function.support (fun input => ENNReal.ofReal (literalQ input)) ⊆
      ⋃ j ∈ pieces, cells j := by
    intro input nonzero
    apply hcover
    change literalQ input ≠ 0
    intro zero
    exact nonzero (by simp only [zero, ENNReal.ofReal_zero])
  have formula := fullRegularAssociatedLIntegral_eq_sum_terminalPeeling
    fuel data wellFormed schedule allC hfull presentations hd hepsilon fixed
      pieces cells hmeasurable hdisjoint measurableQ cover
  have realLower := schedule.ofReal_definition73FullRegularAssociatedIntegral
    hfull wellFormed.linePathWellFormed presentations hepsilon sourceFacts.1
      (Filter.Eventually.of_forall nonnegative)
  exact formula.symm.trans_le (realLower.symm.trans_le
    (ENNReal.ofReal_le_ofReal sourceFacts.2))

end

end Boltzmann.Molecule.FullTerminalPeelingIntegral

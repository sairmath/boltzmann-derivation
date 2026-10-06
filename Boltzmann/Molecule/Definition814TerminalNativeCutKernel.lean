module

public import Boltzmann.Molecule.Definition814TerminalFreeFixedBoundary
public import Boltzmann.Molecule.Definition814TerminalFixedLineEmbedding
public import Mathlib.Probability.Kernel.Composition.CompProd

/-!
# Independent native free-outer and fixed-inner terminal cut kernel

Each output uses its OWN retained-fixed-top kernel, with its own native
complementary-top volume and actual backward raw law. The free input is
the inherited restriction of the original supplied fixed tuple. The fixed
input retains that SAME tuple and reads new copies from the actual free
raw state. The two output laws are not defined as original-source images.

Both input kernels are genuinely s-finite before using the composition
product's integral formula. No Markov, positive-mass or finiteness premise
is introduced. Arbitrary joint nonnegative tests retain both full raw
states, original signed clocks and the supplied fixed parameter. Empty
coordinate carriers and zero or infinite masses are not normalized away.

This construction does not assert equality with the original source law,
the associated epsilon scaling, or the full Proposition 8.14.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TerminalNativeCutKernel

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open RetainedFixedTopDisintegration TerminalCutTopCoordinates
open TerminalCutSchedule TerminalFreeLineEmbedding TerminalFixedLineEmbedding
open TerminalFreeFixedBoundary
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- Abstract product composition avoids unfolding any actual incidence
carrier while proving joint parameter/state measurability. -/
private theorem measurable_parameter_read
    {P A S B : Type*} [MeasurableSpace P] [MeasurableSpace A]
    [MeasurableSpace S] [MeasurableSpace B]
    (read : P × A → B) (hread : Measurable read)
    (state : S → A) (hstate : Measurable state) :
    Measurable (fun pair : P × S => read (pair.1, state pair.2)) :=
  hread.comp (measurable_fst.prodMk (hstate.comp measurable_snd))

variable {d : ℕ}
variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)

local notation "chosen" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wellFormed chosen true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wellFormed chosen false)
local notation "freePath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed data wellFormed chosen true)
local notation "fixedPath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed data wellFormed chosen false)
local notation "freeSchedule" => terminalOutputSchedule data wellFormed schedule last true
local notation "fixedSchedule" => terminalOutputSchedule data wellFormed schedule last false
local notation "P" => FixedTopPhase d data.incidence
local notation "SF" => Definition73AllEdgeRealAssociatedVariables d (Free)
local notation "SR" => Definition73AllEdgeRealAssociatedVariables d (Fixed)

/-- The actual copied boundary reader is JOINTLY measurable in the
original fixed tuple and the entire free raw state. -/
theorem measurable_terminalFixedNativeInput
    (fixedAreTop : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge) :
    Measurable (fun pair : P × SF =>
      outputFixedTopFromFreeState data wellFormed chosen false fixedAreTop pair.1 pair.2) := by
  exact measurable_parameter_read
    (fun pair : P × Definition73StarPhaseConfiguration d (Free) =>
      outputFixedTopFromFree data wellFormed chosen false fixedAreTop pair.1 pair.2)
    (measurable_outputFixedTopFromFree data wellFormed chosen false fixedAreTop)
    (fun state : SF => definition73RestrictStarPhase d (Free) state.1)
    ((measurable_definition73RestrictStarPhase d (Free)).comp measurable_fst)

variable (hlast : last.val + 1 = data.incidence.atomCount)
  (fixedAreTop : ∀ edge : data.incidence.Edge,
    edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)

/-- The actual free output's OWN native kernel at the inherited original
fixed input, independent of any original source measure. -/
def terminalFreeNativeKernel (epsilon : ℝ) : Kernel P SF :=
  (retainedFixedTopKernel freeSchedule freePath
    (terminalFreePresentations data wellFormed schedule last presentations) epsilon).comap
      (terminalFreeFixedTop data wellFormed schedule last hlast)
      (measurable_terminalFreeFixedTop data wellFormed schedule last hlast d)

/-- The actual fixed output's OWN native kernel, supplied the SAME
original fixed tuple and the exact copied phases of the actual free state. -/
def terminalFixedNativeKernel (epsilon : ℝ) : Kernel (P × SF) SR :=
  (retainedFixedTopKernel fixedSchedule fixedPath
    (terminalFixedPresentations data wellFormed schedule last presentations) epsilon).comap
      (fun pair => outputFixedTopFromFreeState data wellFormed chosen false fixedAreTop
        pair.1 pair.2)
      (measurable_terminalFixedNativeInput data wellFormed schedule last fixedAreTop)

theorem isSFiniteKernel_terminalFreeNativeKernel (epsilon : ℝ) :
    IsSFiniteKernel (terminalFreeNativeKernel (d := d)
      data wellFormed schedule last hlast presentations epsilon) := by
  letI := isSFiniteKernel_retainedFixedTopKernel (d := d) freeSchedule freePath
    (terminalFreePresentations data wellFormed schedule last presentations) epsilon
  unfold terminalFreeNativeKernel
  infer_instance

theorem isSFiniteKernel_terminalFixedNativeKernel (epsilon : ℝ) :
    IsSFiniteKernel (terminalFixedNativeKernel (d := d)
      data wellFormed schedule last fixedAreTop presentations epsilon) := by
  letI := isSFiniteKernel_retainedFixedTopKernel (d := d) fixedSchedule fixedPath
    (terminalFixedPresentations data wellFormed schedule last presentations) epsilon
  unfold terminalFixedNativeKernel
  infer_instance

/-- Free-outer/fixed-inner composition of two independently constructed
actual output laws. No original-source map occurs in this definition. -/
def terminalNativeCutKernel (epsilon : ℝ) : Kernel P (SF × SR) :=
  terminalFreeNativeKernel data wellFormed schedule last hlast presentations epsilon ⊗ₖ
    terminalFixedNativeKernel data wellFormed schedule last fixedAreTop presentations epsilon

/-- The two INPUT kernels have their proved s-finiteness, not merely the
unconditional instance of the composition-product's possible junk value. -/
theorem isSFiniteKernel_terminalNativeCutKernel (epsilon : ℝ) :
    IsSFiniteKernel (terminalNativeCutKernel (d := d)
      data wellFormed schedule last hlast fixedAreTop presentations epsilon) := by
  letI := isSFiniteKernel_terminalFreeNativeKernel (d := d)
    data wellFormed schedule last hlast presentations epsilon
  letI := isSFiniteKernel_terminalFixedNativeKernel (d := d)
    data wellFormed schedule last fixedAreTop presentations epsilon
  unfold terminalNativeCutKernel
  infer_instance

/-- Arbitrary joint nonnegative tests of the two ENTIRE actual raw
states have the native iterated formula at EVERY supplied original tuple. -/
theorem lintegral_terminalNativeCutKernel (epsilon : ℝ) (fixed : P)
    {Q : SF × SR → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ pair, Q pair ∂terminalNativeCutKernel data wellFormed schedule last hlast
      fixedAreTop presentations epsilon fixed) =
      ∫⁻ free, ∫⁻ remainder, Q (free, remainder)
        ∂retainedFixedTopKernel fixedSchedule fixedPath
          (terminalFixedPresentations data wellFormed schedule last presentations) epsilon
          (outputFixedTopFromFreeState data wellFormed chosen false fixedAreTop fixed free)
        ∂retainedFixedTopKernel freeSchedule freePath
          (terminalFreePresentations data wellFormed schedule last presentations) epsilon
          (terminalFreeFixedTop data wellFormed schedule last hlast fixed) := by
  letI := isSFiniteKernel_terminalFreeNativeKernel (d := d)
    data wellFormed schedule last hlast presentations epsilon
  letI := isSFiniteKernel_terminalFixedNativeKernel (d := d)
    data wellFormed schedule last fixedAreTop presentations epsilon
  exact Kernel.lintegral_compProd
    (terminalFreeNativeKernel data wellFormed schedule last hlast presentations epsilon)
    (terminalFixedNativeKernel data wellFormed schedule last fixedAreTop presentations epsilon)
    fixed hQ

/-- The original supplied tuple stays in the SAME arbitrary joint test;
neither a product-test factorization nor an integrability premise is used. -/
theorem lintegral_terminalNativeCutKernel_retained_test (epsilon : ℝ) (fixed : P)
    {Q : P × (SF × SR) → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ pair, Q (fixed, pair) ∂terminalNativeCutKernel data wellFormed schedule last hlast
      fixedAreTop presentations epsilon fixed) =
      ∫⁻ free, ∫⁻ remainder, Q (fixed, (free, remainder))
        ∂retainedFixedTopKernel fixedSchedule fixedPath
          (terminalFixedPresentations data wellFormed schedule last presentations) epsilon
          (outputFixedTopFromFreeState data wellFormed chosen false fixedAreTop fixed free)
        ∂retainedFixedTopKernel freeSchedule freePath
          (terminalFreePresentations data wellFormed schedule last presentations) epsilon
          (terminalFreeFixedTop data wellFormed schedule last hlast fixed) := by
  exact lintegral_terminalNativeCutKernel data wellFormed schedule last hlast fixedAreTop
    presentations epsilon fixed (hQ.comp (measurable_const.prodMk measurable_id))

/-- The arbitrary retained-parameter integral is a measurable function
of the supplied original tuple, also when its value is infinite. -/
theorem measurable_lintegral_terminalNativeCutKernel (epsilon : ℝ)
    {Q : P × (SF × SR) → ℝ≥0∞} (hQ : Measurable Q) :
    Measurable (fun fixed : P =>
      ∫⁻ pair, Q (fixed, pair) ∂terminalNativeCutKernel data wellFormed schedule last hlast
        fixedAreTop presentations epsilon fixed) := by
  letI := isSFiniteKernel_terminalNativeCutKernel (d := d)
    data wellFormed schedule last hlast fixedAreTop presentations epsilon
  exact hQ.lintegral_kernel_prod_right'

end

end Boltzmann.Molecule.TerminalNativeCutKernel

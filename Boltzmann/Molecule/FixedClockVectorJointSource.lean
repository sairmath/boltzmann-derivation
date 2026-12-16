module

public import Boltzmann.Molecule.FixedClockVectorExecution
public import Boltzmann.Molecule.Definition73RawBottomBoundaryKernel
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Original bottom phases and signed clocks for the finite vector-only source


The finite shared-edge execution is jointly measurable in ALL original
signed atom clocks and its initial raw state. Applying it to the existing
bottom seed therefore defines a genuine image of ordinary bottom-phase
volume times ordinary real-clock volume. Every literal bottom end remains,
including isolated empty lines; zero atoms and zero dimension are allowed.

The lower-integral identity evaluates the SAME original test at that actual
execution and then integrates the original bottom phases and signed clocks.
It introduces no radial factor, flux, epsilon scaling, chronological cutoff,
or arbitrary fixed-top conditioning. This vector-only image is not identified
with the full paper Delta distribution or the physical Q operator.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.FixedClockVectorJointSource

open Classical MeasureTheory FixedClockVectorAtomKernel FixedClockVectorExecution
open scoped ENNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The original signed clock tuple and initial state vary jointly through
the literal finite execution; the empty list is the second projection. -/
theorem measurable_vectorForwardState_clock_state
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (atoms : List M.Atom) :
    Measurable (fun input : Definition73RealAtomTimes M ×
        Definition73AllEdgeRealAssociatedVariables d M =>
      vectorForwardState presentations epsilon input.1 atoms input.2) := by
  induction atoms using List.reverseRecOn with
  | nil => exact measurable_snd
  | append_singleton atoms atom ih =>
      change Measurable (fun input : Definition73RealAtomTimes M ×
          Definition73AllEdgeRealAssociatedVariables d M =>
        (atoms ++ [atom]).foldl
          (fun state next => fixedClockVectorUpdate presentations epsilon input.1 next state)
          input.2)
      simp only [List.foldl_append, List.foldl]
      have joined : Measurable (fun input : Definition73RealAtomTimes M ×
          Definition73AllEdgeRealAssociatedVariables d M =>
          (input.1, vectorForwardState presentations epsilon input.1 atoms input.2)) :=
        measurable_fst.prodMk ih
      have composed := (measurable_fixedClockVectorUpdate_clock_state (d := d)
        presentations epsilon atom).comp joined
      simpa only [Function.comp_def, vectorForwardState] using composed

/-- Execute the actual atom schedule from the literal bottom-phase seed at
the supplied original real clocks. No path or support premise is needed. -/
def vectorBottomClockState
    (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (input : Definition73BottomEndPhaseConfiguration d M × Definition73RealAtomTimes M) :
    Definition73AllEdgeRealAssociatedVariables d M :=
  vectorForwardState presentations epsilon input.2 (List.ofFn schedule.atomAt)
    (definition73BottomSeed input.1)

theorem measurable_vectorBottomClockState
    (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    Measurable (vectorBottomClockState (d := d) schedule presentations epsilon) := by
  unfold vectorBottomClockState
  have seeded : Measurable (fun input :
      Definition73BottomEndPhaseConfiguration d M × Definition73RealAtomTimes M =>
      (input.2, definition73BottomSeed input.1)) :=
    measurable_snd.prodMk
      ((measurable_definition73BottomSeed (d := d) (M := M)).comp measurable_fst)
  have composed := (measurable_vectorForwardState_clock_state (d := d) presentations epsilon
    (List.ofFn schedule.atomAt)).comp seeded
  simpa only [Function.comp_def] using composed

/-- The vector-only joint source is the actual image of ALL original bottom
phases and ALL original signed clocks under their finite shared-edge update. -/
def vectorJointSource
    (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    Measure (Definition73AllEdgeRealAssociatedVariables d M) :=
  ((volume : Measure (Definition73BottomEndPhaseConfiguration d M)).prod
    (volume : Measure (Definition73RealAtomTimes M))).map
      (vectorBottomClockState schedule presentations epsilon)

/-- Exact integration of a measurable nonnegative original test against the
joint vector source, with no finiteness or integrability premise on the test. -/
theorem lintegral_vectorJointSource
    (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    {Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂vectorJointSource schedule presentations epsilon) =
      ∫⁻ bottom : Definition73BottomEndPhaseConfiguration d M,
        ∫⁻ times : Definition73RealAtomTimes M,
          Q (vectorForwardState presentations epsilon times (List.ofFn schedule.atomAt)
            (definition73BottomSeed bottom))
          ∂(volume : Measure (Definition73RealAtomTimes M))
        ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
  letI : SigmaFinite (volume : Measure (Definition73RealAtomTimes M)) := by
    rw [MeasureTheory.volume_pi]
    exact Measure.pi.sigmaFinite _
  rw [vectorJointSource,
    lintegral_map hQ (measurable_vectorBottomClockState schedule presentations epsilon)]
  exact lintegral_prod
    (μ := (volume : Measure (Definition73BottomEndPhaseConfiguration d M)))
    (ν := (volume : Measure (Definition73RealAtomTimes M))) _
    (hQ.comp (measurable_vectorBottomClockState schedule presentations epsilon)).aemeasurable

end

end Boltzmann.Molecule.FixedClockVectorJointSource

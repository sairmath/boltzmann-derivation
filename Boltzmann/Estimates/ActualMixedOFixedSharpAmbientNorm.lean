module

public import Boltzmann.Molecule.ActualOneAtomMixedOFixedEvaluation
public import Boltzmann.Molecule.OriginalSharpRawAmbientNorm

/-!
# The original mixed-fixed O output is bounded by the sharp test's own norm


Locked Definition7.3/Remark7.4, printed64--65, Definition8.11(1), printed71,
and Proposition9.1(1)/Proposition9.3, printed75--82. The fixed carrier is
the original TOP0/BOTTOM1 carrier, and the explicit kernel is the original
raw atom kernel comapped by C1571's scalar-one mixed chart. C1573 supplies
its actual scheduled joint disintegration and coefficient-one evaluation.

Here the SAME original continuous compact test is cut by its original
strict-time domain. Its own raw ambient essential norm bounds this sharp
test at every point, so the exact mixed-fiber evaluation applies even when
that norm is zero. No ambient AE bound is restricted to a singular source.
The output is measurable and has the coefficient-one native ALL-fixed
essential bound; source integrability is derived separately at every fixed
tuple. All dimensions and real epsilon values are retained.

The explicit original bottom shape remains a premise. No isolated empty
component is discarded, and no full-molecule reduction, independent
conditional uniqueness, physical Delta identification, source-finiteness,
support, trace or profile-convergence premise is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMixedOFixedSharpAmbientNorm

open Classical MeasureTheory
open scoped ENNReal

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

/-- On the actual original mixed TOP0/BOTTOM1 O fiber, the normalized
sharp-time output has coefficient one against the SAME sharp test's own
raw ambient norm, with every-fixed integrability and pointwise control. -/
theorem measurable_output_and_ambient_norm_le
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (hO : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .O)
    (layers : LayerData M) (tau : PositiveLayerWidth) (epsilon : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q) :
    let rawAmbient := (volume : Measure (Definition73AllEdgePhaseConfiguration d M)).prod
      (volume : Measure (Definition73RealAtomTimes M))
    let sharpQ := {state : Definition73AllEdgeRealAssociatedVariables d M |
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau}.indicator Q
    let source := ActualOneAtomMixedOFixedEvaluation.mixedFixedKernel (d := d)
      schedule hpath presentations one bottom_shape fixed_shape epsilon
    let output := fun fixed : Definition73FixedPhaseConfiguration d M =>
      definition73AssociatedEpsilonFactor d M epsilon * ∫ state, sharpQ state ∂source fixed
    MemLp sharpQ ∞ rawAmbient ∧ Measurable output ∧
      (∀ fixed : Definition73FixedPhaseConfiguration d M,
        Integrable sharpQ (source fixed) ∧ |output fixed| ≤ lpNorm sharpQ ∞ rawAmbient) ∧
      eLpNorm output ∞ (volume : Measure (Definition73FixedPhaseConfiguration d M)) ≤
        eLpNorm sharpQ ∞ rawAmbient := by
  let rawAmbient := (volume : Measure (Definition73AllEdgePhaseConfiguration d M)).prod
    (volume : Measure (Definition73RealAtomTimes M))
  let sharpQ := {state : Definition73AllEdgeRealAssociatedVariables d M |
    state.2 ∈ definition73RealAssociatedTimeDomain layers tau}.indicator Q
  have ambientFacts : MemLp sharpQ ∞ rawAmbient ∧
      ∀ state, |sharpQ state| ≤ lpNorm sharpQ ∞ rawAmbient := by
    convert OriginalSharpRawAmbientNorm.memLp_and_pointwise_bound
      d M layers tau Q continuousQ compactQ using 1 <;> congr!
  have measurableTime : MeasurableSet
      {state : Definition73AllEdgeRealAssociatedVariables d M |
        state.2 ∈ definition73RealAssociatedTimeDomain layers tau} :=
    (measurableSet_definition73RealAssociatedTimeDomain layers tau).preimage measurable_snd
  have measurableSharp : Measurable sharpQ := continuousQ.measurable.indicator measurableTime
  have estimate := ActualOneAtomMixedOFixedEvaluation.measurable_output_and_native_norm_le
    schedule hpath presentations one bottom_shape fixed_shape hO epsilon
      sharpQ measurableSharp (lpNorm sharpQ ∞ rawAmbient) ambientFacts.2
  refine ⟨ambientFacts.1, estimate.1, estimate.2.1, ?_⟩
  calc
    _ ≤ ENNReal.ofReal (lpNorm sharpQ ∞ rawAmbient) := estimate.2.2
    _ = eLpNorm sharpQ ∞ rawAmbient := ofReal_lpNorm ambientFacts.1

end

end Boltzmann.Molecule.ActualMixedOFixedSharpAmbientNorm

module

public import Boltzmann.HardSphere.Section5NativePaperHistoryKernel
public import Boltzmann.HardSphere.Definition514MarkedInputIntegrable

/-!
# Original marked paper kernels with history variables

The exact original marked representative supplies its own cluster caps and
O-atom indexing. The existing equation-(5.42) input and the SAME native
chronological paper operator are used throughout. Joint input and output
L1 and the AE history-integral interchange are derived from the original
one-particle and joint prior L1, without a conditional-integral oracle.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Definition317ActualGeometricDynamics
open scoped NNReal BigOperators
noncomputable section

variable {R : Type*} [MeasureSpace R] [SigmaFinite (volume : Measure R)]
  {d N ell : ℕ} {parameters : Definition57Parameters} {Q : Finset ℕ}
  (marked : Definition514MarkedExactFAtRoot parameters ell Q)
  (deleted : AllODeletedCMolecule marked.molecule.1.data)
  (bounds : ∀ line, marked.molecule.1.labels line ∈ Finset.Icc 1 N)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (capPositive : 1 ≤ parameters.Lambda) (tau : PositiveLayerWidth)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
  (fA : PhasePoint d → ℝ) (factorL1 : Integrable fA)
  (prior : Definition514MarkedLabelConfiguration d marked × R → ℝ) (priorL1 : Integrable prior)

private abbrev originalIndex := definition57ExactPaperOAtomIndexing_of_forest
  (definition514MarkedOneLayerMolecule marked) marked.molecule.2.1.2.2.2.2.2

include capPositive f0 finite factorL1 priorL1

/-- Joint L1 for the actual native paper operator on the literal original
marked source input. Exact regular qualification supplies its own caps and
O-indexing; the full prior/history density remains coupled. -/
theorem integrable_markedPaperHistoryKernel :
    Integrable (fun output : Configuration d marked.molecule.1.data.incidence.lineCount × R =>
      phaseFiberSumReal (fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial tau.1)
        (fun initial => canonicalNativePaperWeight (definition514MarkedOneLayerMolecule marked) deleted bounds
          hd positive parameters.Lambda parameters.Gamma tau (originalIndex marked) initial *
          definition514MarkedEquation542Input d marked fA (fun root => prior (root, output.2)) initial) output.1) := by
  exact integrable_canonicalNativePaperHistoryKernel (definition514MarkedOneLayerMolecule marked) deleted bounds
    marked.molecule.2.1.2.2.2.2.1 hd positive capPositive tau (originalIndex marked) f0 finite
    (fun input => definition514MarkedEquation542Input d marked fA (fun root => prior (root, input.2)) input.1)
    (definition514MarkedEquation542Input_history_integrable marked fA factorL1 prior priorL1)

/-- The SAME original marked input commutes through the actual weighted
native operator and its history integral at AE native outputs. Both input
and output section integrability are derived from the actual joint kernels. -/
theorem ae_markedPaperOperator_historyIntegral :
    let weight := canonicalNativePaperWeight (definition514MarkedOneLayerMolecule marked) deleted bounds
      hd positive parameters.Lambda parameters.Gamma tau (originalIndex marked)
    let flow := fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial tau.1
    ∀ᵐ output : Configuration d marked.molecule.1.data.incidence.lineCount ∂volume,
      Integrable (fun history : R => phaseFiberSumReal flow (fun initial => weight initial *
        definition514MarkedEquation542Input d marked fA (fun root => prior (root, history)) initial) output) ∧
      phaseFiberSumReal flow (fun initial => weight initial *
        definition514MarkedEquation542Input d marked fA (fun root => ∫ history : R, prior (root, history)) initial) output =
        ∫ history : R, phaseFiberSumReal flow (fun initial => weight initial *
          definition514MarkedEquation542Input d marked fA (fun root => prior (root, history)) initial) output := by
  let weight := canonicalNativePaperWeight (definition514MarkedOneLayerMolecule marked) deleted bounds
    hd positive parameters.Lambda parameters.Gamma tau (originalIndex marked)
  let flow := fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial tau.1
  let input := fun paired : Configuration d marked.molecule.1.data.incidence.lineCount × R =>
    definition514MarkedEquation542Input d marked fA (fun root => prior (root, paired.2)) paired.1
  have inputL1 := definition514MarkedEquation542Input_history_integrable marked fA factorL1 prior priorL1
  have outputL1 := integrable_markedPaperHistoryKernel marked deleted bounds hd positive capPositive tau
    f0 finite fA factorL1 prior priorL1
  let bad := {initial : Configuration d marked.molecule.1.data.incidence.lineCount |
    ¬ Integrable (fun history : R => input (initial, history))}
  have badNull : volume bad = 0 := ae_iff.mp inputL1.prod_right_ae
  have imageNull : volume (flow '' bad) = 0 := volume_image_alexanderModifiedFlow_of_null hd positive
    (allOGeometricGoverning deleted Identity.equivFin tau) tau.1 badNull
  filter_upwards [outputL1.prod_right_ae, measure_eq_zero_iff_ae_notMem.mp imageNull]
    with output integrableOutput outside
  refine ⟨integrableOutput, ?_⟩
  let Fiber := {initial : Configuration d marked.molecule.1.data.incidence.lineCount // flow initial = output}
  have finiteFiber : {initial | flow initial = output}.Finite := finite_fiber_alexanderModifiedFlow hd positive
    (allOGeometricGoverning deleted Identity.equivFin tau) tau.1 output
  letI : Fintype Fiber := finiteFiber.fintype
  have each (initial : Fiber) : Integrable (fun history : R => weight initial.1 * input (initial.1, history)) := by
    have good : Integrable (fun history : R => input (initial.1, history)) := by
      by_contra absent
      exact outside ⟨initial.1, absent, initial.2⟩
    exact good.const_mul (weight initial.1)
  change (∑' initial : Fiber, weight initial.1 * definition514MarkedEquation542Input d marked fA
    (fun root => ∫ history : R, prior (root, history)) initial.1) =
      ∫ history : R, ∑' initial : Fiber, weight initial.1 * input (initial.1, history)
  simp_rw [tsum_fintype]
  rw [integral_finsetSum Finset.univ (fun initial _ => each initial)]
  apply Finset.sum_congr rfl
  intro initial _
  rw [integral_const_mul]
  apply congrArg (fun value => weight initial.1 * value)
  exact (integral_const_mul _ _).symm

end
end Boltzmann.HardSphere.Section5ActualAE.Topological

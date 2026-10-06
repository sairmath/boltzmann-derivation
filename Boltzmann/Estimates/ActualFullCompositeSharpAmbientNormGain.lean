module

public import Boltzmann.Molecule.OriginalSharpAssociatedAmbientNorm
public import Boltzmann.Estimates.ActualFullCompositeWeakEventGain

/-!
# The full three-way weak event with the same sharp input's own norm


Locked Proposition9.2(2), (9.16)--(9.17), complete printed75--78.
The original continuous compact associated test is cut by the literal
strict D. Its OWN native associated ambient infinity norm bounds that
same sharp test at EVERY input. Original phase boxes and the supplied
legal pair's three-way alternative are required only where Q is nonzero
inside D, not outside the sharp domain.

The existing actual full-source composite estimate then derives sharp-Q
source L1 and its normalized signed bound. The dimension/tau-only max3
threshold, full maximum of real log exponents, free upsilon, all original
readers and single inverse epsilon power are unchanged. No numerical B,
source L1, finite mass, source law or ambient-AE trace is assumed. The
zero-norm case uses the same pointwise theorem without division. This is
the continuous-compact sharp subclass, not arbitrary measurable input,
an unrestricted Delta identification or complete Proposition9.2.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFullCompositeSharpAmbientNormGain

open MeasureTheory
open scoped ENNReal

noncomputable section

attribute [local instance 900] Fintype.ofFinite

/-- The literal full-source three-way alternative is controlled by the
SAME sharp test's own finite ambient norm, with source L1 concluded. -/
theorem memLp_integrable_and_abs_associatedIntegral_le
    {M : RawIncidence} {d : ℕ} (hd2 : 2 ≤ d)
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed) (hfull : M.IsFull)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (i j : Fin 4) (hij : i ≠ j)
    (hlegal : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .O →
      ({i, j} : Finset (Fin 4)) ≠ {0, 2} ∧
      ({i, j} : Finset (Fin 4)) ≠ {1, 3})
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall :
      let sigma := (HardSphere.collisionSphereMeasure d Set.univ).toReal
      let c := (Estimates.euclideanBallVolumeConstant d).toReal
      let Kv := max ((tau.1 : ℝ) * sigma * c ^ 3)
        ((2 : ℝ) ^ (d + 1) * (tau.1 : ℝ) * sigma * c ^ 2)
      let Kp := ActualFullIndexedPositionPairLogGain.uniformPositionPairLogConstant
        d (tau.1 : ℝ)
      let Ke := 2 * (tau.1 : ℝ) * sigma * c ^ 3
      epsilon ≤ Real.exp (-(max 3 (max Kv (max Kp Ke)))))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (Cx Cv : ℝ) (centers : M.Edge → Position d) (xStar : Position d)
    (Q : Definition73RealAssociatedVariables d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (support :
      let presentation := presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))
      let edge : Fin 4 → M.Edge :=
        Fin.append presentation.bottomEdgeAtSlot presentation.topEdgeAtSlot
      ∀ input, Q input ≠ 0 →
        input.2 ∈ definition73RealAssociatedTimeDomain layers tau →
        (∀ original : M.Edge,
          ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm original)).1 -
            centers original‖ ≤ |Real.log epsilon| ^ Cx ∧
          ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm original)).2‖ ≤
            |Real.log epsilon| ^ Cv) ∧
        (‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge i))).1 -
            (input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge j))).1‖ ≤
            epsilon ^ (1 - upsilon) ∨
          ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge i))).1 - xStar‖ ≤
            epsilon ^ (1 - upsilon) ∨
          ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge i))).2 -
            (input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge j))).2‖ ≤
            epsilon ^ upsilon)) :
    let ambient := definition73RealAssociatedLebesgueVolume d M
    let sharpQ := {input : Definition73RealAssociatedVariables d M |
      input.2 ∈ definition73RealAssociatedTimeDomain layers tau}.indicator Q
    let Pv := max ((d : ℝ) * (Cx + Cv))
      (max ((d : ℝ) * (Cx + 2 * Cv)) ((d : ℝ) * Cx + ((d : ℝ) + 2) * Cv)) + 1
    let Pp := (d : ℝ) * (Cx + Cv) + ((d : ℝ) + 1) * max 0 Cv + 2
    let Pe := (2 * (d : ℝ) + 1) * Cv + 1
    let P := max Pv (max Pp Pe)
    MemLp sharpQ ∞ ambient ∧
      Integrable sharpQ
        (schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon) ∧
      |schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon sharpQ| ≤
        (epsilon ^ (d - 1))⁻¹ * (epsilon ^ upsilon * lpNorm sharpQ ∞ ambient) *
          |Real.log epsilon| ^ (P + 1) := by
  let domain : Set (Definition73RealAssociatedVariables d M) :=
    {input | input.2 ∈ definition73RealAssociatedTimeDomain layers tau}
  let sharpQ := domain.indicator Q
  let presentation := presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))
  let edge : Fin 4 → M.Edge :=
    Fin.append presentation.bottomEdgeAtSlot presentation.topEdgeAtSlot
  have normBound := OriginalSharpAssociatedAmbientNorm.memLp_and_pointwise_bound
    d M layers tau Q continuousQ compactQ
  have domainMeasurable : MeasurableSet domain :=
    (isOpen_definition73RealAssociatedTimeDomain layers tau).measurableSet.preimage measurable_snd
  have sharpMeasurable : Measurable sharpQ := continuousQ.measurable.indicator domainMeasurable
  have sharpSupport (input : Definition73RealAssociatedVariables d M)
      (nonzero : sharpQ input ≠ 0) :
      input.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ original : M.Edge,
        ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm original)).1 -
          centers original‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm original)).2‖ ≤
          |Real.log epsilon| ^ Cv) ∧
      (‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge i))).1 -
          (input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge j))).1‖ ≤
          epsilon ^ (1 - upsilon) ∨
        ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge i))).1 - xStar‖ ≤
          epsilon ^ (1 - upsilon) ∨
        ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge i))).2 -
          (input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge j))).2‖ ≤
          epsilon ^ upsilon) := by
    have inside : input ∈ domain := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside Q)
    have baseNonzero : Q input ≠ 0 := by
      simpa only [sharpQ, Set.indicator_of_mem inside] using nonzero
    exact ⟨inside, support input baseNonzero inside⟩
  exact ⟨normBound.1,
    ActualFullCompositeWeakEventGain.integrable_and_abs_associatedIntegral_le_composite_weak_event_log
      hd2 schedule hpath hfull presentations one bottom_shape i j hij hlegal layers tau
      he hsmall upsilon hupsilon Cx Cv centers xStar sharpQ sharpMeasurable
      (lpNorm sharpQ ∞ (definition73RealAssociatedLebesgueVolume d M))
      lpNorm_nonneg normBound.2 sharpSupport⟩

end

end Boltzmann.Molecule.ActualFullCompositeSharpAmbientNormGain

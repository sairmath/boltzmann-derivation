module

public import Boltzmann.Molecule.Definition92ActualFullFirstPhaseAngularSlice

/-!
# Exact angular support descends to the original full source

Locked arXiv:2408.07818v3, the original full
angular formula (9.6) and its use in Proposition 9.2(2), printed pages
75--78. The literal original bottom-pair seed, ordered serial output,
all-edge/time update and inverse full-star chart are exactly those in
the proved first-phase angular formula. No end is retagged as fixed.

A measurable set containing every such angular input has full measure
for the existing original full regular associated measure. The proof
uses the complement indicator in the actual normalized formula, then
positivity of the original epsilon factor. No finite total mass,
integrability, source-map identity or auxiliary source law is assumed.
The real-test corollary gives genuine source-AE equality by taking the
measurable equality set; it does not restrict ambient-AE identities to
a singular source. Both atom kinds and all real clocks, including zero,
are retained. This is not unrestricted Delta or full Proposition 9.2.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFullAngularSourceSupport

open Classical MeasureTheory
open ActualFullOneAtomSource
open scoped ENNReal InnerProductSpace

noncomputable section

/-- A measurable set containing every literal first-phase angular input
has full measure for the SAME original full regular associated source. -/
theorem ae_mem_fullRegularAssociatedMeasure_of_angular
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed) (hfull : M.IsFull)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    {epsilon : ℝ} (he : 0 < epsilon)
    (S : Set (Definition73RealAssociatedVariables d M)) (hS : MeasurableSet S)
    (angular_mem :
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      let seedPair := fun phases : PhasePoint d × PhasePoint d =>
        definition73BottomSeed ((bottomPairChart d hpath
          (presentations atom) bottom_shape).symm phases)
      ∀ (x₁ : Position d) (v₁ : Velocity d) (time : ℝ)
          (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d),
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm
          ((presentations atom).updateAllEdgePhaseTimeState
            (seedPair ((x₁, v₁),
              (x₁ + time • (v₁ - v₂) - epsilon • (omega : Velocity d), v₂)))
            (definition73SerialOutput (M.atomKind atom) epsilon
              (time, ((x₁, v₁),
                (x₁ + time • (v₁ - v₂) - epsilon • (omega : Velocity d), v₂))), time))
          ∈ S) :
    ∀ᵐ state ∂schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon,
      state ∈ S := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let seedPair := fun phases : PhasePoint d × PhasePoint d =>
    definition73BottomSeed ((bottomPairChart d hpath
      (presentations atom) bottom_shape).symm phases)
  let input (x₁ : Position d) (v₁ : Velocity d) (time : ℝ)
      (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      Definition73RealAssociatedVariables d M :=
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm
      ((presentations atom).updateAllEdgePhaseTimeState
        (seedPair ((x₁, v₁),
          (x₁ + time • (v₁ - v₂) - epsilon • (omega : Velocity d), v₂)))
        (definition73SerialOutput (M.atomKind atom) epsilon
          (time, ((x₁, v₁),
            (x₁ + time • (v₁ - v₂) - epsilon • (omega : Velocity d), v₂))), time))
  have inside (x₁ : Position d) (v₁ : Velocity d) (time : ℝ)
      (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      input x₁ v₁ time omega v₂ ∈ S := angular_mem x₁ v₁ time omega v₂
  let mu := schedule.definition73FullRegularAssociatedMeasure (d := d) hfull hpath presentations epsilon
  let bad : Definition73RealAssociatedVariables d M → ℝ≥0∞ :=
    Sᶜ.indicator (fun _ => 1)
  have hbad : Measurable bad := measurable_const.indicator hS.compl
  have vanishes (x₁ : Position d) (v₁ : Velocity d) (time : ℝ)
      (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      bad (input x₁ v₁ time omega v₂) = 0 :=
    Set.indicator_of_notMem
      (show input x₁ v₁ time omega v₂ ∉ Sᶜ from
        fun outside => outside (inside x₁ v₁ time omega v₂)) _
  have formula :=
    ActualFullFirstPhaseAngularSlice.fullRegularAssociatedLIntegral_eq_firstPhase_angular
      hd schedule hpath hfull presentations one bottom_shape he (Q := bad) hbad
  have normalizedZero :
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
        (∫⁻ state, bad state ∂mu) = 0 := by
    calc
      _ = ENNReal.ofReal ((epsilon ^ (d - 1))⁻¹) *
          ∫⁻ x₁ : Position d, ∫⁻ v₁ : Velocity d,
            ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ v₂ : Velocity d,
              ENNReal.ofReal (-min (⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ) 0) *
                bad (input x₁ v₁ time omega v₂)
            ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume ∂volume ∂volume := formula
      _ = 0 := by simp only [vanishes, mul_zero, lintegral_zero]
  have factor_positive : 0 < definition73AssociatedEpsilonFactor d M epsilon := zpow_pos he _
  have factor_nonzero : ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr factor_positive
  have bad_zero : (∫⁻ state, bad state ∂mu) = 0 :=
    (mul_eq_zero.mp normalizedZero).resolve_left factor_nonzero
  have indicator_measure : (∫⁻ state, bad state ∂mu) = mu Sᶜ := by
    simpa only [bad, one_mul] using
      (lintegral_indicator_const (μ := mu) hS.compl (1 : ℝ≥0∞))
  exact ae_iff.mpr (indicator_measure.symm.trans bad_zero)

/-- Measurable real tests equal on every literal full-source angular input
are equal almost everywhere for the original full source, with no L1 premise. -/
theorem ae_eq_fullRegularAssociatedMeasure_of_angular
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed) (hfull : M.IsFull)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    {epsilon : ℝ} (he : 0 < epsilon)
    (Q Q' : Definition73RealAssociatedVariables d M → ℝ)
    (hQ : Measurable Q) (hQ' : Measurable Q')
    (angular_eq :
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      let seedPair := fun phases : PhasePoint d × PhasePoint d =>
        definition73BottomSeed ((bottomPairChart d hpath
          (presentations atom) bottom_shape).symm phases)
      ∀ (x₁ : Position d) (v₁ : Velocity d) (time : ℝ)
          (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d),
        let state := (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm
          ((presentations atom).updateAllEdgePhaseTimeState
            (seedPair ((x₁, v₁),
              (x₁ + time • (v₁ - v₂) - epsilon • (omega : Velocity d), v₂)))
            (definition73SerialOutput (M.atomKind atom) epsilon
              (time, ((x₁, v₁),
                (x₁ + time • (v₁ - v₂) - epsilon • (omega : Velocity d), v₂))), time))
        Q state = Q' state) :
    Q =ᵐ[schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon] Q' := by
  exact ae_mem_fullRegularAssociatedMeasure_of_angular
    hd schedule hpath hfull presentations one bottom_shape he
    {state | Q state = Q' state} (measurableSet_eq_fun hQ hQ') angular_eq

end

end Boltzmann.Molecule.ActualFullAngularSourceSupport

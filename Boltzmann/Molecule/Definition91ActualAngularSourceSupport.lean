module

public import Boltzmann.Molecule.Definition91ActualOneFixedBottomAngular

/-!
# Pointwise angular identities descend to the actual retained source

Locked source: arXiv:2408.07818v3, the original
one-fixed-bottom formula (9.5), printed pages 75--77, used in the support
reductions of Proposition 9.2 on printed pages 77--78.

Every supplied original fixed-bottom tuple is kept pointwise. The angular
input is literally the existing inverse bottom-split seed, actual ordered
serial output, and original all-edge/time update from the proved formula.
No new decoder, source law, map equality or disintegration is assumed.

A measurable set containing EVERY such angular input has full measure for
the actual retainedFixedBottomKernel. Apply the original normalized formula
to its complement indicator, then use positivity of the original epsilon
factor. Neither total source finiteness nor source integrability is needed.
The real-test corollary applies this to the measurable equality set and
therefore gives genuine source-AE equality with no L1 premise.

These are support/equality transfers from pointwise exact angular inputs,
not restrictions of ambient-AE statements to a singular fiber. The signed
clock, arbitrary original fixed tuple and either atom kind are retained.
There is no unrestricted Delta or complete Proposition 9.2 claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualAngularSourceSupport

open Classical MeasureTheory
open RetainedFixedBottomDisintegration
open scoped ENNReal InnerProductSpace

noncomputable section

/-- A measurable set containing every literal angular input has full
measure for the SAME original retained source at the SAME fixed tuple. -/
theorem ae_mem_retainedFixedBottomKernel_of_angular
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0)
    {epsilon : ℝ} (he : 0 < epsilon) (fixed : FixedBottomPhase d M)
    (S : Set (Definition73AllEdgeRealAssociatedVariables d M)) (hS : MeasurableSet S)
    (angular_mem :
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      let first : FixedBottomEdge M :=
        ⟨⟨(presentations atom).bottomEdgeAtSlot 0,
          (bottom_shape _).mpr (Or.inl rfl)⟩, (fixed_shape _).mpr rfl⟩
      let z₁ := fixed first
      let seed := fun second : PhasePoint d =>
        definition73BottomSeed ((bottomSplit d M).symm
          (fixed, fun _ : ComplementBottomEdge M => second))
      ∀ (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d),
        (presentations atom).updateAllEdgePhaseTimeState
          (seed (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂))
          (definition73SerialOutput (M.atomKind atom) epsilon
            (time, (z₁,
              (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂))), time)
          ∈ S) :
    ∀ᵐ state ∂retainedFixedBottomKernel schedule presentations epsilon fixed, state ∈ S := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let first : FixedBottomEdge M :=
    ⟨⟨(presentations atom).bottomEdgeAtSlot 0,
      (bottom_shape _).mpr (Or.inl rfl)⟩, (fixed_shape _).mpr rfl⟩
  let z₁ := fixed first
  let seed := fun second : PhasePoint d =>
    definition73BottomSeed ((bottomSplit d M).symm
      (fixed, fun _ : ComplementBottomEdge M => second))
  let input (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (v₂ : Velocity d) : Definition73AllEdgeRealAssociatedVariables d M :=
    (presentations atom).updateAllEdgePhaseTimeState
      (seed (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂))
      (definition73SerialOutput (M.atomKind atom) epsilon
        (time, (z₁,
          (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂))), time)
  have inside (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      input time omega v₂ ∈ S := angular_mem time omega v₂
  let mu := retainedFixedBottomKernel schedule presentations epsilon fixed
  let bad : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞ :=
    Sᶜ.indicator (fun _ => 1)
  have hbad : Measurable bad := measurable_const.indicator hS.compl
  have vanishes (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      bad (input time omega v₂) = 0 :=
    Set.indicator_of_notMem
      (show input time omega v₂ ∉ Sᶜ from
        fun outside => outside (inside time omega v₂)) _
  have formula :=
    ActualOneFixedBottomAngular.lintegral_retainedFixedBottomKernel_normalized_angular
      hd schedule hpath presentations one bottom_shape fixed_shape he fixed (Q := bad) hbad
  have normalizedZero :
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
        (∫⁻ state, bad state ∂mu) = 0 := by
    calc
      _ = ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ v₂ : Velocity d,
          ENNReal.ofReal (-min (⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ) 0) *
            bad (input time omega v₂)
          ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume := formula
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

/-- Measurable real tests equal on every literal angular input are equal
almost everywhere for the actual retained source. No integrability premise
or ambient almost-everywhere restriction is used. -/
theorem ae_eq_retainedFixedBottomKernel_of_angular
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0)
    {epsilon : ℝ} (he : 0 < epsilon) (fixed : FixedBottomPhase d M)
    (Q Q' : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (hQ : Measurable Q) (hQ' : Measurable Q')
    (angular_eq :
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      let first : FixedBottomEdge M :=
        ⟨⟨(presentations atom).bottomEdgeAtSlot 0,
          (bottom_shape _).mpr (Or.inl rfl)⟩, (fixed_shape _).mpr rfl⟩
      let z₁ := fixed first
      let seed := fun second : PhasePoint d =>
        definition73BottomSeed ((bottomSplit d M).symm
          (fixed, fun _ : ComplementBottomEdge M => second))
      ∀ (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d),
        let state := (presentations atom).updateAllEdgePhaseTimeState
          (seed (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂))
          (definition73SerialOutput (M.atomKind atom) epsilon
            (time, (z₁,
              (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂))), time)
        Q state = Q' state) :
    Q =ᵐ[retainedFixedBottomKernel schedule presentations epsilon fixed] Q' := by
  exact ae_mem_retainedFixedBottomKernel_of_angular
    hd schedule hpath presentations one bottom_shape fixed_shape he fixed
    {state | Q state = Q' state} (measurableSet_eq_fun hQ hQ') angular_eq

end

end Boltzmann.Molecule.ActualAngularSourceSupport

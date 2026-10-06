module

public import Boltzmann.Molecule.ActualOneFixedTopAngular
public import Boltzmann.Molecule.ActualNormalThreeAngularChart
public import Boltzmann.HardSphere.SphereReflection

/-!
# The native fixed-top C angular law in the original signed variables

The existing native top angular formula uses forward variables at the
velocity-reversed fixed phase. The product substitution
`(s, u, omega) = (-t, -v, -eta)` preserves signed-time volume, partner
velocity volume and the unnormalized collision sphere measure. In the
original coordinates the second top position has the PLUS sign
`x + t • (w - v) + epsilon • eta`. Its time is exactly `t`, and the
bottom pair is the genuine C update of that original top pair.

This is the local fixed-top input required by the normal-three alternatives
in (9.65)--(9.66), using Proposition 9.1(2), (9.5), (9.10)--(9.13).
The complete raw test is unchanged; in particular a signed clock window
inside that test is not replaced or discarded. No source equality,
conditional mass-one law or generic reversal framework is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTopCAngularVariables

open Classical MeasureTheory ProbabilityTheory
open ActualNormalThreeAngularChart CollisionJointReversal
open RetainedFixedTopDisintegration BackwardPrefixBase BackwardPrefixSuccessor
open TerminalFixedTopRawSurface
open scoped ENNReal InnerProductSpace ProbabilityTheory

noncomputable section

/-- The literal three sign changes from the forward top chart back to the
original signed time, normal and partner velocity. -/
def reflect {d : ℕ} (theta : AngularVariables d) : AngularVariables d :=
  (-theta.1, (HardSphere.collisionNormalNeg theta.2.1, -theta.2.2))

/-- The substitution is on the SAME unnormalized angular product, without
a Jacobian, sphere normalization or time-domain change. -/
theorem measurePreserving_reflect (d : ℕ) :
    MeasurePreserving (reflect (d := d)) (angularMeasure d) (angularMeasure d) := by
  have mp := (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
    ((HardSphere.measurePreserving_collisionNormalNeg (d := d)).prod
      (Measure.measurePreserving_neg (volume : Measure (Velocity d))))
  exact mp.congr
    (measurable_fst.neg.prodMk
      ((HardSphere.measurable_collisionNormalNeg.comp measurable_snd.fst).prodMk
        measurable_snd.snd.neg))
    (Filter.Eventually.of_forall fun theta => rfl)

/-- The original partner TOP phase, including the positive radius shift. -/
def partner {d : ℕ} (epsilon : ℝ) (anchor : PhasePoint d)
    (theta : AngularVariables d) : PhasePoint d :=
  (anchor.1 + theta.1 • (anchor.2 - theta.2.2) +
    epsilon • (theta.2.1 : Velocity d), theta.2.2)

/-- The forward partner used by the existing top angular theorem. Its fixed
anchor velocity is negated; it is not the original partner top phase. -/
def forwardPartner {d : ℕ} (epsilon : ℝ) (anchor : PhasePoint d)
    (theta : AngularVariables d) : PhasePoint d :=
  (anchor.1 + theta.1 • (-anchor.2 - theta.2.2) -
    epsilon • (theta.2.1 : Velocity d), theta.2.2)

/-- The printed incoming flux in the original angular coordinates. -/
def flux {d : ℕ} (anchor : PhasePoint d) (theta : AngularVariables d) : ℝ≥0∞ :=
  ENNReal.ofReal (-min (⟪anchor.2 - theta.2.2, (theta.2.1 : Velocity d)⟫_ℝ) 0)

/-- Literal phase readback under the three sign changes. -/
theorem forwardPartner_reflect {d : ℕ} (epsilon : ℝ) (anchor : PhasePoint d)
    (theta : AngularVariables d) :
    forwardPartner epsilon anchor (reflect theta) =
      ((partner epsilon anchor theta).1, -(partner epsilon anchor theta).2) := by
  apply Prod.ext
  · dsimp only [forwardPartner, partner, reflect, HardSphere.collisionNormalNeg]
    module
  · rfl

private theorem serial_C_reverse_coordinates {d : ℕ} (epsilon time : ℝ)
    (pair : PhasePoint d × PhasePoint d) :
    reverseOutput (-time,
      definition73SerialOutput .C epsilon (-time, reversePair pair)) =
        (time, definition73SerialOutput .C epsilon (time, pair)) := by
  have normal : definition73ContactNormal epsilon (-time, reversePair pair) =
      definition73ContactNormal epsilon (time, pair) := by
    unfold definition73ContactNormal reversePair
    congr 1
    module
  have negateFirst (v w omega : Velocity d) :
      HardSphere.postVelocity (-v) (-w) omega = -HardSphere.postVelocity v w omega := by
    unfold HardSphere.postVelocity HardSphere.collisionCoefficient
    have difference : -v - -w = -(v - w) := by module
    rw [difference, inner_neg_left]
    module
  have negateSecond (v w omega : Velocity d) :
      HardSphere.postPartnerVelocity (-v) (-w) omega =
        -HardSphere.postPartnerVelocity v w omega := by
    unfold HardSphere.postPartnerVelocity HardSphere.collisionCoefficient
    have difference : -v - -w = -(v - w) := by module
    rw [difference, inner_neg_left]
    module
  unfold definition73SerialOutput
  rw [normal]
  simp only [reverseOutput, reversePair, negateFirst, negateSecond, neg_neg]
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> apply Prod.ext
    · module
    · rfl
    · module
    · rfl

/-- The complete source-output readback: the original time is `theta.1`,
and both bottom phases are the genuine C update, not O copies. -/
theorem output_reflect {d : ℕ} (epsilon : ℝ) (anchor : PhasePoint d)
    (theta : AngularVariables d) :
    reverseOutput ((reflect theta).1,
      definition73SerialOutput .C epsilon
        ((reflect theta).1, ((anchor.1, -anchor.2),
          forwardPartner epsilon anchor (reflect theta)))) =
      (theta.1, definition73SerialOutput .C epsilon
        (theta.1, (anchor, partner epsilon anchor theta))) := by
  rw [forwardPartner_reflect]
  exact serial_C_reverse_coordinates epsilon theta.1
    (anchor, partner epsilon anchor theta)

/-- Exactly one original incoming flux survives the substitution. -/
theorem flux_reflect {d : ℕ} (anchor : PhasePoint d) (theta : AngularVariables d) :
    ENNReal.ofReal (-min
      (⟪-anchor.2 - (reflect theta).2.2,
        ((reflect theta).2.1 : Velocity d)⟫_ℝ) 0) = flux anchor theta := by
  have difference : -anchor.2 - -theta.2.2 = -(anchor.2 - theta.2.2) := by module
  dsimp only [reflect, flux, HardSphere.collisionNormalNeg]
  rw [difference, inner_neg_left, inner_neg_right, neg_neg]

private theorem angular_iterated {d : ℕ} {F : AngularVariables d → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ theta, F theta ∂angularMeasure d) =
      ∫⁻ time : ℝ, ∫⁻ eta : HardSphere.CollisionNormal d,
        ∫⁻ velocity : Velocity d, F (time, (eta, velocity))
          ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume := by
  unfold angularMeasure
  rw [lintegral_prod _ hF.aemeasurable]
  apply lintegral_congr
  intro time
  exact lintegral_prod _
    (hF.comp (measurable_const.prodMk measurable_id)).aemeasurable

/-- Full-test change of variables for the existing fixed-top C angular
integral. The test keeps the partner phase, signed time and BOTH C outputs. -/
theorem lintegral_forward_eq_original {d : ℕ} (epsilon : ℝ) (anchor : PhasePoint d)
    {T : PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d)) → ℝ≥0∞}
    (hT : Measurable T) :
    (∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
      let theta : AngularVariables d := (time, (omega, velocity))
      let second := forwardPartner epsilon anchor theta
      ENNReal.ofReal (-min (⟪-anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
        T ((second.1, -second.2),
          reverseOutput (time, definition73SerialOutput .C epsilon
            (time, ((anchor.1, -anchor.2), second))))
      ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume) =
      ∫⁻ theta, flux anchor theta *
        T (partner epsilon anchor theta,
          (theta.1, definition73SerialOutput .C epsilon
            (theta.1, (anchor, partner epsilon anchor theta))))
        ∂angularMeasure d := by
  let F : AngularVariables d → ℝ≥0∞ := fun theta =>
    let second := forwardPartner epsilon anchor theta
    ENNReal.ofReal (-min
      (⟪-anchor.2 - theta.2.2, (theta.2.1 : Velocity d)⟫_ℝ) 0) *
      T ((second.1, -second.2),
        reverseOutput (theta.1, definition73SerialOutput .C epsilon
          (theta.1, ((anchor.1, -anchor.2), second))))
  have hsecond : Measurable (forwardPartner epsilon anchor) := by
    unfold forwardPartner
    fun_prop
  have hserial : Measurable (fun theta : AngularVariables d =>
      definition73SerialOutput .C epsilon
        (theta.1, ((anchor.1, -anchor.2), forwardPartner epsilon anchor theta))) :=
    (continuous_definition73SerialOutput .C epsilon).measurable.comp
      (measurable_fst.prodMk (measurable_const.prodMk hsecond))
  have hflux : Measurable (fun theta : AngularVariables d =>
      ENNReal.ofReal (-min
        (⟪-anchor.2 - theta.2.2, (theta.2.1 : Velocity d)⟫_ℝ) 0)) := by fun_prop
  have hF : Measurable F := hflux.mul
    (hT.comp ((hsecond.fst.prodMk hsecond.snd.neg).prodMk
      (measurable_reverseOutput.comp (measurable_fst.prodMk hserial))))
  calc
    _ = ∫⁻ theta, F theta ∂angularMeasure d := (angular_iterated hF).symm
    _ = ∫⁻ theta, F (reflect theta) ∂angularMeasure d :=
      ((measurePreserving_reflect d).lintegral_comp hF).symm
    _ = _ := by
      apply lintegral_congr
      intro theta
      dsimp only [F]
      rw [flux_reflect, output_reflect, forwardPartner_reflect]
      simp only [neg_neg, Prod.mk.eta]

/-- The actual singleton normal-C native top operator in ORIGINAL angular
coordinates. This consumes the already proved top source/angular theorem,
retains the original epsilon normalization and uses the SAME complete Q. -/
theorem lintegral_retainedFixedTopKernel_C_original_angular
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (one : M.atomCount = 1)
    (top_shape : ∀ edge : M.Edge, M.IsTopEnd edge ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0)
    (kind : M.atomKind (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)) = .C)
    {epsilon : ℝ} (he : 0 < epsilon) (fixed : FixedTopPhase d M)
    {Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞} (hQ : Measurable Q) :
    let index : Fin M.atomCount := ⟨0, by omega⟩
    let presentation := presentations (schedule.atomAt index)
    let first : FixedTopEdge M :=
      ⟨⟨presentation.topEdgeAtSlot 0, (top_shape _).mpr (Or.inl rfl)⟩,
        (fixed_shape _).mpr rfl⟩
    let owners := actualBottomOwnerPair schedule presentations index
    let top := fun second : PhasePoint d =>
      (topSplit hpath).symm (fixed, fun _ : ComplementTopLine hpath => second)
    let decode := fun (second : PhasePoint d)
        (output : ℝ × (PhasePoint d × PhasePoint d)) =>
      terminalRawChart schedule hpath presentations index one.symm
        (definition73GrowingHistoryAppend 0
          (backwardZeroHistory hpath
            (Function.update (Function.update (top second)
              owners.1 output.2.1) owners.2 output.2.2),
            ((fixed first, second), output.1)))
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
      (∫⁻ state, Q state
        ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) =
      ∫⁻ theta, flux (fixed first) theta *
        Q (decode (partner epsilon (fixed first) theta)
          (theta.1, definition73SerialOutput .C epsilon
            (theta.1, (fixed first, partner epsilon (fixed first) theta))))
        ∂angularMeasure d := by
  let index : Fin M.atomCount := ⟨0, by omega⟩
  let presentation := presentations (schedule.atomAt index)
  let first : FixedTopEdge M :=
    ⟨⟨presentation.topEdgeAtSlot 0, (top_shape _).mpr (Or.inl rfl)⟩,
      (fixed_shape _).mpr rfl⟩
  let owners := actualBottomOwnerPair schedule presentations index
  let top := fun second : PhasePoint d =>
    (topSplit hpath).symm (fixed, fun _ : ComplementTopLine hpath => second)
  let decode := fun (second : PhasePoint d)
      (output : ℝ × (PhasePoint d × PhasePoint d)) =>
    terminalRawChart schedule hpath presentations index one.symm
      (definition73GrowingHistoryAppend 0
        (backwardZeroHistory hpath
          (Function.update (Function.update (top second)
            owners.1 output.2.1) owners.2 output.2.2),
          ((fixed first, second), output.1)))
  have htop : Measurable top := (topSplit hpath).symm.measurable.comp
    (measurable_const.prodMk (measurable_pi_lambda _ fun _ => measurable_id))
  have hlines : Measurable (fun pair : PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d)) =>
      Function.update (Function.update (top pair.1)
        owners.1 pair.2.2.1) owners.2 pair.2.2.2) := by fun_prop
  have hdecode : Measurable (fun pair : PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d)) =>
      decode pair.1 pair.2) :=
    (terminalRawChart schedule hpath presentations index one.symm).measurable.comp
      ((measurable_definition73GrowingHistoryAppend (d := d) (M := M) 0).comp
        (((measurable_backwardZeroHistory (d := d) hpath).comp hlines).prodMk
          ((measurable_const.prodMk measurable_fst).prodMk
            (measurable_fst.comp measurable_snd))))
  have original :=
    ActualOneFixedTopAngular.lintegral_retainedFixedTopKernel_normalized_angular
      hd schedule hpath presentations one top_shape fixed_shape he fixed hQ
  dsimp only at original
  simp only [kind] at original
  exact original.trans (lintegral_forward_eq_original epsilon (fixed first) (hQ.comp hdecode))

end

end Boltzmann.Molecule.ActualTopCAngularVariables

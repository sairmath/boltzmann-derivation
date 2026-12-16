module

public import Boltzmann.HardSphere.ExactPenroseEquation529

/-!
# Domination through the transport, and Definition 5.7(2a) at the truncated level

Locked source: arXiv:2408.07818v3, Definition 5.7(2a), equations
(5.12)-(5.13), printed page 41; the proof of Proposition 5.10 after equation
(5.31), printed page 45.

After (5.31) the paper proves (2a) in two lines.  For (5.12): "1^{Λ,Γ}_M ≤ 1_M
(by Lemma 5.9) and 1_{(M_j,e)≁(M_j',e')} ≤ 1".  For (5.13): "∏_{A} 1_{≁} − 1
≤ ∑_{A} 1_{∼}".  Both pointwise facts are then passed through the transport
`S_M`, which is a sum of nonnegative terms over flow preimages and therefore
monotone.

`ExactPenroseEquation529.lean` already has the two pointwise estimates and
notes that passing them through the transport "still needs the dynamical
positivity/domination results not asserted here".  This file supplies those:
the Definition-3.22 transport dominates pointwise absolute values and is
monotone, from its universal fiber summability alone; the conjugated and
lifted transport on the common carrier inherits both.

With those, the artificial Penrose operator of (5.29) satisfies (5.12) and
(5.13) **relative to the truncated operators** `|(S o 1)^{Λ,Γ}_M|` and
`(S o 1)^{Λ,Γ}_M`, that is, with `1^{Λ,Γ}_M` in place of `1_M` on the right.
The right-hand side of (5.13) is the sum over `AL'(F)` of the transport of
`1^{Λ,Γ}_M · 1_{∼} · |f|`, exactly the printed majorant before its
identification with the created molecules `M_{e,e'}`.

What remains to reach the literal (5.12)-(5.13) is Lemma 5.9 at the certified
boundary, `1^{Λ,Γ}_M ≤ 1_M`, which needs the equation-(3.8) event on the
common carrier; and, for (5.13), the identification of each `AL'(F)` term with
the unsigned operator of the created molecule.  Neither is claimed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Combinatorics Boltzmann.Molecule
open scoped NNReal BigOperators

noncomputable section

/-! ## The Definition-3.22 transport is positive and dominates -/

namespace Definition57AssociatedTransportRealization

variable {d ell : ℕ} {M : Definition57OneLayerMolecule ell}
  {epsilon : ℝ} {tau : PositiveLayerWidth}

theorem transportOperator_apply
    (realization : Definition57AssociatedTransportRealization d ell M epsilon tau)
    (f : Boltzmann.Configuration d M.molecule.data.incidence.lineCount → ℝ)
    (z : Boltzmann.Configuration d M.molecule.data.incidence.lineCount) :
    realization.transportOperator f z =
      ∑' z0 : ModifiedFlowPreimage realization.flow.dynamics.realization
        (associatedTransportTime M.molecule.data tau.1) z, f z0.1 :=
  rfl

/-- `|S_M f| ≤ S_M |f|`, from the universal fiber summability. -/
theorem abs_transportOperator_le
    (realization : Definition57AssociatedTransportRealization d ell M epsilon tau)
    (f : Boltzmann.Configuration d M.molecule.data.incidence.lineCount → ℝ)
    (z : Boltzmann.Configuration d M.molecule.data.incidence.lineCount) :
    |realization.transportOperator f z| ≤
      realization.transportOperator (fun w => |f w|) z := by
  rw [transportOperator_apply, transportOperator_apply]
  have hs := realization.rawSummable (fun w => |f w|) z
  have key : ‖∑' z0 : ModifiedFlowPreimage realization.flow.dynamics.realization
        (associatedTransportTime M.molecule.data tau.1) z, f z0.1‖ ≤
      ∑' z0 : ModifiedFlowPreimage realization.flow.dynamics.realization
        (associatedTransportTime M.molecule.data tau.1) z, ‖f z0.1‖ :=
    norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hs)
  simpa only [Real.norm_eq_abs] using key

/-- `S_M` is monotone. -/
theorem transportOperator_mono
    (realization : Definition57AssociatedTransportRealization d ell M epsilon tau)
    {f g : Boltzmann.Configuration d M.molecule.data.incidence.lineCount → ℝ}
    (h : ∀ w, f w ≤ g w)
    (z : Boltzmann.Configuration d M.molecule.data.incidence.lineCount) :
    realization.transportOperator f z ≤ realization.transportOperator g z := by
  rw [transportOperator_apply, transportOperator_apply]
  exact (realization.rawSummable f z).tsum_le_tsum (fun z0 => h z0.1)
    (realization.rawSummable g z)

/-- `S_M` is positive. -/
theorem transportOperator_nonneg
    (realization : Definition57AssociatedTransportRealization d ell M epsilon tau)
    {f : Boltzmann.Configuration d M.molecule.data.incidence.lineCount → ℝ}
    (h : ∀ w, 0 ≤ f w)
    (z : Boltzmann.Configuration d M.molecule.data.incidence.lineCount) :
    0 ≤ realization.transportOperator f z := by
  rw [transportOperator_apply]
  exact tsum_nonneg fun z0 => h z0.1

end Definition57AssociatedTransportRealization

/-! ## The same on the common carrier of (5.29) -/

namespace Definition510Equation529RetainedBoundary

variable {N ell s d : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
  {s_le_N : s ≤ N} {Lambda : ℕ} {two_le_Lambda : 2 ≤ Lambda} {Gamma : ℕ}
  {F : Definition510SelectionForest base s_le_N Lambda}
  {epsilon : ℝ} {tau : PositiveLayerWidth}

/-- The lifted, conjugated transport, written out: the retained coordinates
are read through the chart, the complementary coordinates are frozen. -/
theorem transportOnPhase_apply
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau)
    (f : Definition57Function realization.Phase) (z0 : realization.Phase) :
    realization.transportOnPhase f z0 =
      realization.associated.transportOperator
        (fun c => f (definition51MergeConfiguration
          realization.equation510Boundary.ambient.particleSet
          (realization.retainedPhaseEquiv.symm c)
          (definition51RestrictComplementConfiguration
            realization.equation510Boundary.ambient.particleSet z0)))
        (realization.retainedPhaseEquiv
          (definition51RestrictConfiguration
            realization.equation510Boundary.ambient.particleSet z0)) :=
  rfl

theorem abs_transportOnPhase_le
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau)
    (f : Definition57Function realization.Phase) (z0 : realization.Phase) :
    |realization.transportOnPhase f z0| ≤
      realization.transportOnPhase (fun w => |f w|) z0 := by
  rw [transportOnPhase_apply, transportOnPhase_apply]
  exact realization.associated.abs_transportOperator_le _ _

theorem transportOnPhase_mono
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau)
    {f g : Definition57Function realization.Phase} (h : ∀ w, f w ≤ g w)
    (z0 : realization.Phase) :
    realization.transportOnPhase f z0 ≤ realization.transportOnPhase g z0 := by
  rw [transportOnPhase_apply, transportOnPhase_apply]
  exact realization.associated.transportOperator_mono (fun _ => h _) _

theorem transportOnPhase_nonneg
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau)
    {f : Definition57Function realization.Phase} (h : ∀ w, 0 ≤ f w)
    (z0 : realization.Phase) :
    0 ≤ realization.transportOnPhase f z0 := by
  rw [transportOnPhase_apply]
  exact realization.associated.transportOperator_nonneg (fun _ => h _) _

/-! ## The two multipliers take values in `[0, 1]` -/

private theorem propositionIndicator_nonneg (event : Prop) :
    0 ≤ definition57PropositionIndicator event := by
  classical
  unfold definition57PropositionIndicator
  split_ifs <;> norm_num

private theorem propositionIndicator_le_one (event : Prop) :
    definition57PropositionIndicator event ≤ 1 := by
  classical
  unfold definition57PropositionIndicator
  split_ifs <;> norm_num

private theorem eventIndicator_nonneg (event : Prop) :
    0 ≤ penroseEventIndicator event := by
  classical
  unfold penroseEventIndicator
  split_ifs <;> norm_num

private theorem eventIndicator_le_one (event : Prop) :
    penroseEventIndicator event ≤ 1 := by
  classical
  unfold penroseEventIndicator
  split_ifs <;> norm_num

private theorem clusterIndicator_nonneg
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N) :
    0 ≤ definition53TruncatedMoleculeIndicator truncated M z0 := by
  classical
  unfold definition53TruncatedMoleculeIndicator
  split_ifs <;> norm_num

private theorem clusterIndicator_le_one
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N) :
    definition53TruncatedMoleculeIndicator truncated M z0 ≤ 1 := by
  classical
  unfold definition53TruncatedMoleculeIndicator
  split_ifs <;> norm_num

theorem truncatedIndicator_nonneg
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau) (z : realization.Phase) :
    0 ≤ realization.truncatedIndicator z :=
  mul_nonneg
    (mul_nonneg
      (Finset.prod_nonneg fun _ _ => clusterIndicator_nonneg _ _ _)
      (Finset.prod_nonneg fun _ _ => propositionIndicator_nonneg _))
    (propositionIndicator_nonneg _)

theorem truncatedIndicator_le_one
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau) (z : realization.Phase) :
    realization.truncatedIndicator z ≤ 1 :=
  (mul_le_of_le_one_left (propositionIndicator_nonneg _)
    ((mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => propositionIndicator_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => clusterIndicator_nonneg _ _ _)
        fun _ _ => clusterIndicator_le_one _ _ _)).trans
      (Finset.prod_le_one₀ (fun _ _ => propositionIndicator_nonneg _)
        fun _ _ => propositionIndicator_le_one _))).trans
    (propositionIndicator_le_one _)

theorem allowedPrimeInteractionIndicator_nonneg
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau)
    (index : Definition510AllowedPrimeIndex base s_le_N Lambda two_le_Lambda F)
    (z : realization.Phase) :
    0 ≤ realization.allowedPrimeInteractionIndicator index z :=
  eventIndicator_nonneg _

theorem allowedPrimeInteractionIndicator_le_one
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau)
    (index : Definition510AllowedPrimeIndex base s_le_N Lambda two_le_Lambda F)
    (z : realization.Phase) :
    realization.allowedPrimeInteractionIndicator index z ≤ 1 :=
  eventIndicator_le_one _

theorem allowedPrimeNoninteractionMultiplier_nonneg
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau) (z : realization.Phase) :
    0 ≤ realization.allowedPrimeNoninteractionMultiplier z :=
  Finset.prod_nonneg fun index _ =>
    sub_nonneg.mpr (realization.allowedPrimeInteractionIndicator_le_one index z)

theorem allowedPrimeNoninteractionMultiplier_le_one
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau) (z : realization.Phase) :
    realization.allowedPrimeNoninteractionMultiplier z ≤ 1 :=
  Finset.prod_le_one₀
    (fun index _ =>
      sub_nonneg.mpr (realization.allowedPrimeInteractionIndicator_le_one index z))
    fun index _ =>
      sub_le_self _ (realization.allowedPrimeInteractionIndicator_nonneg index z)

/-! ## The truncated operators `|(S o 1)^{Λ,Γ}_M|` and `(S o 1)^{Λ,Γ}_M` -/

/-- `|(S o 1)^{Λ,Γ}_M| = S_M o 1^{Λ,Γ}_M` on the common carrier. -/
def truncatedUnsignedOperator
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau) :
    Definition57LinearOperator realization.Phase :=
  realization.transportOnPhase.comp
    (definition57MultiplicationOperator realization.truncatedIndicator)

theorem truncatedUnsignedOperator_apply
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau)
    (f : Definition57Function realization.Phase) (z0 : realization.Phase) :
    realization.truncatedUnsignedOperator f z0 =
      realization.transportOnPhase (fun z => realization.truncatedIndicator z * f z) z0 :=
  rfl

/-- `(S o 1)^{Λ,Γ}_M = (-1)^{|M|_O} S_M o 1^{Λ,Γ}_M` on the common carrier. -/
def truncatedSignedOperator
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau) :
    Definition57LinearOperator realization.Phase :=
  overlapAtomSign realization.retained.molecule.data • realization.truncatedUnsignedOperator

theorem truncatedSignedOperator_apply
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau)
    (f : Definition57Function realization.Phase) (z0 : realization.Phase) :
    realization.truncatedSignedOperator f z0 =
      overlapAtomSign realization.retained.molecule.data *
        realization.transportOnPhase
          (fun z => realization.truncatedIndicator z * f z) z0 :=
  rfl

private theorem abs_overlapAtomSign' (data : MoleculeData) :
    |overlapAtomSign data| = 1 := by
  rcases overlapAtomSign_eq_one_or_neg_one data with h | h <;> simp [h]

/-! ## Equation (5.12) relative to the truncated unsigned operator -/

/-- **(5.12) at the truncated level.**  `|(S o 1)^Pen_M f| ≤ |(S o 1)^{Λ,Γ}_M|(|f|)`.
The proof is the paper's: the `AL'(F)` multiplier is at most one, and the
transport is monotone and dominates. -/
theorem abs_artificialPenroseOperator_le_truncatedUnsigned
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau)
    (f : Definition57Function realization.Phase) (z0 : realization.Phase) :
    |realization.artificialPenroseOperator f z0| ≤
      realization.truncatedUnsignedOperator (fun w => |f w|) z0 := by
  rw [artificialPenroseOperator_apply, abs_mul, abs_overlapAtomSign', one_mul,
    truncatedUnsignedOperator_apply]
  refine (realization.abs_transportOnPhase_le _ z0).trans ?_
  apply realization.transportOnPhase_mono
  intro w
  rw [abs_mul, abs_mul, abs_of_nonneg (realization.truncatedIndicator_nonneg w),
    abs_of_nonneg (realization.allowedPrimeNoninteractionMultiplier_nonneg w)]
  calc realization.truncatedIndicator w *
        (realization.allowedPrimeNoninteractionMultiplier w * |f w|)
      ≤ realization.truncatedIndicator w * (1 * |f w|) := by
        gcongr
        · exact realization.truncatedIndicator_nonneg w
        · exact realization.allowedPrimeNoninteractionMultiplier_le_one w
    _ = realization.truncatedIndicator w * |f w| := by ring

/-! ## Equation (5.13) relative to the truncated signed operator -/

/-- **(5.13) at the truncated level.**  The difference between the artificial
operator and `(S o 1)^{Λ,Γ}_M` is dominated by the sum over `AL'(F)` of the
transport of `1^{Λ,Γ}_M · 1_{∼} · |f|`. -/
theorem abs_artificialPenroseOperator_sub_truncatedSigned_le
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau)
    (f : Definition57Function realization.Phase) (z0 : realization.Phase) :
    |realization.artificialPenroseOperator f z0 -
        realization.truncatedSignedOperator f z0| ≤
      ∑ index : Definition510AllowedPrimeIndex base s_le_N Lambda two_le_Lambda F,
        realization.transportOnPhase
          (fun w => realization.truncatedIndicator w *
            (realization.allowedPrimeInteractionIndicator index w * |f w|)) z0 := by
  rw [artificialPenroseOperator_apply, truncatedSignedOperator_apply, ← mul_sub,
    abs_mul, abs_overlapAtomSign', one_mul]
  have hlin :
      realization.transportOnPhase
          (fun z => realization.truncatedIndicator z *
            (realization.allowedPrimeNoninteractionMultiplier z * f z)) z0 -
        realization.transportOnPhase
          (fun z => realization.truncatedIndicator z * f z) z0 =
      realization.transportOnPhase
        (fun z => realization.truncatedIndicator z *
            (realization.allowedPrimeNoninteractionMultiplier z * f z) -
          realization.truncatedIndicator z * f z) z0 := by
    rw [← Pi.sub_apply, ← map_sub]
    rfl
  rw [hlin]
  refine (realization.abs_transportOnPhase_le _ z0).trans ?_
  have hsum :
      (fun w => ∑ index : Definition510AllowedPrimeIndex base s_le_N Lambda two_le_Lambda F,
        realization.truncatedIndicator w *
          (realization.allowedPrimeInteractionIndicator index w * |f w|)) =
      ∑ index : Definition510AllowedPrimeIndex base s_le_N Lambda two_le_Lambda F,
        (fun w => realization.truncatedIndicator w *
          (realization.allowedPrimeInteractionIndicator index w * |f w|)) := by
    funext w
    simp [Finset.sum_apply]
  rw [← Finset.sum_apply, ← map_sum, ← hsum]
  apply realization.transportOnPhase_mono
  intro w
  have h := realization.truncatedTimesAllowedPrime_sub_truncated_le w
  rw [abs_of_nonneg (realization.truncatedIndicator_nonneg w)] at h
  calc |realization.truncatedIndicator w *
          (realization.allowedPrimeNoninteractionMultiplier w * f w) -
        realization.truncatedIndicator w * f w|
      = |realization.truncatedIndicator w *
          realization.allowedPrimeNoninteractionMultiplier w -
          realization.truncatedIndicator w| * |f w| := by
        rw [← abs_mul]
        congr 1
        ring
    _ ≤ (realization.truncatedIndicator w *
          ∑ index : Definition510AllowedPrimeIndex base s_le_N Lambda two_le_Lambda F,
            realization.allowedPrimeInteractionIndicator index w) * |f w| :=
        mul_le_mul_of_nonneg_right h (abs_nonneg _)
    _ = ∑ index : Definition510AllowedPrimeIndex base s_le_N Lambda two_le_Lambda F,
          realization.truncatedIndicator w *
            (realization.allowedPrimeInteractionIndicator index w * |f w|) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun index _ => ?_
        ring

end Definition510Equation529RetainedBoundary

end

end Boltzmann.HardSphere

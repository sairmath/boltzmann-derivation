module

public import Boltzmann.Estimates.ActualClockWordProduct
public import Boltzmann.Estimates.ActualClockCoefficientProduct
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The actual clock-word product as a literal logarithmic gain

The SAME seven-constructor Selection and actual surviving-window decoder
determine the ordered list of consumed exponents and the ordinary kept
count. A selected or special constructor adds neither a gain nor a count.
At a kept node, only the first distinct incident window is consumed.

The exact ENNReal product is factored without division. The production
native-coefficient estimate then bounds its gain part at the original
dimension-only threshold. The ordinary tau factor is left explicit and
the real epsilon exponent is exactly the sum of the consumed exponents.
No physical goodCount, source law, finite remainder or uniform terminal
bound is supplied or claimed. UNCOMPILED scratch draft.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualClockWordLogGain

open Classical MeasureTheory Boltzmann.Kinetic Boltzmann.Molecule
open ActualProfileCutTree ActualMixedSelectedSpine
open ActualClockWindowDescent ActualClockWordProduct ActualClockCoefficientProduct
open scoped ENNReal BigOperators

noncomputable section

/-- The exponents actually consumed at kept nodes, in this same word's
head-to-tail order. Repeated/incident windows are handled by the actual decoder. -/
def clockGainExponents {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (selection : Selection tree) :
    List (ClockWindow data) → List ℝ :=
  match selection with
  | .leaf _ _ => fun _ => []
  | .normalKeep deletion _ _ next => fun windows =>
      let rest := clockGainExponents next
        (survivingClockWindows _ deletion.sourceWellFormed deletion.site.atom windows)
      match firstOwnedClockWindow _ deletion.sourceWellFormed deletion.site.atom windows with
      | none => rest
      | some owned => owned.2 :: rest
  | .collisionKeep path site _ _ _ next => fun windows =>
      let rest := clockGainExponents next (survivingClockWindows _ path site windows)
      match firstOwnedClockWindow _ path site windows with
      | none => rest
      | some owned => owned.2 :: rest
  | .normalSelect deletion _ _ next => fun windows =>
      clockGainExponents next
        (survivingClockWindows _ deletion.sourceWellFormed deletion.site.atom windows)
  | .collisionSelect path site _ _ _ next => fun windows =>
      clockGainExponents next (survivingClockWindows _ path site windows)
  | .sameSideTwo deletion _ _ _ next => fun windows =>
      clockGainExponents next
        (survivingClockWindows _ deletion.sourceWellFormed deletion.site.atom windows)
  | .mixedTwo deletion _ _ _ _ _ _ _ _ next => fun windows =>
      clockGainExponents next
        (survivingClockWindows _ deletion.sourceWellFormed deletion.site.atom windows)

/-- Count only kept nodes with no owned distinct incident window, using
the same survivor list at every actual constructor. This is not goodCount. -/
def ordinaryClockCount {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (selection : Selection tree) :
    List (ClockWindow data) → ℕ :=
  match selection with
  | .leaf _ _ => fun _ => 0
  | .normalKeep deletion _ _ next => fun windows =>
      let rest := ordinaryClockCount next
        (survivingClockWindows _ deletion.sourceWellFormed deletion.site.atom windows)
      match firstOwnedClockWindow _ deletion.sourceWellFormed deletion.site.atom windows with
      | none => rest + 1
      | some _ => rest
  | .collisionKeep path site _ _ _ next => fun windows =>
      let rest := ordinaryClockCount next (survivingClockWindows _ path site windows)
      match firstOwnedClockWindow _ path site windows with
      | none => rest + 1
      | some _ => rest
  | .normalSelect deletion _ _ next => fun windows =>
      ordinaryClockCount next
        (survivingClockWindows _ deletion.sourceWellFormed deletion.site.atom windows)
  | .collisionSelect path site _ _ _ next => fun windows =>
      ordinaryClockCount next (survivingClockWindows _ path site windows)
  | .sameSideTwo deletion _ _ _ next => fun windows =>
      ordinaryClockCount next
        (survivingClockWindows _ deletion.sourceWellFormed deletion.site.atom windows)
  | .mixedTwo deletion _ _ _ _ _ _ _ _ next => fun windows =>
      ordinaryClockCount next
        (survivingClockWindows _ deletion.sourceWellFormed deletion.site.atom windows)

/-- Exact factorization of the existing native product. Zero factors and
empty lists are retained; only commutative multiplication is rearranged. -/
theorem clockWordProduct_eq_ordinary_mul_gains
    {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (selection : Selection tree) (d : ℕ) (epsilon : ℝ)
    (tau : PositiveLayerWidth) (L : ℝ) :
    ∀ windows : List (ClockWindow data),
      clockWordProduct selection d epsilon tau L windows =
        (ENNReal.ofReal (2 * L) * ENNReal.ofReal (tau.1 : ℝ) *
          HardSphere.collisionSphereMeasure d Set.univ *
          volume (Metric.closedBall (0 : Velocity d) L)) ^
            ordinaryClockCount selection windows *
        ((clockGainExponents selection windows).map (fun u =>
          ENNReal.ofReal (2 * L) * ENNReal.ofReal (2 * epsilon ^ u) *
            HardSphere.collisionSphereMeasure d Set.univ *
            volume (Metric.closedBall (0 : Velocity d) L))).prod := by
  induction selection with
  | leaf data wf =>
      intro windows
      simp only [clockWordProduct, clockGainExponents, ordinaryClockCount,
        pow_zero, List.map_nil, List.prod_nil, one_mul]
  | normalKeep deletion shape free next ih =>
      intro windows
      cases owned : firstOwnedClockWindow _ deletion.sourceWellFormed deletion.site.atom windows with
      | none =>
          simp only [clockWordProduct, keptClockCoefficient, clockGainExponents,
            ordinaryClockCount, owned, ih, pow_succ]
          exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm
      | some pair =>
          simp only [clockWordProduct, keptClockCoefficient, clockGainExponents,
            ordinaryClockCount, owned, ih, List.map_cons, List.prod_cons]
          exact mul_left_comm _ _ _
  | collisionKeep path site kind shape free next ih =>
      intro windows
      cases owned : firstOwnedClockWindow _ path site windows with
      | none =>
          simp only [clockWordProduct, keptClockCoefficient, clockGainExponents,
            ordinaryClockCount, owned, ih, pow_succ]
          exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm
      | some pair =>
          simp only [clockWordProduct, keptClockCoefficient, clockGainExponents,
            ordinaryClockCount, owned, ih, List.map_cons, List.prod_cons]
          exact mul_left_comm _ _ _
  | normalSelect deletion shape free next ih =>
      intro windows
      exact ih (survivingClockWindows _ deletion.sourceWellFormed deletion.site.atom windows)
  | collisionSelect path site kind shape free next ih =>
      intro windows
      exact ih (survivingClockWindows _ path site windows)
  | sameSideTwo deletion shape sameSide free next ih =>
      intro windows
      exact ih (survivingClockWindows _ deletion.sourceWellFormed deletion.site.atom windows)
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed free next ih =>
      intro windows
      exact ih (survivingClockWindows _ deletion.sourceWellFormed deletion.site.atom windows)

/-- Apply the existing dimension-only native-coefficient threshold to
exactly the consumed exponents. The ordinary tau factor remains explicit;
no leaf factor or inverse epsilon is inserted or absorbed into this estimate. -/
theorem clockWordProduct_le_ordinary_mul_log_power
    {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (selection : Selection tree) {d : ℕ} (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ Real.exp (-(max 1
      (4 * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (euclideanBallVolumeConstant d).toReal))))
    (tau : PositiveLayerWidth) (Cv : ℝ) (windows : List (ClockWindow data)) :
    let gains := clockGainExponents selection windows
    let L := |Real.log epsilon| ^ Cv
    clockWordProduct selection d epsilon tau L windows ≤
      (ENNReal.ofReal (2 * L) * ENNReal.ofReal (tau.1 : ℝ) *
        HardSphere.collisionSphereMeasure d Set.univ *
        volume (Metric.closedBall (0 : Velocity d) L)) ^
          ordinaryClockCount selection windows *
      ENNReal.ofReal (epsilon ^ gains.sum *
        |Real.log epsilon| ^ ((gains.length : ℝ) * (((d : ℝ) + 1) * Cv + 1))) := by
  intro gains L
  rw [clockWordProduct_eq_ordinary_mul_gains]
  apply mul_le_mul' le_rfl
  have bound := clock_coefficient_prod_le_log_power hd he hsmall gains.length
    (fun i => gains[i.val]) Cv
  rw [Fin.prod_univ_fun_getElem gains (fun u =>
    ENNReal.ofReal (2 * |Real.log epsilon| ^ Cv) *
      ENNReal.ofReal (2 * epsilon ^ u) *
      HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall (0 : Velocity d) (|Real.log epsilon| ^ Cv))),
    Fin.sum_univ_getElem] at bound
  exact bound

end

end Boltzmann.Estimates.ActualClockWordLogGain

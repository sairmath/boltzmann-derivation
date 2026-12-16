module

public import Boltzmann.HardSphere.AlexanderExtendedSemigroup
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Exact nonnegative fiber-summing operators on regular realizations

Equation (3.4) sums over every actual preimage, not a chosen inverse. The
regular-domain interface can support that definition without requesting
an impossible physical certificate at every exceptional state. The
composition proof reindexes by the actual intermediate phase state and
retains all multiplicities. For the invariant E-flow representative this
gives the nonnegative operator semigroup in Proposition 4.5(3).

This is an algebraic nonnegative-series result. It does not assert the
measurability, signed-series integrability, or integral-preservation
statement in Proposition 4.5(4), nor transfer this pointwise fiber operator
to another raw representative merely from almost-everywhere equality.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open scoped ENNReal NNReal

/-- The exact fiber sum of a nonnegative function under an arbitrary map.
Different preimages remain different summation indices. -/
def phaseFiberSumENNReal {X Y : Type*} (H : X → Y) (f : X → ℝ≥0∞) (y : Y) : ℝ≥0∞ :=
  ∑' x : {x : X // H x = y}, f x.1

/-- Every preimage of a composition corresponds to its actual intermediate
state and its preimage under the first map. Neither map need be injective. -/
def phaseFiberCompositionEquiv {X Y Z : Type*} (F : X → Y) (G : Y → Z) (z : Z) :
    {x : X // G (F x) = z} ≃
      (Σ y : {y : Y // G y = z}, {x : X // F x = y.1}) where
  toFun x := ⟨⟨F x.1, x.2⟩, ⟨x.1, rfl⟩⟩
  invFun p := ⟨p.2.1, (congrArg G p.2.2).trans p.1.2⟩
  left_inv x := rfl
  right_inv := by
    rintro ⟨⟨y, hy⟩, ⟨x, hx⟩⟩
    dsimp at hx
    subst y
    rfl

/-- Nonnegative summation over actual fibers respects composition by a
genuine equivalence of carriers and the unrestricted ENNReal sigma sum. -/
theorem phaseFiberSumENNReal_comp {X Y Z : Type*}
    (F : X → Y) (G : Y → Z) (f : X → ℝ≥0∞) (z : Z) :
    phaseFiberSumENNReal (G ∘ F) f z =
      phaseFiberSumENNReal G (phaseFiberSumENNReal F f) z := by
  unfold phaseFiberSumENNReal
  calc
    (∑' x : {x : X // (G ∘ F) x = z}, f x.1) =
        ∑' p : (Σ y : {y : Y // G y = z}, {x : X // F x = y.1}), f p.2.1 :=
      ((phaseFiberCompositionEquiv F G z).symm.tsum_eq (fun x => f x.1)).symm
    _ = _ := ENNReal.tsum_sigma' _

/-- The identity map's literal fiber sum contains precisely the target
point, including when the ambient carrier is not countable. -/
theorem phaseFiberSumENNReal_id {X : Type*} (f : X → ℝ≥0∞) (x : X) :
    phaseFiberSumENNReal id f x = f x := by
  unfold phaseFiberSumENNReal
  rw [tsum_eq_single (⟨x, rfl⟩ : {y : X // id y = x})]
  intro y hy
  exact False.elim (hy (Subtype.ext y.2))

/-- Equation (3.4)'s exact nonnegative operator for a regular realization,
using its explicit raw representative and no total-certified interface. -/
def ModifiedDynamicsRegularRealization.flowOperatorENNReal
    {d N : ℕ} {ε : ℝ} {Pro : ModifiedGoverningProperty d N ε}
    (realization : ModifiedDynamicsRegularRealization ε Pro) (t : ℝ≥0)
    (f : Boltzmann.Configuration d N → ℝ≥0∞) :
    Boltzmann.Configuration d N → ℝ≥0∞ :=
  phaseFiberSumENNReal (realization.flowMap t) f

/-- The regular realization's nonnegative operator is the identity at
time zero, even on the raw stationary exceptional fallback. -/
theorem ModifiedDynamicsRegularRealization.flowOperatorENNReal_zero
    {d N : ℕ} {ε : ℝ} {Pro : ModifiedGoverningProperty d N ε}
    (realization : ModifiedDynamicsRegularRealization ε Pro)
    (f : Boltzmann.Configuration d N → ℝ≥0∞) :
    realization.flowOperatorENNReal 0 f = f := by
  funext Z
  have hz : realization.flowMap 0 = id := by
    funext Y
    exact realization.trajectory_zero Y
  simp only [flowOperatorENNReal, hz, phaseFiberSumENNReal_id]

/-- The invariant actual E-flow has the exact nonnegative fiber-summing
operator semigroup. All intermediate states and all distinct preimages
are counted; no global injectivity or measure-preservation input is used. -/
theorem alexanderExtendedInvariantFlowOperatorENNReal_add
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (s t : ℝ≥0)
    (f : Boltzmann.Configuration d N → ℝ≥0∞) :
    let realization := alexanderExtendedInvariantRegularRealization (N := N) hd hε
    realization.flowOperatorENNReal (t + s) f =
      realization.flowOperatorENNReal t (realization.flowOperatorENNReal s f) := by
  let realization := alexanderExtendedInvariantRegularRealization (N := N) hd hε
  have hcomp : realization.flowMap (t + s) = realization.flowMap t ∘ realization.flowMap s := by
    funext Z
    exact alexanderExtendedInvariantFlowMap_add hd hε s t Z
  change phaseFiberSumENNReal (realization.flowMap (t + s)) f =
    phaseFiberSumENNReal (realization.flowMap t)
      (phaseFiberSumENNReal (realization.flowMap s) f)
  rw [hcomp]
  funext Z
  exact phaseFiberSumENNReal_comp _ _ _ Z

end Boltzmann.HardSphere

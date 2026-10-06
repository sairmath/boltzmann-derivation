module

public import Boltzmann.HardSphere.AlexanderExtendedFiniteFibers
public import Boltzmann.HardSphere.AlexanderRegularTransfer
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# The actual signed E fiber operator and its semigroup

The actual physical backward-word theorem makes every E fiber finite.
Consequently the signed series in equation (3.4) is summable for EVERY
real function and EVERY target, without an integrability or summability
premise. Composition is proved using the genuine intermediate-state
equivalence, preserving all multiplicities of the two maps.

These are algebraic statements for the same invariant physical raw flow
representative used by the finite-fiber theorem. Measurability and the
integral-preservation theorem are separate obligations, not inferred here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open scoped NNReal

/-- The signed version of the literal all-preimage sum in equation (3.4).
No inverse is selected and no distinct preimages are identified. -/
def phaseFiberSumReal {X Y : Type*} (H : X → Y) (f : X → ℝ) (y : Y) : ℝ :=
  ∑' x : {x : X // H x = y}, f x.1

/-- Finite actual fibers imply signed summability, with no restriction on
the values of the input function. -/
theorem summable_phaseFiber_of_finite {X Y : Type*} (H : X → Y)
    (finite : ∀ y, {x | H x = y}.Finite) (f : X → ℝ) (y : Y) :
    Summable (fun x : {x : X // H x = y} => f x.1) :=
  (finite y).summable f

/-- Signed fiber sums respect composition when the actual two maps have
finite fibers. The proof reindexes by the actual intermediate state. -/
theorem phaseFiberSumReal_comp {X Y Z : Type*}
    (F : X → Y) (G : Y → Z)
    (finiteF : ∀ y, {x | F x = y}.Finite)
    (finiteG : ∀ z, {y | G y = z}.Finite)
    (f : X → ℝ) (z : Z) :
    phaseFiberSumReal (G ∘ F) f z =
      phaseFiberSumReal G (phaseFiberSumReal F f) z := by
  letI : Finite {y : Y // G y = z} := (finiteG z).to_subtype
  letI (y : {y : Y // G y = z}) : Finite {x : X // F x = y.1} :=
    (finiteF y.1).to_subtype
  have summable : Summable
      (fun p : (Σ y : {y : Y // G y = z}, {x : X // F x = y.1}) => f p.2.1) :=
    Summable.of_finite
  unfold phaseFiberSumReal
  calc
    (∑' x : {x : X // (G ∘ F) x = z}, f x.1) =
        ∑' p : (Σ y : {y : Y // G y = z}, {x : X // F x = y.1}), f p.2.1 :=
      ((phaseFiberCompositionEquiv F G z).symm.tsum_eq (fun x => f x.1)).symm
    _ = _ := summable.tsum_sigma

/-- The identity has exactly its target as preimage, also for signed sums
on arbitrary ambient carriers. -/
theorem phaseFiberSumReal_id {X : Type*} (f : X → ℝ) (x : X) :
    phaseFiberSumReal id f x = f x := by
  unfold phaseFiberSumReal
  rw [tsum_eq_single (⟨x, rfl⟩ : {y : X // id y = x})]
  intro y hy
  exact False.elim (hy (Subtype.ext y.2))

/-- The source signed transfer operator of an explicitly chosen regular
raw representative. Physical certificates are required only on its
regular domain, not on exceptional singular initial states. -/
def ModifiedDynamicsRegularRealization.flowOperatorReal
    {d N : ℕ} {ε : ℝ} {Pro : ModifiedGoverningProperty d N ε}
    (realization : ModifiedDynamicsRegularRealization ε Pro) (t : ℝ≥0)
    (f : Boltzmann.Configuration d N → ℝ) : Boltzmann.Configuration d N → ℝ :=
  phaseFiberSumReal (realization.flowMap t) f

/-- The signed regular-domain operator is exactly the identity at zero. -/
theorem ModifiedDynamicsRegularRealization.flowOperatorReal_zero
    {d N : ℕ} {ε : ℝ} {Pro : ModifiedGoverningProperty d N ε}
    (realization : ModifiedDynamicsRegularRealization ε Pro)
    (f : Boltzmann.Configuration d N → ℝ) :
    realization.flowOperatorReal 0 f = f := by
  funext Z
  have hz : realization.flowMap 0 = id := by
    funext Y
    exact realization.trajectory_zero Y
  simp only [flowOperatorReal, hz, phaseFiberSumReal_id]

/-- The source E signed series is summable at every time and target for
every real input function. Its proof uses physical finite fibers, not an
added summability assumption or a convention for divergent sums. -/
theorem summable_alexanderExtendedInvariantFlow_fiber
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (t : ℝ≥0)
    (f : Boltzmann.Configuration d N → ℝ) (W : Boltzmann.Configuration d N) :
    Summable (fun Z : {Z : Boltzmann.Configuration d N //
      (alexanderExtendedInvariantRegularRealization hd hε).flowMap t Z = W} => f Z.1) :=
  summable_phaseFiber_of_finite _ (finite_fiber_alexanderExtendedInvariantFlow hd hε t) f W

/-- The actual E flow has the signed all-preimage operator semigroup from
Alexander.tex (3). All true fibers and their multiplicities are retained;
no measurability, injectivity or measure-preservation premise is inserted. -/
theorem alexanderExtendedInvariantFlowOperatorReal_add
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (s t : ℝ≥0)
    (f : Boltzmann.Configuration d N → ℝ) :
    let realization := alexanderExtendedInvariantRegularRealization (N := N) hd hε
    realization.flowOperatorReal (t + s) f =
      realization.flowOperatorReal t (realization.flowOperatorReal s f) := by
  let realization := alexanderExtendedInvariantRegularRealization (N := N) hd hε
  have hcomp : realization.flowMap (t + s) = realization.flowMap t ∘ realization.flowMap s := by
    funext Z
    exact alexanderExtendedInvariantFlowMap_add hd hε s t Z
  change phaseFiberSumReal (realization.flowMap (t + s)) f =
    phaseFiberSumReal (realization.flowMap t) (phaseFiberSumReal (realization.flowMap s) f)
  rw [hcomp]
  funext W
  exact phaseFiberSumReal_comp _ _
    (finite_fiber_alexanderExtendedInvariantFlow hd hε s)
    (finite_fiber_alexanderExtendedInvariantFlow hd hε t) f W

end Boltzmann.HardSphere

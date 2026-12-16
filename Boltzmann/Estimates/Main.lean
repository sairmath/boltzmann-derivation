module

public import Boltzmann.Basic.Definition16Sequences
public import Boltzmann.Kinetic.StandingBound
public import Boltzmann.Molecule.CumulantFormula
public import Boltzmann.Molecule.Proposition325GlobalFClassEnumerationObstruction

/-!
# The shared context and the three main estimates of Section 6

Section 6 reduces Theorem 1 to Proposition 3.25 together with three estimates,
Propositions 6.1, 6.2 and 6.3, on the quantities `f^A`, `E_H`, `Err^1`, `Err^2`
and `f^err` that Proposition 3.25 produces.  This file states those three
estimates.

The point of the shared context is that the four inputs must speak about the
*same* objects.  Nothing prevents four independently written specifications
from quantifying over four unrelated packages of data, and an assembly built
from those would prove nothing.  `MainEstimateContext` therefore owns one
`Proposition325Dependencies`, one class enumeration, one integral realization,
one parameter block and one Boltzmann solution, and all four specifications are
predicates on it.

## What is stated and what is not

The three estimates are stated exactly as printed, including the conditional
form of Proposition 6.2: the source assumes (6.1)-(6.2) at every earlier layer
before concluding (6.3)-(6.4), and that hypothesis is a visible argument of the
predicate rather than dropped.  Dropping it would make the specification
stronger than the source's proposition, which is the direction that must never
happen silently.  The one lemma below discharges it from Proposition 6.1 at all
layers, which is where the assembly gets it.

The page-62 assembly itself -- Theorem 1 from Proposition 3.25 and these three
-- is *not* proved here.  It needs the iteration of the layer error (3.19), the
`L¹` theory of finite tensor products, and the measure of the excluded overlap
domain, none of which is available yet.  No statement in this file claims it.

## The constants of (1.31)

Equation (6.3) uses the fourteenth member of the sequence `(C*_1, ..., C*_15)`
fixed in Definition 1.6(2).  The source's condition on that sequence is
`C*_{j+1} >> (a suitable function of C*_j)`, and the function is not named, so
the condition as printed is not a formalizable inequality.  The sequence is
therefore carried as a parameter with the one property the estimates actually
use, positivity, and the growth condition is not asserted.  The indices are
one-based, matching both the source and the particle-label convention of
`Boltzmann.Molecule`.

## Signed norms

`(f^A)^rem` in (6.2) is a difference of densities and takes both signs, so its
`Bol` norm is the signed one of equation (1.15), which carries the absolute
value inside the supremum.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Kinetic Boltzmann.Molecule
open scoped ENNReal NNReal

noncomputable section

/-- The exponent `3^{-d-2}` shared by equations (6.3) and (6.5). -/
def mainEstimateBaseExponent (d : ℕ) : ℝ :=
  (3 : ℝ) ^ (-((d : ℝ) + 2))

theorem mainEstimateBaseExponent_pos (d : ℕ) : 0 < mainEstimateBaseExponent d :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- The shared context of the four main inputs.

Every field is an object the source already fixes: the parameter block of
Definition 1.6 and Proposition 3.25, the Theorem-1 weight, the constant
sequence of (1.31), the Boltzmann solution, and the Section 4-5 quantities with
their finite class enumerations and integral realizations. -/
structure MainEstimateContext (d : ℕ) where
  /-- Definition 1.6 and Proposition 3.25 parameters: `epsilon`, `L`, `tau`,
  `A_ell`, `Lambda_ell`, `Gamma`. -/
  parameters : Proposition325Parameters
  /-- The parameter block is the one for this dimension. -/
  dimension_compatible : parameters.DimensionCompatible d
  /-- The weight `beta` of Theorem 1, from which `beta_ell` is built. -/
  beta : ℝ
  beta_positive : 0 < beta
  /-- The one-based constant sequence `C*_1, ..., C*_15` of equation (1.31). -/
  Cstar : ℕ → ℝ
  /-- The only property of that sequence used by the estimates below. -/
  Cstar_positive : ∀ j, 1 ≤ j → j ≤ 15 → 0 < Cstar j
  /-- The Boltzmann solution `f` of Theorem 1. -/
  solution : TimeDependentDensity d
  /-- The Section 4-5 quantities: `f^A`, its equation-(3.16) expansion error
  `f^{A,err}`, `E_H`, `Err`, `Err^1`, `Err^2`, `f^err`, and the correlation
  functions. The distinct equation-(6.1) remainder is defined below. -/
  data : Proposition325Dependencies d parameters
  /-- Finite enumerations of the five Definition 3.20 class families. -/
  classes : Proposition325ClassEnumerations parameters
  /-- Definition 3.23 realizations on those classes. -/
  integrals : Proposition325IntegralRealizations d parameters data.fA classes

namespace MainEstimateContext

variable {d : ℕ} (ctx : MainEstimateContext d)

/-- The layer count `L`. -/
abbrev layerCount : ℕ := ctx.parameters.L

/-- The time `ell * tau`, as a real number. -/
def time (ell : ℕ) : ℝ :=
  ((ctx.parameters.layerTime ell : ℝ≥0) : ℝ)

/-- The weight `beta_ell` of equation (1.34) at this context's `beta`. -/
def weight (ell : ℕ) : ℝ :=
  Boltzmann.layerBeta ctx.parameters.L ctx.beta ell

/-- The exponent `theta_ell` of equation (1.34). -/
def exponent (ell : ℕ) : ℝ :=
  Boltzmann.layerTheta ctx.parameters.L d ell

/-- The equation-(6.1) remainder is the difference between the recursive
approximation and the Boltzmann solution at this layer. It is distinct from
`ctx.data.fAError`, the expansion error of equation (3.16). -/
def proposition61Remainder (ell : ℕ) : Boltzmann.PhasePoint d → ℝ :=
  fun z => ctx.data.fA (ctx.parameters.layerTime ell) z -
    (ctx.solution (ctx.time ell) z).toReal

theorem layerCount_positive : 0 < ctx.layerCount :=
  ctx.parameters.L_positive

/-- The weights of (1.34) are positive up to the last layer. -/
theorem weight_pos {ell : ℕ} (h : ell ≤ ctx.layerCount) : 0 < ctx.weight ell :=
  Boltzmann.layerBeta_pos h ctx.beta_positive

/-- The exponents of (1.34) are positive up to the last layer. -/
theorem exponent_pos {ell : ℕ} (h : ell ≤ ctx.layerCount) :
    0 < ctx.exponent ell :=
  Boltzmann.layerTheta_pos h d

/-- The weights decrease across the layers, which is the direction Section 14
uses them in. -/
theorem weight_anti {i j : ℕ} (h : i ≤ j) : ctx.weight j ≤ ctx.weight i :=
  Boltzmann.layerBeta_anti h ctx.beta_positive.le

/-- The exponents decrease across the layers. -/
theorem exponent_anti {i j : ℕ} (h : i ≤ j) :
    ctx.exponent j ≤ ctx.exponent i :=
  Boltzmann.layerTheta_anti h d

end MainEstimateContext

/-! ## Proposition 3.25 over the shared context -/

/-- Proposition 3.25 read on the shared context.

This is the source's formula-and-estimate package applied to the context's own
data, which is what makes it refer to the same objects as the three estimates
below. -/
abbrev Proposition325Data {d : ℕ} (ctx : MainEstimateContext d) : Prop :=
  Proposition325Formulae ctx.data ctx.classes ctx.integrals

/-! ## Proposition 6.1 -/

/-- Equations (6.1) and (6.2) at one layer.

(6.1) says the approximation splits as the Boltzmann solution plus its
canonical difference, and (6.2) bounds that difference in `Bol_{beta_ell}`
by `epsilon^{theta_ell}`. The equation-(3.16) `f^{A,err}` remains a separate
field of the Proposition-3.25 data.
The solution is extended nonnegative and the approximation is real, so the
equation is read on real values. -/
def Proposition61At {d : ℕ} (ctx : MainEstimateContext d) (ell : ℕ) : Prop :=
  (∀ z : Boltzmann.PhasePoint d,
      ctx.data.fA (ctx.parameters.layerTime ell) z =
        (ctx.solution (ctx.time ell) z).toReal +
          ctx.proposition61Remainder ell z) ∧
    bolNormReal (ctx.weight ell)
        (ctx.proposition61Remainder ell) ≤
      ENNReal.ofReal (ctx.parameters.epsilon ^ ctx.exponent ell)

/-- **Proposition 6.1.**  The approximation `f^A` is a Boltzmann solution up to
an error that is small in `Bol_{beta_ell}`, at every layer. -/
def Proposition61Bounds {d : ℕ} (ctx : MainEstimateContext d) : Prop :=
  ∀ ell : ℕ, ell ≤ ctx.layerCount → Proposition61At ctx ell

/-! ## Proposition 6.2 -/

/-- Equation (6.3): the cumulant `E_H` at layer `ell` is small in `L¹` for every
nonempty `H`, with a gain in `|H|` governed by `C*_14`. -/
def Proposition62CumulantBound {d : ℕ} (ctx : MainEstimateContext d)
    (ell : ℕ) : Prop :=
  ∀ H : Finset ℕ, H.Nonempty →
    labelConfigurationL1Norm
        (ctx.data.cumulant H (ctx.parameters.layerTime ell)) ≤
      ENNReal.ofReal (ctx.parameters.epsilon ^
        (mainEstimateBaseExponent d + (ctx.Cstar 14)⁻¹ * (H.card : ℝ)))

/-- Equation (6.4): the first layer error is bounded by `tau^{Lambda_ell/10}`,
on the range of particle numbers Proposition 3.25 controls at layer `ell`. -/
def Proposition62ErrorBound {d : ℕ} (ctx : MainEstimateContext d)
    (ell : ℕ) : Prop :=
  ∀ s : ℕ, 1 ≤ s → s ≤ ctx.parameters.A ell →
    paperConfigurationL1Norm
        (ctx.data.errorOne s (ctx.parameters.layerTime ell)) ≤
      ENNReal.ofReal (((ctx.parameters.tau.1 : ℝ≥0) : ℝ) ^
        ((ctx.parameters.Lambda ell : ℝ) / 10))

/-- The conclusion of Proposition 6.2 at one layer. -/
def Proposition62At {d : ℕ} (ctx : MainEstimateContext d) (ell : ℕ) : Prop :=
  Proposition62CumulantBound ctx ell ∧ Proposition62ErrorBound ctx ell

/-- **Proposition 6.2.**

The source's hypothesis is carried: (6.3) and (6.4) at layer `ell` are asserted
only under (6.1)-(6.2) at every strictly earlier layer, which is the printed
condition "with `ell` replaced by any `ell' <= ell - 1`".  Asserting the
conclusion without it would be a stronger statement than the source's. -/
def Proposition62Bounds {d : ℕ} (ctx : MainEstimateContext d) : Prop :=
  ∀ ell : ℕ, 1 ≤ ell → ell ≤ ctx.layerCount →
    (∀ ell' : ℕ, ell' < ell → Proposition61At ctx ell') →
      Proposition62At ctx ell

/-- Proposition 6.1 at all layers discharges the hypothesis of Proposition 6.2.

This is where the conditionality is removed, and it is removed by supplying the
condition rather than by weakening the statement. -/
theorem Proposition62Bounds.of_proposition61 {d : ℕ}
    {ctx : MainEstimateContext d} (h61 : Proposition61Bounds ctx)
    (h62 : Proposition62Bounds ctx) {ell : ℕ} (hone : 1 ≤ ell)
    (hL : ell ≤ ctx.layerCount) : Proposition62At ctx ell :=
  h62 ell hone hL fun _ hlt ↦ h61 _ (le_trans hlt.le hL)

/-! ## Proposition 6.3 -/

/-- **Proposition 6.3**, equation (6.5): the truncation error at the final time
is bounded by `epsilon^{3^{-d-2}}`, on the range `1 <= s <= A_L`. -/
def Proposition63Bounds {d : ℕ} (ctx : MainEstimateContext d) : Prop :=
  ∀ s : ℕ, 1 ≤ s → s ≤ ctx.parameters.A ctx.layerCount →
    paperConfigurationL1Norm (ctx.data.truncationError s) ≤
      ENNReal.ofReal (ctx.parameters.epsilon ^ mainEstimateBaseExponent d)

/-! ## The four inputs together -/

/-- The four load-bearing inputs of the page-62 assembly, over one context.

Bundling them changes nothing logically; it records that the assembly consumes
exactly these four and that they share their data.  No theorem in this
development derives a conclusion from this structure: the assembly is not
proved here. -/
structure MainEstimates {d : ℕ} (ctx : MainEstimateContext d) : Prop where
  proposition325 : Proposition325Data ctx
  proposition61 : Proposition61Bounds ctx
  proposition62 : Proposition62Bounds ctx
  proposition63 : Proposition63Bounds ctx

namespace MainEstimates

variable {d : ℕ} {ctx : MainEstimateContext d}

/-- Proposition 6.2's conclusion, with its hypothesis already discharged from
Proposition 6.1. -/
theorem proposition62At (estimates : MainEstimates ctx) {ell : ℕ}
    (hone : 1 ≤ ell) (hL : ell ≤ ctx.layerCount) : Proposition62At ctx ell :=
  Proposition62Bounds.of_proposition61 estimates.proposition61
    estimates.proposition62 hone hL

/-- The cumulant bound (6.3) at any layer of the range. -/
theorem cumulantBound (estimates : MainEstimates ctx) {ell : ℕ}
    (hone : 1 ≤ ell) (hL : ell ≤ ctx.layerCount) :
    Proposition62CumulantBound ctx ell :=
  (estimates.proposition62At hone hL).1

/-- The layer error bound (6.4) at any layer of the range. -/
theorem errorBound (estimates : MainEstimates ctx) {ell : ℕ}
    (hone : 1 ≤ ell) (hL : ell ≤ ctx.layerCount) :
    Proposition62ErrorBound ctx ell :=
  (estimates.proposition62At hone hL).2

end MainEstimates

/-! ## The context is uninhabited under the class-enumeration obstruction -/

/-- **Every theorem quantified over a `MainEstimateContext` is vacuous once a
single admissible `F` representative with a nonempty root carrier exists.**

`Boltzmann.Molecule.not_proposition325ClassEnumerations_of_nonemptyFRepresentative`
shows that the Definition-3.20 `F` quotient is infinite in that situation, so no
finite enumeration of it exists.  The context carries such an enumeration as a
field, so the context itself cannot exist either.

This is recorded because the consequence is otherwise invisible.  The page-62
estimates, and everything else stated for a `ctx : MainEstimateContext d`, are
conditional on a structure that the development itself proves impossible under a
hypothesis the source's own setting satisfies: equation (3.17) sums over
molecules with `r(M) = H`, and the interesting case is `H` nonempty.

The defect is in the quotient, not in the estimates.  It is not caused by
relabeling *non-root* particles: `LabeledMoleculeIso` requires only the root
labels to be preserved, so a non-root relabeling produces the same class.  The
sequence exhibited by the obstruction moves a *root* label to a fresh natural
number, and the classes it produces have pairwise different root-label sets --
`Boltzmann.Molecule.classRootLabelSet_globalFClassSequence_injective` says
exactly that.  So the infinitude lives entirely in the root labels, and the
repair is to enumerate one fixed root fibre at a time, which is what equation
(3.17) sums over anyway.  No estimate is weakened. -/
theorem not_mainEstimateContext_of_nonemptyFRepresentative {d : ℕ}
    (ctx : MainEstimateContext d)
    (ell : PositiveCumulantLayerIndex ctx.parameters.L)
    (M : LabeledMolecule)
    (hM : MoleculeData.IsFRepresentative (ctx.parameters.fParameters ell) M)
    (hroot : (M.labels.rootLabelSet M.data.layers).Nonempty) : False :=
  not_proposition325ClassEnumerations_of_nonemptyFRepresentative
    ctx.parameters ell M hM hroot ctx.classes

end

end Boltzmann.Estimates

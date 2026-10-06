module

public import Boltzmann.HardSphere.Definition514FullAssociatedCoordinates
public import Mathlib.Data.ENNReal.BigOperators

/-!
# The literal Definition-7.3 prefactor across actual full components

Locked source: arXiv:2408.07818v3, Definition 7.3(4), equation (7.6),
printed p. 64, and the actual complete-component decomposition preceding
(5.58), used in (5.61), printed pp. 52--53.

Under explicit ORIGINAL fullness, the Definition-7.3 integer exponent is
additive over all actual residual/single-root parts. The proof derives the
particle-line count from the genuine component-line dependent-sum
equivalence, and uses the existing full-molecule edge-minus-two-atoms
identity on the original molecule and each proved-full component.

For positive epsilon, the literal REAL prefactor is the product of the
literal component prefactors; the same identity holds after ofReal.
These are Definition-7.3 star-edge/atom exponents, NOT Definition-3.23
nonroot-line exponents. Integer subtraction, dimension-zero conventions,
empty ends and empty parts are unchanged. No zero/negative-epsilon product
law, measure identity, integral factorization, Delta identification or
physical-indicator equality is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators ENNReal

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

attribute [local instance 100] Fintype.ofFinite

/-- The literal integer exponent in (7.6) is additive over the actual
full component parts. Only source fullness is an explicit hypothesis. -/
theorem definition514FullAssociatedEpsilonExponent_eq_sum
    (hfull : M.1.data.IsFull) (d : ℕ) :
    definition73AssociatedEpsilonExponent d M.1.data.incidence =
      ∑ part : Option (Definition514SingleRoot M Hprev),
        definition73AssociatedEpsilonExponent d
          (definition514ComponentPart M Hprev part).data.incidence := by
  have lineCounts : M.1.data.incidence.particleLineNumber =
      ∑ part : Option (Definition514SingleRoot M Hprev),
        (definition514ComponentPart M Hprev part).data.incidence.particleLineNumber := by
    simpa only [RawIncidence.particleLineNumber, RawIncidence.lineFinset,
      Finset.card_univ, Fintype.card_sigma] using
      (Fintype.card_congr (definition514ComponentLinesEquiv M Hprev)).symm
  have integerCounts : (M.1.data.incidence.particleLineNumber : ℤ) =
      ∑ part : Option (Definition514SingleRoot M Hprev),
        ((definition514ComponentPart M Hprev part).data.incidence.particleLineNumber : ℤ) := by
    exact_mod_cast lineCounts
  calc
    _ = -((d - 1 : ℕ) : ℤ) * (M.1.data.incidence.particleLineNumber : ℤ) :=
      definition73AssociatedEpsilonExponent_eq_particleLines_of_full
        d M.1.data M.1.wellFormed hfull
    _ = ∑ part : Option (Definition514SingleRoot M Hprev),
        -((d - 1 : ℕ) : ℤ) *
          ((definition514ComponentPart M Hprev part).data.incidence.particleLineNumber : ℤ) := by
      rw [integerCounts, Finset.mul_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro part _
      exact (definition73AssociatedEpsilonExponent_eq_particleLines_of_full d
        (definition514ComponentPart M Hprev part).data
        (definition514ComponentPart M Hprev part).wellFormed
        (definition514ComponentPart_isFull M Hprev hfull part)).symm

/-- For positive epsilon, the ORIGINAL real (7.6) prefactor is exactly
the product of the actual component (7.6) prefactors. -/
theorem definition514FullAssociatedEpsilonFactor_eq_prod
    (hfull : M.1.data.IsFull) (d : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    definition73AssociatedEpsilonFactor d M.1.data.incidence epsilon =
      ∏ part : Option (Definition514SingleRoot M Hprev),
        definition73AssociatedEpsilonFactor d
          (definition514ComponentPart M Hprev part).data.incidence epsilon := by
  unfold definition73AssociatedEpsilonFactor
  rw [definition514FullAssociatedEpsilonExponent_eq_sum M Hprev hfull d]
  let exponent (part : Option (Definition514SingleRoot M Hprev)) :=
    definition73AssociatedEpsilonExponent d
      (definition514ComponentPart M Hprev part).data.incidence
  have powers (indices : Finset (Option (Definition514SingleRoot M Hprev))) :
      epsilon ^ (∑ part ∈ indices, exponent part) =
        ∏ part ∈ indices, epsilon ^ exponent part := by
    induction indices using Finset.induction with
    | empty => simp
    | @insert part indices absent inductionHypothesis =>
        rw [Finset.sum_insert absent, Finset.prod_insert absent,
          zpow_add₀ hepsilon.ne', inductionHypothesis]
  exact powers Finset.univ

/-- The literal ofReal prefactor in the existing regular lower integral
factors without sign changes or an inserted absolute value. -/
theorem definition514FullAssociatedEpsilonFactor_ofReal_eq_prod
    (hfull : M.1.data.IsFull) (d : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M.1.data.incidence epsilon) =
      ∏ part : Option (Definition514SingleRoot M Hprev),
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (definition514ComponentPart M Hprev part).data.incidence epsilon) := by
  rw [definition514FullAssociatedEpsilonFactor_eq_prod M Hprev hfull d hepsilon]
  apply ENNReal.ofReal_prod_of_nonneg
  intro part _
  exact le_of_lt (zpow_pos hepsilon
    (definition73AssociatedEpsilonExponent d
      (definition514ComponentPart M Hprev part).data.incidence))

end

end Boltzmann.HardSphere

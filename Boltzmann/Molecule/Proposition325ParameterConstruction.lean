module

public import Boltzmann.Molecule.CumulantFormula

/-!
# Proposition-3.25 parameter and initial-law constructors

This module constructs the fixed-scale `Proposition325Parameters` shell and
projects the initial-law data already present in a Section-4--5 dependency
package.  The declarations are Lean-derived constructors, not verbatim paper
existence statements.

The direct map has three parts.  First,
`Proposition325Dependencies.toInitialLaw` projects Definition 1.3 and equation
(1.7), printed page 5: the one-particle density, its real realization, and the
initial sector law are copied from the supplied dependency package.  Second,
the positive-time specialization realizes only the selected-time identity
`tau = t / L` from Definition 1.6(1), equation (1.30), printed page 13.  It
does not prove a subdivision of an interval.  Third, the fixed-scale
constructor realizes the fixed scalar data of Definition 1.6(2)--(3) and the
exact recurrence content of equation (1.32), printed page 14:
`Lambda_ell = A_ell^(10*d)` and
`A_(ell-1) = Lambda_ell^(10*d)`.

Equation (1.32) prints the terminal cap as the real number
`A_L = |log epsilon|`, whereas the Lean structure uses natural cardinality
caps.  The constructor therefore sets `A_L = floor |log epsilon|` in `Nat`
and proves the exact range equivalence
`s <= A_L <-> (s : Real) <= |log epsilon|`.  This is an explicit Lean
refinement of the paper's real cap, not a claim that the natural and real
values are definitionally equal.

The declarations take `L`, epsilon, `Gamma`, and a positive `Cstar` scalar
after they have been chosen.  They assign no quantitative meaning to the
qualitative hierarchies in equations (1.31) or (1.33), prove none of the
paper's allowed-dependency claims, and do not establish equation (1.34).
They construct no Section-4--5 data, original-flow witness, positive-time
family, analytic input, Formulae/enumeration package, Proposition 5.18
estimate, `B0` consequence, zero boundary, or Theorem 1 conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open scoped NNReal

noncomputable section

private def definition16CapStep (d a : ℕ) : ℕ :=
  (a ^ (10 * d)) ^ (10 * d)

private def definition16ParticleCap
    (d L : ℕ) (epsilon : ℝ) (ell : ℕ) : ℕ :=
  (definition16CapStep d)^[L - ell] ⌊|Real.log epsilon|⌋₊

private theorem definition16ParticleCap_terminal
    (d L : ℕ) (epsilon : ℝ) :
    definition16ParticleCap d L epsilon L = ⌊|Real.log epsilon|⌋₊ := by
  simp [definition16ParticleCap]

private theorem definition16ParticleCap_positive
    (d L : ℕ) (epsilon : ℝ) (hlog : 1 ≤ |Real.log epsilon|) :
    ∀ ell, ell ≤ L → 1 ≤ definition16ParticleCap d L epsilon ell := by
  have hterminal : 1 ≤ ⌊|Real.log epsilon|⌋₊ := by
    apply Nat.le_floor
    exact_mod_cast hlog
  have hiter : ∀ n, 1 ≤
      (definition16CapStep d)^[n] ⌊|Real.log epsilon|⌋₊ := by
    intro n
    induction n with
    | zero => simpa using hterminal
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        unfold definition16CapStep
        have hinner : 1 ≤
            ((definition16CapStep d)^[n] ⌊|Real.log epsilon|⌋₊) ^
              (10 * d) := one_le_pow₀ ih
        exact one_le_pow₀ hinner
  intro ell _hell
  exact hiter (L - ell)

private theorem definition16ParticleCap_previous
    (d L : ℕ) (epsilon : ℝ) {ell : ℕ}
    (hone : 1 ≤ ell) (hell : ell ≤ L) :
    definition16ParticleCap d L epsilon (ell - 1) =
      ((definition16ParticleCap d L epsilon ell) ^ (10 * d)) ^
        (10 * d) := by
  have hindex : L - (ell - 1) = (L - ell) + 1 := by omega
  simp only [definition16ParticleCap, hindex]
  rw [Function.iterate_succ_apply']
  rfl

/-- Construct the exact equation-(1.32) natural cap recurrences and floor
terminal semantics from fixed scalar choices. -/
noncomputable def Proposition325Parameters.ofFixedScales
    (d L : ℕ) (tau : PositiveLayerWidth) (epsilon : ℝ)
    (hL : 1 ≤ L) (hepsilon : 0 < epsilon) (hepsilon_lt_one : epsilon < 1)
    (hlog : 1 ≤ |Real.log epsilon|)
    (Gamma : ℕ) (hGamma : 1 ≤ Gamma)
    (Cstar : ℝ) (hCstar : 0 < Cstar) :
    Proposition325Parameters where
  scaleDimension := d
  L := L
  L_positive := hL
  tau := tau
  epsilon := epsilon
  epsilon_positive := hepsilon
  epsilon_lt_one := hepsilon_lt_one
  A := definition16ParticleCap d L epsilon
  A_positive := definition16ParticleCap_positive d L epsilon hlog
  Lambda ell := (definition16ParticleCap d L epsilon ell) ^ (10 * d)
  A_terminal_spec s := by
    rw [definition16ParticleCap_terminal]
    exact Nat.le_floor_iff (abs_nonneg (Real.log epsilon))
  Lambda_eq _ell _hell := rfl
  A_previous_eq ell hone hell :=
    definition16ParticleCap_previous d L epsilon hone hell
  Gamma := Gamma
  Gamma_positive := hGamma
  Cstar := Cstar
  Cstar_positive := hCstar

/-- Specialize the fixed-scale constructor to the equation-(1.30) positive
width `t/L`. -/
noncomputable def Proposition325Parameters.ofPositiveTimeFixedScales
    (d L : ℕ) (T : ℝ≥0) (epsilon : ℝ)
    (hL : 1 ≤ L) (hepsilon : 0 < epsilon) (hepsilon_lt_one : epsilon < 1)
    (hlog : 1 ≤ |Real.log epsilon|)
    (Gamma : ℕ) (hGamma : 1 ≤ Gamma)
    (Cstar : ℝ) (hCstar : 0 < Cstar)
    (t : Set.Ioc (0 : ℝ≥0) T) :
    Proposition325Parameters :=
  Proposition325Parameters.ofFixedScales d L
    ⟨t.1 / (L : ℝ≥0), div_pos t.2.1 (by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hL))⟩
    epsilon hL hepsilon hepsilon_lt_one hlog Gamma hGamma Cstar hCstar

/-- Project the equation-(1.7) initial-law record already contained
definitionally in a Section-4--5 dependency package. -/
def Proposition325Dependencies.toInitialLaw
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters) :
    Proposition325InitialLaw d parameters where
  oneParticleDensity := data.initialOneParticleDensity
  oneParticleDensityReal := data.initialOneParticleDensityReal
  oneParticleDensityReal_nonnegative :=
    data.initialOneParticleDensityReal_nonnegative
  oneParticleDensity_eq_ofReal := data.initialOneParticleDensity_eq_ofReal
  W0 := data.initialSectorDensity
  W0_eq_equation17 := data.initialSectorDensity_eq

end

end Boltzmann.Molecule

#print axioms Boltzmann.Molecule.Proposition325Parameters.ofFixedScales
#print axioms Boltzmann.Molecule.Proposition325Parameters.ofPositiveTimeFixedScales
#print axioms Boltzmann.Molecule.Proposition325Dependencies.toInitialLaw

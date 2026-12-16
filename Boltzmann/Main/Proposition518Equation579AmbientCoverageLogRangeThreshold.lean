module

public import Boltzmann.Estimates.Proposition518InitialCapRange
public import Boltzmann.Main.Proposition518Equation579AmbientCoverageThreshold

/-!
# Logarithmic-range threshold for the ambient equation-(5.79) boundary

Definition 1.6(3), equation (1.32) on printed page 14, fixes the terminal
particle cap by the real range `A_L = |log epsilon|`.  Proposition 5.18 on
printed page 54 uses the initial cap `A_0`.  The exact natural-carrier bridge
in `Proposition518InitialCapRange` shows that every literal subset of `[s]`
lies below `A_0` whenever `(s : Real) <= |log epsilon|` in positive compatible
dimension.

The existing ambient equation-(5.79) threshold still exposes
`H1.card <= A 0`.  This module supplies the strongest direct source-range
consumer: it replaces that one explicit cap premise by the upper logarithmic
range for `s`, derives the cap with the same parameter epsilon, and invokes the
frozen ambient theorem.  Its positive epsilon threshold is unchanged.

The dependency order is preserved.  Fixed `d`, `L`, `beta`, and `B0` and their
side conditions precede one positive `epsilon0`.  Only afterwards are the
compatible parameter record, exact `L`, its same epsilon comparison, the
upper logarithmic particle range, retained subset, ambient configuration,
gradient predicate, lattice cover, normalized density, and complete concrete
initial-data premise supplied.  No lower bound on `s` is needed for this
cardinality transport and none is added.

This remains a conditional ambient candidate boundary.  It does not construct
the parameter record, particle number, logarithmic range, retained subset,
cover, density, or initial-data package.  The external cross factor still
depends on the full ambient `z_s`; no `H0`, Penrose map, forest, sign, initial
cumulant, or full equation-(5.79) identity is produced.  The current explicit
lattice cover is available only through dimension four.  Proposition 5.18, a
zero-time correlation estimate, and Theorem 1 remain outside this module.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Estimates Boltzmann.Kinetic Boltzmann.Molecule
  Boltzmann.Statistical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false

/-- The upper source logarithmic range supplies the retained-set cap required
by the ambient equation-(5.79) fixed-scale threshold. -/
theorem exists_pos_grandCanonicalWeightedEquation579PaperExternalCoverageSeries_le_rpow_of_cast_le_log_fixedScales
    (d L : ℕ) (beta B0 : ℝ)
    (hd : 2 ≤ d) (hbeta : 0 < beta) (hB0 : 0 ≤ B0) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.DimensionCompatible d → parameters.L = L →
        parameters.epsilon ≤ epsilon0 →
        ∀ {s : ℕ}, (s : ℝ) ≤ |Real.log parameters.epsilon| →
          ∀ (H1 : PaperLabelSubset s)
            (z : PaperConfiguration d s)
            (gradientBound : ℝ → ℝ → NonnegativePhaseDensity d → Prop)
            (_hcov : LatticeBallsCover d)
            (f0 : OneParticleProbabilityDensity d),
            (concreteMainStatementModel gradientBound)
                |>.initialDataAssumptions beta B0 (fun w ↦ f0 w) →
            grandCanonicalWeightedEquation579PaperExternalCoverageSeries
                H1 z parameters.epsilon f0 ≤
              ENNReal.ofReal
                (parameters.epsilon ^
                  (initialLinkUpsilon d * (H1.1.card : ℝ))) := by
  obtain ⟨epsilon0, hepsilon0, hambient⟩ :=
    exists_pos_grandCanonicalWeightedEquation579PaperExternalCoverageSeries_le_rpow_fixedScales
      d L beta B0 hd hbeta hB0
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro parameters hdimension hL hepsilon s hslog H1 z gradientBound hcov
    f0 hinitial
  exact hambient parameters hdimension hL hepsilon H1
    (paperLabelSubset_card_le_A_zero_of_cast_le_log parameters hdimension
      (by omega) H1 hslog)
    z gradientBound hcov f0 hinitial

end

end Boltzmann.Main

module

public import Boltzmann.Estimates.Prop97LargeRootProducer

/-!
# The `F^err` finale of Proposition 9.7, part (a): UP when `ρ ≲ C*|H|`

Locked source: arXiv:2408.07818v3, end of Section 13.5, "The finale: the
case when `M ∈ F^err_{Λ_ℓ}`" (printed page 169):

> First, note that we can cut `M` using UP which leads to `#good ≥ 0` and
> `#bad ≤ |H|` (see Part 1 of the proof of Proposition 12.3). In view of the
> extra term `C*|H|` on the right hand side of (9.51), we see that (9.51) is
> true if `ρ ≲ C*|H|`.

together with Proposition 9.7 and the `F^err` form of (9.51), "with an extra
term `−C*|H|` on the right hand side" (printed pages 84–85).

The contract is GAIN's qualified interface `Prop97QualifiedInterface` for the
error family: a bounded corrected `F^err` member with `NoTwoOvSegments`, the
original admissible initial-link factor, the original PLUS magnitude and the
error loss `cStar·rootCard`.

Everything except the final arithmetic is reused from the qualified
large-root producer (`Prop97LargeRootProducer`, `Prop97LargeRootWord`), and
nothing there is reproved: the UP word after the near/far split
(`largeRootWord`, from `largeRootPlan_nonempty`), its legality, the leaf
budget `qualified_leafCount`, the corrected Definition 9.4 classification
`qualified_classified`, the once-gain ledger `qualified_gainPaidOnce`, and
Part 1 of Proposition 12.3, `#bad ≤ |H|` (`qualified_error_count`).

The range is the whole range of this argument. UP only supplies
`#good ≥ 0` and `#bad ≤ |H|`, so the right-hand side of (9.51) is only known
to be `≥ 0` (attained at `#good = 0`, `#bad = |H|`). Hence (9.51) with
`−cStar·|H|` follows from these counts exactly when
`cThirteen⁻¹·ρ − cStar·|H| ≤ 0`, that is `ρ ≤ cStar·cThirteen·|H|`
(`errorFinale_range_iff`). No relation between `cTwelve` and the other
constants is used; the only constant hypotheses are `caseBase ≥ 2` and
`|log ε| ≥ 1` (read from `Proposition325Parameters` in the actual version).

Nonclaims: the finale's second paragraph (`ρ ≫ C*|H|`, "repeat exactly the
same proof in Sections 11–13") is not treated; no small-root producer, no
regular-family case and no Proposition 9.7 is asserted. The links context of
the input, the PLUS magnitude, `τ` and the caps are not used by this
combinatorial step.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97ErrorFinale

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.HardSphere.Proposition97Qualified
open Boltzmann.HardSphere.Proposition97LargeRoot

noncomputable section

/-! ## The arithmetic of the first paragraph -/

/-- The finale's range is exactly where the extra term absorbs `cThirteen⁻¹·ρ`. -/
theorem errorFinale_range_iff {cThirteen cStar : ℝ} (h13 : 0 < cThirteen) (rho H : ℝ) :
    rho ≤ cStar * cThirteen * H ↔ cThirteen⁻¹ * rho - cStar * H ≤ 0 := by
  have key : cThirteen⁻¹ * (cStar * cThirteen * H) = cStar * H := by
    rw [show cThirteen⁻¹ * (cStar * cThirteen * H) = cStar * H * (cThirteen⁻¹ * cThirteen) by
      ring, inv_mul_cancel₀ h13.ne', mul_one]
  constructor
  · intro h
    have := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr h13.le)
    linarith
  · intro h
    have h' : cThirteen⁻¹ * rho ≤ cThirteen⁻¹ * (cStar * cThirteen * H) := by
      rw [key]
      linarith
    exact le_of_mul_le_mul_left h' (inv_pos.mpr h13)

/-- **(9.51) with `−cStar·|H|` from `#good ≥ 0` and `#bad ≤ |H|`** on the
range `ρ ≤ cStar·cThirteen·|H|`. -/
theorem errorFinale_nineFiftyOne_of_count {d : ℕ} (hd : 1 ≤ d) {cThirteen cStar : ℝ}
    (h13 : 0 < cThirteen) {rho g b H : ℕ}
    (hsmall : (rho : ℝ) ≤ cStar * cThirteen * (H : ℝ)) (hb : b ≤ H) :
    cThirteen⁻¹ * (rho : ℝ) - cStar * (H : ℝ) ≤
      (upsilon d / 2) * (g : ℝ) + ((d : ℝ) - 1) * ((H : ℝ) - (b : ℝ)) := by
  have hlhs := (errorFinale_range_iff h13 (rho : ℝ) (H : ℝ)).mp hsmall
  have hbR : (b : ℝ) ≤ (H : ℝ) := by exact_mod_cast hb
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have h1 : 0 ≤ (upsilon d / 2) * (g : ℝ) :=
    mul_nonneg (div_nonneg (upsilon_pos d).le (by norm_num)) (Nat.cast_nonneg g)
  have h2 : 0 ≤ ((d : ℝ) - 1) * ((H : ℝ) - (b : ℝ)) := mul_nonneg hd1 (by linarith)
  linarith

/-! ## The output on a qualified error source -/

/-- **The finale's first paragraph on a qualified error source.** UP after the
near/far split gives the complete output whenever `ρ ≤ cStar·cThirteen·|H|`,
for arbitrary class parameters, under `caseBase ≥ 2` and `|log ε| ≥ 1`. -/
theorem errorFinale_output (constants : Constants) (hbase : 2 ≤ constants.caseBase)
    {parameters : MoleculeData.Definition320Parameters} {source : InitialGainMolecule}
    (member : QualifiedMember parameters .error source)
    (hsmall : (source.definition71Rho : ℝ) ≤
      constants.cStar * constants.cThirteen * (rootCard source : ℝ))
    {d : ℕ} {epsilon : ℝ} (hlog : 1 ≤ |Real.log epsilon|)
    (input : QualifiedSourceInput source .error d epsilon) :
    Nonempty (Output constants input) := by
  obtain ⟨bounded, qual⟩ := member
  obtain ⟨P⟩ := source.molecule.data.largeRootPlan_nonempty source.molecule.wellFormed input.full
    qual.noTwoOvSegments
  have hE : source.ExactIsFErrorRepresentative parameters := bounded.1
  have hd : 1 ≤ d := le_trans (by norm_num) input.dimension
  exact ⟨{
    word := largeRootWord (d := d) input.full epsilon P
    legal := fun leaf => largeRootWord_legal input.full P leaf
    leafCount := qualified_leafCount constants hbase hlog input P
    classified := fun leaf => qualified_classified input qual.noTwoOvSegments P leaf
    paidOnce := fun leaf => qualified_gainPaidOnce input P leaf
    estimate := fun leaf =>
      errorFinale_nineFiftyOne_of_count hd constants.cThirteen_pos hsmall
        (qualified_error_count source hE input P leaf) }⟩

/-- **The finale's first paragraph on actual parameters**, in the quantifier
shape of the named Proposition 9.7 producers: constants and `epsilonZero`
first, then the parameter record, the layer, the error-family source and its
input. `|log ε| ≥ 1` is read from the record, so every `epsilonZero` works. -/
theorem errorFinale_actualProducer (d L Gamma : ℕ) (constants : Constants)
    (hbase : 2 ≤ constants.caseBase) (epsilonZero : ℝ) :
    ∀ parameters : Proposition325Parameters,
      parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
      parameters.epsilon < epsilonZero →
      ∀ ell : PositiveCumulantLayerIndex parameters.L, ∀ source : InitialGainMolecule,
        QualifiedMember (parameters.fParameters ell) .error source →
        (source.definition71Rho : ℝ) ≤
          constants.cStar * constants.cThirteen * (rootCard source : ℝ) →
        ∀ input : QualifiedSourceInput source .error d parameters.epsilon,
          ActualInputAligned parameters input → Nonempty (Output constants input) := by
  intro parameters _ _ _ _ ell source member hsmall input _
  have hA : (1 : ℝ) ≤ (parameters.A parameters.L : ℝ) := by
    exact_mod_cast parameters.A_positive parameters.L le_rfl
  have hlog : 1 ≤ |Real.log parameters.epsilon| :=
    le_trans hA parameters.A_terminal_cast_le_log
  exact errorFinale_output constants hbase member hsmall hlog input

end

end Boltzmann.HardSphere.Proposition97ErrorFinale

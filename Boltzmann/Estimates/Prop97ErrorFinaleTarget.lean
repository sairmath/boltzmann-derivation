module

public import Boltzmann.Estimates.Prop97ErrorFinalePackage

/-!
# The `F^err` finale: the normalized-error target and the generic small-root target

Locked source: arXiv:2408.07818v3, Proposition 9.7 and the `F^err` form of
(9.51) "with an extra term `−C*|H|` on the right hand side" (printed pages
84–85), Proposition 10.1 and Remark 10.2 (normalization, printed page 97),
and the finale of Section 13.5 (printed page 169).

**The error I2.**  `F^err` sources enter Proposition 9.7 after the
Proposition 10.1 normalization, on GAIN's normalized-error interface
(`Proposition97NormalizedError`): the candidate keeps its genuine bounded
`F^err` membership, reads the relaxed link factors of its actual links (the
`.regular` chart of `QualifiedSourceInput`), and its (9.51) carries the error
loss `C*|H|`. `ActualNormalizedErrorProducer` is that I2 on the actual
parameter records, in the quantifier order of the named Proposition 9.7
producers: constants and `ε₀` first, then the record, the layer, the
candidate and its aligned input. Its consumer is HUB's normalized-error
candidate majorant and the Section 9.2 error rate.

**The generic small-root target.**  `SmallRootProducer` is the small-root
combination of Sections 11–13 on the shared package `SmallRootClauses`, the
small-root inequality `|H| < C12⁻¹ρ` and an aligned `.regular`-chart input,
with GAIN's qualified `Output`, i.e. the regular (9.51) without loss. The
regular family (`SmallRootClauses.of_regular`) and normalized `F^err`
candidates (`SmallRootClauses.of_normalizedError`) are both instances, as the
finale says ("repeat exactly the same proof").

Nonclaims: neither target is proved here. The small-root combination
(Reduction 1, 12.5, 12.11, corrected 12.15/12.17, the global count) is not
constructed, and no Section 9.2 rate is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97ErrorFinale

open Boltzmann.Molecule
open Boltzmann.HardSphere.Proposition97Qualified

/-- **The generic small-root target** (Sections 11–13 on the shared package):
constants and `ε₀` first; then for every actual record, layer and source
with the package and `|H| < C12⁻¹ρ`, every aligned `.regular`-chart input
has GAIN's qualified `Output` (regular (9.51), no loss). Not proved here. -/
def SmallRootProducer (d L Gamma : ℕ) (constants : CombinationConstants)
    (epsilonZero : ℝ) : Prop :=
  ∀ parameters : Proposition325Parameters,
    parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
    parameters.epsilon < epsilonZero →
    ∀ ell : PositiveCumulantLayerIndex parameters.L, ∀ source : InitialGainMolecule,
      SmallRootClauses (parameters.fParameters ell) source →
      (rootCard source : ℝ) < constants.cTwelve⁻¹ * (source.definition71Rho : ℝ) →
      ∀ input : QualifiedSourceInput source .regular d parameters.epsilon,
        ActualInputAligned parameters input → Nonempty (Output constants.toConstants input)

/-- **The `F^err` I2 on actual normalized candidates**: constants and `ε₀`
first; then for every actual record, layer and normalized-error member, every
aligned candidate input has the normalized-error `Output` (error (9.51)). -/
def ActualNormalizedErrorProducer (d L Gamma : ℕ) (constants : Constants)
    (epsilonZero : ℝ) : Prop :=
  ∀ parameters : Proposition325Parameters,
    parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
    parameters.epsilon < epsilonZero →
    ∀ ell : PositiveCumulantLayerIndex parameters.L, ∀ source : InitialGainMolecule,
      Proposition97NormalizedError.Member (parameters.fParameters ell) source →
      ∀ input : Proposition97NormalizedError.SourceInput source d parameters.epsilon,
        ActualInputAligned parameters input.toQualifiedSourceInput →
        Nonempty (Proposition97NormalizedError.Output constants input)

end Boltzmann.HardSphere.Proposition97ErrorFinale

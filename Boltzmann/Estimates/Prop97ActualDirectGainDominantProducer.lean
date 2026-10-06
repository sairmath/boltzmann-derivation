module

public import Boltzmann.Estimates.Prop97ActualClauseGainDominantProducer
public import Boltzmann.Estimates.Prop97NormalizedErrorInterface

/-!
# Qualified entry points to the single natural-clause gain execution

Keep the original qualified and normalized-error public statements while
using the sole actual UP execution body in the shared-clause producer.
Read its natural source facts from genuine qualified membership. The
normalized candidate retains its actual error membership, relaxed chart
and original error-family root loss. No family membership or output field
is added as a desired-success premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Proposition97Qualified

private theorem direct_source_clauses
    (parameters : MoleculeData.Definition320Parameters) (family : Family)
    (source : InitialGainMolecule) (member : QualifiedMember parameters family source) :
    source.molecule.data.incidence.NoTwoOvSegments ∧
      (∀ layer, source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer) ∧
      source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan := by
  have bounded := member.1
  have noTwo := member.2.noTwoOvSegments
  cases family with
  | regular => exact ⟨noTwo, bounded.2.2.2.2.1, bounded.2.2.1⟩
  | error => exact ⟨noTwo, bounded.1.2.2.2.2.2.1, bounded.1.2.2.1⟩

namespace Proposition97Qualified

/-- The qualified two-family entry reads only the genuine source clauses
needed by the single shared execution core. Its public statement is retained. -/
theorem actual_direct_gain_dominant_small_root_producer
    (d L Gamma : ℕ) (_dimension : 2 ≤ d) (constants : CombinationConstants)
    (thirteenBound : 9 / upsilon d ≤ constants.cThirteen) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ (parameters : Proposition325Parameters)
        (_compatible : parameters.DimensionCompatible d)
        (_sameL : parameters.L = L) (_sameGamma : parameters.Gamma = Gamma)
        (_small : parameters.epsilon < epsilon0)
        (ell : PositiveCumulantLayerIndex parameters.L) (family : Family)
        (source : InitialGainMolecule)
        (_member : QualifiedMember (parameters.fParameters ell) family source)
        (_smallRoot : (rootCard source : ℝ) <
          constants.cTwelve⁻¹ * (source.definition71Rho : ℝ))
        (_dominant : 8 * source.molecule.definition71Rho ≤ source.gain.ends.card)
        (input : QualifiedSourceInput source family d parameters.epsilon)
        (_aligned : ActualInputAligned parameters input),
        Nonempty (Output constants.toConstants input) := by
  obtain ⟨epsilon0, positive, atMostOne, produce⟩ :=
    actual_clause_gain_dominant_small_root_producer d L Gamma _dimension constants thirteenBound
  refine ⟨epsilon0, positive, atMostOne, ?_⟩
  intro parameters compatible sameL sameGamma small ell family source member smallRoot
    dominant input aligned
  obtain ⟨noTwo, clauseB, lifespans⟩ :=
    direct_source_clauses (parameters.fParameters ell) family source member
  exact produce parameters compatible sameL sameGamma small ell family source noTwo clauseB
    lifespans smallRoot dominant input aligned

end Proposition97Qualified

namespace Proposition97NormalizedError

/-- The same core supplies the actual relaxed-chart estimate, then the
genuine normalized error entry retains its stated original root loss. -/
theorem actual_gain_dominant_small_root_producer
    (d L Gamma : ℕ) (_dimension : 2 ≤ d) (constants : CombinationConstants)
    (thirteenBound : 9 / upsilon d ≤ constants.cThirteen) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ (parameters : Proposition325Parameters)
        (_compatible : parameters.DimensionCompatible d)
        (_sameL : parameters.L = L) (_sameGamma : parameters.Gamma = Gamma)
        (_small : parameters.epsilon < epsilon0)
        (ell : PositiveCumulantLayerIndex parameters.L)
        (source : InitialGainMolecule) (_member : Member (parameters.fParameters ell) source)
        (_smallRoot : (rootCard source : ℝ) <
          constants.cTwelve⁻¹ * (source.definition71Rho : ℝ))
        (_dominant : 8 * source.molecule.definition71Rho ≤ source.gain.ends.card)
        (input : SourceInput source d parameters.epsilon)
        (_aligned : Proposition97Qualified.ActualInputAligned parameters
          input.toQualifiedSourceInput),
        Nonempty (Output constants.toConstants input) := by
  obtain ⟨epsilon0, positive, atMostOne, produce⟩ :=
    Proposition97Qualified.actual_clause_gain_dominant_small_root_producer
      d L Gamma _dimension constants thirteenBound
  refine ⟨epsilon0, positive, atMostOne, ?_⟩
  intro parameters compatible sameL sameGamma small ell source member smallRoot
    dominant input aligned
  obtain ⟨noTwo, clauseB, lifespans⟩ :=
    direct_source_clauses (parameters.fParameters ell) .error source member.1
  obtain ⟨output⟩ := produce parameters compatible sameL sameGamma small ell .regular source
    noTwo clauseB lifespans smallRoot dominant input.toQualifiedSourceInput aligned
  refine ⟨{
    word := output.word
    legal := output.legal
    leafCount := output.leafCount
    classified := output.classified
    paidOnce := output.paidOnce
    estimate := ?_ }⟩
  intro leaf
  have strong := output.estimate leaf
  have lossNonnegative : 0 ≤ constants.cStar * (rootCard source : ℝ) :=
    mul_nonneg (zero_le_one.trans constants.cStar_one) (Nat.cast_nonneg _)
  unfold NineFiftyOne
  change constants.cThirteen⁻¹ * (source.definition71Rho : ℝ) -
    constants.cStar * (rootCard source : ℝ) ≤ _
  unfold Proposition97Qualified.NineFiftyOne at strong
  simp only [Proposition97Qualified.errorLoss, sub_zero] at strong
  linarith

end Proposition97NormalizedError
end Boltzmann.HardSphere

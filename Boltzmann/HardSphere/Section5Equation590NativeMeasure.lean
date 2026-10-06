module

public import Boltzmann.HardSphere.Equation588CandidateCrossingRootEquiv
public import Boltzmann.HardSphere.Proposition516Equation590LayeredConfiguration

/-!
# Literal selected-piece nonroot coordinates and the weights in (5.90)

Source: the FIRST disjoint carrier identity in (5.89) and the epsilon and
product-volume identity (5.90), printed page 58, arXiv:2408.07818v3.
The selected one-layer molecules are the actual native gluing inputs.
Every local nonroot line is transported through the existing occurring-line
equivalence; the exact crossing/root iff proves that it lands in its unique
finish-layer summand. No label kernel, fullness or consumed-end premise is
needed for these native carrier, exponent and phase-volume statements.
Input-density factors (5.91) and operator composition (5.92) are separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5Equation588

open Boltzmann.Molecule MeasureTheory
open scoped BigOperators

noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)

/-- A selected piece's actual nonroot lines are exactly the ambient lines
which occur but do not cross that physical layer. -/
def pieceNonrootEquiv (piece : PositiveCumulantLayerIndex ell.1) :
    NonrootLine (sequence.pieces piece).1.data.layers ≃
      (equation588CandidateMoleculeData sequence).Equation589NoncrossingLayerLine
        (equation588CandidatePieceLayer piece) :=
  Equiv.subtypeEquiv (equation588PieceLineEquivCandidateLinesOccurringAt sequence piece)
    (fun line => by
      change (¬ (sequence.pieces piece).1.data.layers.IsRootLine line) ↔
        equation588PieceLineToCandidateRaw sequence piece line ∉
          (equation588CandidateLayerData sequence).linesCrossingAt
            (equation588CandidatePieceLayer piece)
      rw [(equation588CandidateLayerData sequence).mem_linesCrossingAt,
        equation588PieceLineToCandidateRaw_crosses_iff_isRoot])

/-- The exact first identity (5.89), for the SAME native selected pieces. -/
def taggedPieceNonrootEquiv :
    (Σ piece : PositiveCumulantLayerIndex ell.1,
      NonrootLine (sequence.pieces piece).1.data.layers) ≃
        NonrootLine (equation588CandidateMoleculeData sequence).layers :=
  (Equiv.sigmaCongrRight (fun piece => pieceNonrootEquiv sequence piece)).trans
    ((equation588CandidateMoleculeData sequence).equation589NonrootLineEquivTaggedNoncrossingLayerLine
      (equation588CandidateMoleculeData_allParticleLinesHaveNonemptyLifespan sequence)).symm

/-- The coordinate map retains the literal native owner of every line. -/
theorem taggedPieceNonrootEquiv_rawLine
    (piece : PositiveCumulantLayerIndex ell.1)
    (line : NonrootLine (sequence.pieces piece).1.data.layers) :
    (taggedPieceNonrootEquiv sequence ⟨piece, line⟩).1 =
      equation588PieceLineToCandidateRaw sequence piece line.1 := rfl

/-- Every nonroot is counted once, including atom-free native lines. -/
theorem candidate_nonrootLineNumber_eq_sum :
    (equation588CandidateMoleculeData sequence).layers.nonrootLineNumber =
      ∑ piece : PositiveCumulantLayerIndex ell.1,
        (sequence.pieces piece).1.data.layers.nonrootLineNumber := by
  have counting := Fintype.card_congr (taggedPieceNonrootEquiv sequence)
  simpa only [Fintype.card_sigma, fintypeCard_nonrootLine] using counting.symm

/-- The original integer epsilon exponent is the sum of the piece exponents. -/
theorem candidate_epsilonExponent_eq_sum (d : ℕ) :
    associatedIntegralEpsilonExponent d (equation588CandidateMoleculeData sequence) =
      ∑ piece : PositiveCumulantLayerIndex ell.1,
        associatedIntegralEpsilonExponent d (sequence.pieces piece).1.data := by
  unfold associatedIntegralEpsilonExponent
  rw [candidate_nonrootLineNumber_eq_sum sequence, Finset.mul_sum]
  simp only [Nat.cast_sum, Finset.sum_neg_distrib]

/-- The original epsilon prefactor is EXACTLY the product printed in (5.90).
The nonzero assumption follows from the paper's positive epsilon range. -/
theorem candidate_epsilonFactor_eq_prod (d : ℕ) (epsilon : ℝ) (nonzero : epsilon ≠ 0) :
    associatedIntegralEpsilonFactor d (equation588CandidateMoleculeData sequence) epsilon =
      ∏ piece : PositiveCumulantLayerIndex ell.1,
        associatedIntegralEpsilonFactor d (sequence.pieces piece).1.data epsilon := by
  unfold associatedIntegralEpsilonFactor
  rw [candidate_epsilonExponent_eq_sum sequence]
  have sum_power (indices : Finset (PositiveCumulantLayerIndex ell.1)) :
      epsilon ^ (∑ piece ∈ indices,
        associatedIntegralEpsilonExponent d (sequence.pieces piece).1.data) =
      ∏ piece ∈ indices,
        epsilon ^ associatedIntegralEpsilonExponent d (sequence.pieces piece).1.data := by
    induction indices using Finset.induction_on with
    | empty => simp
    | @insert piece indices absent ih =>
        rw [Finset.sum_insert absent, Finset.prod_insert absent, zpow_add₀ nonzero, ih]
  exact sum_power Finset.univ

/-- The actual product of selected-piece phase coordinates in (5.90). -/
abbrev PieceNonrootConfiguration (d : ℕ) :=
  ∀ piece : PositiveCumulantLayerIndex ell.1,
    NonrootLine (sequence.pieces piece).1.data.layers → Boltzmann.PhasePoint d

/-- Uncurry the selected-piece family, then use each actual native owner. -/
def pieceNonrootConfigurationMeasurableEquiv (d : ℕ) :
    PieceNonrootConfiguration sequence d ≃ᵐ
      MoleculeNonrootConfiguration d (equation588CandidateMoleculeData sequence) :=
  (MeasurableEquiv.piCurry (fun (piece : PositiveCumulantLayerIndex ell.1)
      (_line : NonrootLine (sequence.pieces piece).1.data.layers) => Boltzmann.PhasePoint d)).symm.trans
    (MeasurableEquiv.piCongrLeft
      (fun _ : NonrootLine (equation588CandidateMoleculeData sequence).layers => Boltzmann.PhasePoint d)
      (taggedPieceNonrootEquiv sequence))

/-- The literal product of all selected-piece Lebesgue volumes is sent to
the original candidate's nonroot volume, with no Jacobian correction. -/
theorem measurePreserving_pieceNonrootConfigurationMeasurableEquiv (d : ℕ) :
    MeasurePreserving (pieceNonrootConfigurationMeasurableEquiv sequence d) := by
  exact (MeasureTheory.volume_measurePreserving_piCongrLeft
    (fun _ : NonrootLine (equation588CandidateMoleculeData sequence).layers => Boltzmann.PhasePoint d)
    (taggedPieceNonrootEquiv sequence)).comp
      (MeasureTheory.measurePreserving_finitePiCurry
        (fun (piece : PositiveCumulantLayerIndex ell.1)
          (_line : NonrootLine (sequence.pieces piece).1.data.layers) =>
          (volume : Measure (Boltzmann.PhasePoint d)))).symm

/-- Integrability is genuinely equivalent under the selected-piece change
of variables; it is not inferred from a totalized integral identity. -/
theorem integrable_comp_pieceNonrootConfigurationMeasurableEquiv_iff
    (d : ℕ) (f : MoleculeNonrootConfiguration d (equation588CandidateMoleculeData sequence) → ℝ) :
    Integrable (fun z => f (pieceNonrootConfigurationMeasurableEquiv sequence d z)) ↔
      Integrable f := by
  simpa only [Function.comp_def] using
    (measurePreserving_pieceNonrootConfigurationMeasurableEquiv sequence d).integrable_comp_emb
      (pieceNonrootConfigurationMeasurableEquiv sequence d).measurableEmbedding (g := f)

/-- Exact nonroot integration after the selected-piece coordinate change. -/
theorem integral_comp_pieceNonrootConfigurationMeasurableEquiv
    (d : ℕ) (f : MoleculeNonrootConfiguration d (equation588CandidateMoleculeData sequence) → ℝ) :
    (∫ z, f (pieceNonrootConfigurationMeasurableEquiv sequence d z)) = ∫ z, f z := by
  exact (measurePreserving_pieceNonrootConfigurationMeasurableEquiv sequence d).integral_comp' f

end
end Boltzmann.HardSphere.Section5Equation588

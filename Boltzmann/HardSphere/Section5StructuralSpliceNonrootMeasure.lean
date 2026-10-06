module

public import Boltzmann.HardSphere.Equation588CandidateCrossingRootEquiv
public import Boltzmann.HardSphere.Proposition516Equation590LayeredConfiguration
public import Boltzmann.Molecule.Equation593NonrootShear

/-!
# Actual error-splice nonroot variables, epsilon powers and final shear

Locked source: the first carrier identity (5.89), phase-volume and epsilon
identity (5.90), and final shear (5.93), printed pages 58--59 of
arXiv:2408.07818v3. The existing structural splice applies to the actual
exceptional terminal without terminal regularity or root descent.

The real occurring/crossing maps identify every selected-piece nonroot
with its unique native nonroot line, including atom-free lines. The induced
coordinate equivalence preserves genuine product Lebesgue volume. Original
integer epsilon powers are derived from that carrier bijection. The final
positive integral also removes the literal T2 shear at every fixed root,
with no finite-integral premise or totalized Bochner-integral argument.
This is a change of variables, not prescribed-flow composition, class-sum
multiplicity, or the error estimate (3.18).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5SpliceMeasure

open Boltzmann.Molecule MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (sequence : Section15StructuralSequence parameters ell H)

/-- A selected piece's actual nonroot lines are exactly the ambient lines
which occur but do not cross that physical layer. -/
private def pieceNonrootEquiv (piece : PositiveCumulantLayerIndex ell.1) :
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
private def taggedPieceNonrootEquiv :
    (Σ piece : PositiveCumulantLayerIndex ell.1,
      NonrootLine (sequence.pieces piece).1.data.layers) ≃
        NonrootLine (equation588CandidateMoleculeData sequence).layers :=
  (Equiv.sigmaCongrRight (fun piece => pieceNonrootEquiv sequence piece)).trans
    ((equation588CandidateMoleculeData sequence).equation589NonrootLineEquivTaggedNoncrossingLayerLine
      (equation588CandidateMoleculeData_allParticleLinesHaveNonemptyLifespan sequence)).symm

/-- The coordinate map retains the literal native owner of every line. -/
private theorem taggedPieceNonrootEquiv_rawLine
    (piece : PositiveCumulantLayerIndex ell.1)
    (line : NonrootLine (sequence.pieces piece).1.data.layers) :
    (taggedPieceNonrootEquiv sequence ⟨piece, line⟩).1 =
      equation588PieceLineToCandidateRaw sequence piece line.1 := rfl

/-- Every nonroot is counted once, including atom-free native lines. -/
private theorem candidate_nonrootLineNumber_eq_sum :
    (equation588CandidateMoleculeData sequence).layers.nonrootLineNumber =
      ∑ piece : PositiveCumulantLayerIndex ell.1,
        (sequence.pieces piece).1.data.layers.nonrootLineNumber := by
  have counting := Fintype.card_congr (taggedPieceNonrootEquiv sequence)
  simpa only [Fintype.card_sigma, fintypeCard_nonrootLine] using counting.symm

/-- The original integer epsilon exponent is the sum of the piece exponents. -/
private theorem candidate_epsilonExponent_eq_sum (d : ℕ) :
    associatedIntegralEpsilonExponent d (equation588CandidateMoleculeData sequence) =
      ∑ piece : PositiveCumulantLayerIndex ell.1,
        associatedIntegralEpsilonExponent d (sequence.pieces piece).1.data := by
  unfold associatedIntegralEpsilonExponent
  rw [candidate_nonrootLineNumber_eq_sum sequence, Finset.mul_sum]
  simp only [Nat.cast_sum, Finset.sum_neg_distrib]

/-- The original epsilon prefactor is EXACTLY the product printed in (5.90).
The nonzero assumption follows from the paper's positive epsilon range. -/
private theorem candidate_epsilonFactor_eq_prod (d : ℕ) (epsilon : ℝ) (nonzero : epsilon ≠ 0) :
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
private abbrev PieceNonrootConfiguration (d : ℕ) :=
  ∀ piece : PositiveCumulantLayerIndex ell.1,
    NonrootLine (sequence.pieces piece).1.data.layers → Boltzmann.PhasePoint d

/-- Uncurry the selected-piece family, then use each actual native owner. -/
private def pieceNonrootConfigurationMeasurableEquiv (d : ℕ) :
    PieceNonrootConfiguration sequence d ≃ᵐ
      MoleculeNonrootConfiguration d (equation588CandidateMoleculeData sequence) :=
  (MeasurableEquiv.piCurry (fun (piece : PositiveCumulantLayerIndex ell.1)
      (_line : NonrootLine (sequence.pieces piece).1.data.layers) => Boltzmann.PhasePoint d)).symm.trans
    (MeasurableEquiv.piCongrLeft
      (fun _ : NonrootLine (equation588CandidateMoleculeData sequence).layers => Boltzmann.PhasePoint d)
      (taggedPieceNonrootEquiv sequence))

/-- The literal product of all selected-piece Lebesgue volumes is sent to
the original candidate's nonroot volume, with no Jacobian correction. -/
private theorem measurePreserving_pieceNonrootConfigurationMeasurableEquiv (d : ℕ) :
    MeasurePreserving (pieceNonrootConfigurationMeasurableEquiv sequence d) := by
  exact (MeasureTheory.volume_measurePreserving_piCongrLeft
    (fun _ : NonrootLine (equation588CandidateMoleculeData sequence).layers => Boltzmann.PhasePoint d)
    (taggedPieceNonrootEquiv sequence)).comp
      (MeasureTheory.measurePreserving_finitePiCurry
        (fun (piece : PositiveCumulantLayerIndex ell.1)
          (_line : NonrootLine (sequence.pieces piece).1.data.layers) =>
          (volume : Measure (Boltzmann.PhasePoint d)))).symm

/-- The actual piecewise nonroot change of variables preserves literal
line coordinates and volume. With the original epsilon powers, it also
removes T2 inside the positive integral at each unchanged fixed root. -/
theorem structuralSplice_nonrootVolume_epsilon_and_finalShear
    (d : ℕ) (epsilon : ℝ) (positive : 0 < epsilon) :
    ∃ coordinates :
        (∀ piece : PositiveCumulantLayerIndex ell.1,
          NonrootLine (sequence.pieces piece).1.data.layers → Boltzmann.PhasePoint d) ≃ᵐ
        MoleculeNonrootConfiguration d (equation588CandidateMoleculeData sequence),
      (∀ z piece (line : NonrootLine (sequence.pieces piece).1.data.layers),
        ∃ target : NonrootLine (equation588CandidateMoleculeData sequence).layers,
          target.1 = equation588PieceLineToCandidateRaw sequence piece line.1 ∧
          coordinates z target = z piece line) ∧
      MeasurePreserving coordinates ∧
      associatedIntegralEpsilonFactor d (equation588CandidateMoleculeData sequence) epsilon =
        (∏ piece : PositiveCumulantLayerIndex ell.1,
          associatedIntegralEpsilonFactor d (sequence.pieces piece).1.data epsilon) ∧
      (∀ (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
          (tau : ℝ) (root : MoleculeRootConfiguration d (equation588CandidateMoleculeData sequence))
          (f : Boltzmann.Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount → ℝ≥0∞),
        (∏ piece : PositiveCumulantLayerIndex ell.1,
          ENNReal.ofReal (associatedIntegralEpsilonFactor d (sequence.pieces piece).1.data epsilon)) *
            (∫⁻ z, f (equation593FinalShear labels tau
              (assembleMoleculeConfiguration labels (root, coordinates z)))) =
          ENNReal.ofReal (associatedIntegralEpsilonFactor d (equation588CandidateMoleculeData sequence) epsilon) *
            ∫⁻ z, f (assembleMoleculeConfiguration labels (root, z))) := by
  classical
  let coordinates := pieceNonrootConfigurationMeasurableEquiv sequence d
  have volumePreserved : MeasurePreserving coordinates :=
    measurePreserving_pieceNonrootConfigurationMeasurableEquiv sequence d
  have factor := candidate_epsilonFactor_eq_prod sequence d epsilon positive.ne'
  refine ⟨coordinates, ?_, volumePreserved, factor, ?_⟩
  · intro z piece line
    refine ⟨taggedPieceNonrootEquiv sequence ⟨piece, line⟩, rfl, ?_⟩
    simp only [coordinates, pieceNonrootConfigurationMeasurableEquiv,
      MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft_apply_apply]
    rfl
  · intro labels tau root f
    have prefactor :
        (∏ piece : PositiveCumulantLayerIndex ell.1,
          ENNReal.ofReal (associatedIntegralEpsilonFactor d (sequence.pieces piece).1.data epsilon)) =
        ENNReal.ofReal (associatedIntegralEpsilonFactor d (equation588CandidateMoleculeData sequence) epsilon) := by
      rw [factor, ENNReal.ofReal_prod_of_nonneg]
      intro piece _
      exact (zpow_pos positive _).le
    rw [prefactor]
    congr 1
    calc
      _ = ∫⁻ z, f (equation593FinalShear labels tau
          (assembleMoleculeConfiguration labels (root, z))) :=
        volumePreserved.lintegral_comp_emb coordinates.measurableEmbedding
          (fun z => f (equation593FinalShear labels tau
            (assembleMoleculeConfiguration labels (root, z))))
      _ = _ := by
        simp_rw [equation593FinalShear_assemble]
        exact (measurePreserving_equation593NonrootShear d
          (equation588CandidateMoleculeData sequence) tau).lintegral_comp_emb
            (equation593NonrootShearMeasurableEquiv d
              (equation588CandidateMoleculeData sequence) tau).measurableEmbedding
            (fun z => f (assembleMoleculeConfiguration labels (root, z)))

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5SpliceMeasure

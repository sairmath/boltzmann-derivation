module

public import Boltzmann.Molecule.Cutting.ToyLayerChainGoodness
public import Boltzmann.Molecule.Cutting.ToyLayerChainRoots
public import Boltzmann.Molecule.Cutting.ToyGoodnessSplitting

/-!
# The literal equation-(7.8) input at the original chain reader

The time tuple is the existing strict `chainTimes` tuple. Every actual
bottom end starts in physical layer one, so the printed minus shift in
equation (7.8) vanishes. The actual initial-link carrier is empty; any
admissible initial-link factor therefore equals one. The input is exactly
the product of the given density's absolute values at the original bottom
edges of `chainGoodnessReader`.

The density, epsilon, labels and admissible link factor remain inputs.
Nonvanishing is equivalent to nonvanishing at each displayed bottom edge;
no positivity, collision compatibility or physical realization is inferred.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyLayerChainFixture

open Classical
open scoped BigOperators NNReal

noncomputable section

private theorem admissibleInitialLinks_eq_one
    (n : ℕ) (hn : 0 < n) (d : ℕ) (epsilon : ℝ)
    (labels : NormalizedLineLabeling (raw n))
    (initialLinks : AdmissibleInitialLinkFactor (d := d)
      (wellFormed n hn) labels epsilon)
    (z : Boltzmann.Configuration d (raw n).lineCount) :
    initialLinks.value z = 1 := by
  obtain ⟨contribution, _, hvalue⟩ := initialLinks.satisfies z
  have hempty : (raw n).linkFinset = ∅ := by
    apply Finset.card_eq_zero.mp
    exact (raw n).card_linkFinset
  simpa only [hempty, Finset.prod_empty] using hvalue

private theorem bottomEndStartTime_eq_zero
    (n : ℕ) (tau : PositiveLayerWidth) (edge : (raw n).BottomEnd) :
    definition73BottomEndStartTime (data := moleculeData n) (by exact le_rfl) tau edge = 0 := by
  simp [definition73BottomEndStartTime, LayerData.startLayerOfBottomEnd,
    moleculeData, layers, bounds, LayerBounds.bottom]

private theorem literalBottomPhase_eq
    (n : ℕ) (tau : PositiveLayerWidth) (d : ℕ)
    (z : Definition73AllEdgePhaseConfiguration d (raw n))
    (edge : (raw n).BottomEnd) :
    associatedInputQMLiteralEquation78Phase (data := moleculeData n)
      (by exact le_rfl) tau z edge = z edge.1 := by
  simp [associatedInputQMLiteralEquation78Phase, bottomEndStartTime_eq_zero,
    Boltzmann.position, Boltzmann.velocity]

/-- The existing literal input, evaluated on the original all-edge reader
and actual nonnegative chain times, is the exact bottom-end product. -/
theorem chainGoodnessReader_literalInput_eq_prod
    (n : ℕ) (hn : 0 < n) (d : ℕ) (hd : 1 ≤ d) (epsilon : ℝ)
    (tau : PositiveLayerWidth) (labels : NormalizedLineLabeling (raw n))
    (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d)
      (wellFormed n hn) labels epsilon) :
    definition73AllEdgeLiteralEquation78Input (data := moleculeData n) (full n) (by exact le_rfl)
      labels tau fA initialLinks
      ((chainGoodnessReader n tau d hd).1, chainTimes n tau) =
      ∏ edge : (raw n).BottomEnd,
        |fA 0 ((chainGoodnessReader n tau d hd).1 edge.1)| := by
  unfold definition73AllEdgeLiteralEquation78Input
  rw [associatedInputQMLiteralEquation78_of_mem (data := moleculeData n) (full n) (by exact le_rfl)
    labels tau fA initialLinks _ (chainTimes_mem_domain n tau)]
  rw [admissibleInitialLinks_eq_one n hn d epsilon labels initialLinks, one_mul]
  apply Finset.prod_congr rfl
  intro edge _
  rw [bottomEndStartTime_eq_zero, literalBottomPhase_eq]

/-- A nonempty reader singleton does not imply a nonzero source input.
The exact additional condition is nonvanishing of the given density at
every original bottom end. -/
theorem chainGoodnessReader_literalInput_ne_zero_iff
    (n : ℕ) (hn : 0 < n) (d : ℕ) (hd : 1 ≤ d) (epsilon : ℝ)
    (tau : PositiveLayerWidth) (labels : NormalizedLineLabeling (raw n))
    (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d)
      (wellFormed n hn) labels epsilon) :
    definition73AllEdgeLiteralEquation78Input (data := moleculeData n) (full n) (by exact le_rfl)
      labels tau fA initialLinks
      ((chainGoodnessReader n tau d hd).1, chainTimes n tau) ≠ 0 ↔
      ∀ edge : (raw n).BottomEnd,
        fA 0 ((chainGoodnessReader n tau d hd).1 edge.1) ≠ 0 := by
  rw [chainGoodnessReader_literalInput_eq_prod n hn d hd epsilon tau labels fA initialLinks]
  simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left, abs_ne_zero]

/-- The same exact input value on the paper's real-time integrated
carrier, at the inverse of the original all-edge reader. -/
theorem chainGoodnessReader_realLiteralInput_eq_prod
    (n : ℕ) (hn : 0 < n) (d : ℕ) (hd : 1 ≤ d) (epsilon : ℝ)
    (tau : PositiveLayerWidth) (labels : NormalizedLineLabeling (raw n))
    (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d)
      (wellFormed n hn) labels epsilon) :
    definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input (data := moleculeData n)
        (full n) (by exact le_rfl) labels tau fA initialLinks)
      (((raw n).toyFullRealAssociatedReaderEquiv (full n) d).symm
        (chainGoodnessReader n tau d hd)) =
      ∏ edge : (raw n).BottomEnd,
        |fA 0 ((chainGoodnessReader n tau d hd).1 edge.1)| := by
  let nnPoint :=
    (definition73FullAssociatedVariablesAllEdgeMeasurableEquiv
      (data := moleculeData n) (d := d) (full n)).symm
      ((chainGoodnessReader n tau d hd).1, chainTimes n tau)
  have hpoint :
      ((raw n).toyFullRealAssociatedReaderEquiv (full n) d).symm
        (chainGoodnessReader n tau d hd) =
      definition73AssociatedTimeCoe d (raw n) nnPoint := by
    rfl
  rw [hpoint, definition73RealTimeZeroExtension_timeCoe]
  change definition73AllEdgeLiteralEquation78Input (data := moleculeData n)
    (full n) (by exact le_rfl) labels tau fA initialLinks
    ((definition73FullAssociatedVariablesAllEdgeMeasurableEquiv
      (data := moleculeData n) (d := d) (full n)) nnPoint) = _
  dsimp only [nnPoint]
  rw [MeasurableEquiv.apply_symm_apply]
  exact chainGoodnessReader_literalInput_eq_prod n hn d hd epsilon tau labels fA initialLinks

/-- The entire selected literal-Q branch has nonempty reader support
exactly when the given density is nonzero at every original bottom end.
The branch is the actual singleton preimage indicator of the supplied Q. -/
theorem chainGoodnessReader_literalBranch_support_nonempty_iff
    (n : ℕ) (hn : 0 < n) (d : ℕ) (hd : 1 ≤ d) (epsilon : ℝ)
    (tau : PositiveLayerWidth) (labels : NormalizedLineLabeling (raw n))
    (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d)
      (wellFormed n hn) labels epsilon) :
    let Q := definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input (data := moleculeData n)
        (full n) (by exact le_rfl) labels tau fA initialLinks)
    let coordinates := (raw n).toyFullRealAssociatedReaderEquiv (full n) d
    let reader := chainGoodnessReader n tau d hd
    (coordinates '' Function.support ((coordinates ⁻¹' {reader}).indicator Q)).Nonempty ↔
      ∀ edge : (raw n).BottomEnd, fA 0 (reader.1 edge.1) ≠ 0 := by
  dsimp only
  rw [Set.image_nonempty, (raw n).toy_reader_singleton_support_nonempty_iff]
  rw [chainGoodnessReader_realLiteralInput_eq_prod n hn d hd epsilon tau labels fA initialLinks]
  simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left, abs_ne_zero]

/-- The exact epsilon gap makes every structural 33 piece good on the
whole selected literal-Q branch. The density may vanish: goodness here
does not assert nonempty Q support or any collision-supported contribution. -/
theorem chainGoodnessReader_literalBranch_good
    (n : ℕ) (hn : 0 < n) (d : ℕ) (hd : 1 ≤ d) (epsilon : ℝ)
    (tau : PositiveLayerWidth) (labels : NormalizedLineLabeling (raw n))
    (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d)
      (wellFormed n hn) labels epsilon)
    (hsmall : initialLinkFarFactor d epsilon ≤
      (tau.1 : ℝ) / (2 * ((n : ℝ) + 1))) :
    let Q := definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input (data := moleculeData n)
        (full n) (by exact le_rfl) labels tau fA initialLinks)
    let coordinates := (raw n).toyFullRealAssociatedReaderEquiv (full n) d
    let reader := chainGoodnessReader n tau d hd
    (raw n).ToyAllThirtyThreeGood (layers n) d epsilon
      (coordinates '' Function.support ((coordinates ⁻¹' {reader}).indicator Q)) := by
  apply (raw n).toy_reader_singleton_branch_good
  exact (chainGoodnessSupport_good n hn tau d hd epsilon hsmall).2

end
end Boltzmann.Molecule.ToyLayerChainFixture

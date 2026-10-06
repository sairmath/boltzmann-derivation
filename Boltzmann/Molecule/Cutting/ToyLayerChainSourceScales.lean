module

public import Boltzmann.Molecule.Cutting.ToyLayerChainGoodScales
public import Boltzmann.Molecule.Cutting.ToyLayerChainInput

/-!
# The same fixed scales on an actual literal-Q split branch

The complete fixed-scale conclusion, including its original natural-labeled
exact-F representative, original layer choices, strict paired-bond deficit,
size bounds, and singleton goodness, is retained unchanged. Only after the
same parameter witness is fixed do we quantify over normalized labels, the
given density, and an admissible initial-link factor at that very epsilon.
Those input readers do not change the original atoms, edges, or natural
labels in the exact-F clause.

The new conclusions concern the entire reader-image support of the actual
singleton-preimage indicator branch of the literal equation-(7.8) input on
the real integrated carrier. Its goodness is inherited from the already
proved singleton statement. Its nonemptiness has the exact bottom-density
criterion; no positivity or nonvanishing assumption is added. The complement
branch, collision kernels, physical trajectories, and nonzero integral
contributions are not conclusions of this theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyLayerChainFixture

noncomputable section

attribute [local instance] Classical.propDecidable

local instance : LinearOrder (AtomLayer bounds) :=
  inferInstanceAs (LinearOrder {layer : ℕ // layer ∈ Finset.Icc bounds.ellLo bounds.ellHi})

/-- The original quantified scale witness also gives whole-branch goodness
for every supplied normalized literal-input reading at that same epsilon,
with an exact nonempty-support criterion on the original bottom ends.
The epsilon witness precedes all input labels, densities and link factors. -/
theorem selected_fixedScales_arbitrarily_small_with_size_and_source_goodness (C : ℝ) (hC : 2 ≤ C) :
    ∃ n : ℕ, ∃ hn : 2 ≤ n, ∃ hlarge : C ^ 2 * 3 < (n : ℝ) + 6,
      ∀ (C' : ℝ) (_ : 1 ≤ C')
        (d L : ℕ) (tau : PositiveLayerWidth) (hd : 1 ≤ d) (_ : 2 ≤ L)
        (Gamma : ℕ) (_ : 1 ≤ Gamma) (Cstar : ℝ) (_ : 0 < Cstar)
        (delta : ℝ) (_ : 0 < delta),
      let previous := ToyLayerSelection.choose Finset.univ (layers n).toyCrossingCount C
        ((labeled n (by omega)).definition71Rho : ℝ)
        (upper_candidates_nonempty n (by omega) hC hlarge)
      let upper := ToyLayerSelection.upperSuccessor (layers n) C
        ((labeled n (by omega)).definition71Rho : ℝ)
        (upper_candidates_nonempty n (by omega) hC hlarge)
        (top_threshold n (by omega) hlarge)
      ∃ parameters : Proposition325Parameters, ∃ hLayers : 2 ≤ parameters.L,
        parameters.scaleDimension = d ∧ parameters.L = L ∧ parameters.tau = tau ∧
        parameters.Gamma = Gamma ∧ parameters.Cstar = Cstar ∧
        parameters.epsilon < delta ∧
        (parameters.A parameters.L : ℝ) = |Real.log parameters.epsilon| ∧
        (∀ k, k ≤ parameters.L → (parameters.Lambda k : ℝ) =
          (parameters.A k : ℝ) ^ (10 * d)) ∧
        (∀ k, 1 ≤ k → k ≤ parameters.L → (parameters.A (k - 1) : ℝ) =
          (parameters.Lambda k : ℝ) ^ (10 * d)) ∧
        MoleculeData.ExactIsFRepresentative
          (parameters.fParameters ⟨2, Finset.mem_Icc.mpr ⟨by omega, hLayers⟩⟩)
          (labeled n (by omega)) ∧
        (raw n).IsFull ∧ (raw n).IsCMolecule ∧ (raw n).NoTwoOvSegments ∧
        initialLinkLabelSet (labeled n (by omega)) = ∅ ∧
        (∀ layer, ((raw n).inducedBondMultigraph (orientation n)
          ((layers n).atomsAt layer)).IsForest) ∧
        ToyLayerSelection.candidates Finset.univ (layers n).toyCrossingCount C
          ((labeled n (by omega)).definition71Rho : ℝ) = {bounds.bottom} ∧
        previous = bounds.bottom ∧ upper = bounds.top ∧
        ToyLayerSelection.candidates (ToyLayerSelection.belowUpper upper)
          ((layers n).toyConnectionCount (orientation n) previous upper)
          C' ((layers n).toyCrossingCount previous) = {bounds.bottom} ∧
        (∃ hLower : (ToyLayerSelection.candidates (ToyLayerSelection.belowUpper upper)
            ((layers n).toyConnectionCount (orientation n) previous upper)
            C' ((layers n).toyCrossingCount previous)).Nonempty,
          let lower := ToyLayerSelection.choose (ToyLayerSelection.belowUpper upper)
            ((layers n).toyConnectionCount (orientation n) previous upper)
            C' ((layers n).toyCrossingCount previous) hLower
          lower = bounds.bottom ∧
          (layers n).toyExceptionalComponents (orientation n)
            ((layers n).toyMiddleAtoms lower upper)
            ((layers n).linesCrossingAt previous) = ∅ ∧
          ((layers n).toyPairedCrossBonds (orientation n) lower upper).card <
            (layers n).toyConnectionCount (orientation n) previous upper lower) ∧
        ((raw n).atomNumber : ℝ) ≤ |Real.log parameters.epsilon| ^ parameters.Cstar ∧
        ((raw n).particleLineNumber : ℝ) ≤ |Real.log parameters.epsilon| ^ parameters.Cstar ∧
        (chainGoodnessSupport n tau d hd).Nonempty ∧
        (raw n).ToyAllThirtyThreeGood (layers n) d parameters.epsilon
          (chainGoodnessSupport n tau d hd) ∧
        ∀ (labels : NormalizedLineLabeling (raw n)) (fA : ApproximateOneParticleDensity d)
          (initialLinks : AdmissibleInitialLinkFactor (d := d)
            (wellFormed n (by omega)) labels parameters.epsilon),
          let Q := definition73RealTimeZeroExtension
            (definition73FullLiteralEquation78Input (data := moleculeData n)
              (full n) (by exact le_rfl) labels tau fA initialLinks)
          let coordinates := (raw n).toyFullRealAssociatedReaderEquiv (full n) d
          let reader := chainGoodnessReader n tau d hd
          let support := coordinates '' Function.support
            ((coordinates ⁻¹' {reader}).indicator Q)
          (raw n).ToyAllThirtyThreeGood (layers n) d parameters.epsilon support ∧
          (support.Nonempty ↔
            ∀ edge : (raw n).BottomEnd, fA 0 (reader.1 edge.1) ≠ 0) := by
  obtain ⟨n, hn, hlarge, hfamily⟩ :=
    selected_fixedScales_arbitrarily_small_with_size_and_goodness C hC
  refine ⟨n, hn, hlarge, ?_⟩
  intro C' hC' d L tau hd hL Gamma hGamma Cstar hCstar delta hdelta
  dsimp only
  obtain ⟨parameters, hLayers, hdimension, hheight, hwidth, hgamma, hstar,
      hepsilon, hterminal, hlambda, hprevious, hF, hfull, hCmol, hnoTwo,
      hH0, hforests, hupperCandidates, hpreviousChoice, hupperChoice,
      hlowerCandidates, hlower, hatomSize, hlineSize, hsupport, hgood⟩ :=
    hfamily C' hC' d L tau hd hL Gamma hGamma Cstar hCstar delta hdelta
  refine ⟨parameters, hLayers, hdimension, hheight, hwidth, hgamma, hstar,
    hepsilon, hterminal, hlambda, hprevious, hF, hfull, hCmol, hnoTwo,
    hH0, hforests, hupperCandidates, hpreviousChoice, hupperChoice,
    hlowerCandidates, hlower, hatomSize, hlineSize, hsupport, hgood, ?_⟩
  intro labels fA initialLinks
  constructor
  · exact (raw n).toy_reader_singleton_branch_good (full n) (layers n) d parameters.epsilon
      (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input (data := moleculeData n)
          (full n) (by exact le_rfl) labels tau fA initialLinks))
      (chainGoodnessReader n tau d hd) hgood
  · exact chainGoodnessReader_literalBranch_support_nonempty_iff n (by omega) d hd
      parameters.epsilon tau labels fA initialLinks

end
end Boltzmann.Molecule.ToyLayerChainFixture

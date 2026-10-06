module

public import Boltzmann.Molecule.Cutting.ToyLayerChainSourceScales
public import Boltzmann.Molecule.Cutting.ToyLayerChainSourceClauses
public import Boltzmann.Molecule.Cutting.ToyLayerChainTopCycle

/-!
# A single finite source-interface boundary at the original chosen scales

The existing SourceScales witness supplies the same original chain and the
same epsilon throughout this statement. Its one call uses a smaller positive
threshold to bound the sum of the original atom and line counts as well as
each count separately. The displayed finite source clauses
are attached pointwise using their existing original line, cluster, root,
endpoint, and closed-prefix carriers. No new certificate predicate is defined.
The strict deficit concerns the original successive maximum choices and the
original counted lines; no replacement count or upper-incidence premise is
introduced.

The quantifier order is unchanged: C is fixed first, n is then chosen before
C', dimension, cap height, time width, recollision cap, size exponent, and
arbitrarily small epsilon. The natural labeling in ExactF stays fixed. Only
after epsilon is fixed are normalized literal-input labels, the supplied
density, and admissible initial-link factors quantified. The selected actual
literal-Q branch is good on its whole reader-image support; its nonemptiness
is exactly conditional on the displayed bottom-density values being nonzero.

This is a finite-interface result, not general Proposition 10.4 or a physical
counterexample to the paper. In particular, it does not assert the independent
constant-order hypothesis `K * (C') ^ ellHi <= C` used by the source-facing
Proposition 11.24 wrappers. Since C is chosen before the arbitrary C', that
inequality does not follow without restricting the later constants. The
caller can impose that separate order when choosing C before invoking this
theorem, after fixing C' and K. The
physical layer interval remains [1,2]; the later parameter L is a cap height.
No collision-supported trajectory, nonzero kernel contribution, good
complement branch, or complete analytic constant hierarchy is supplied here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyLayerChainFixture

noncomputable section

attribute [local instance] Classical.propDecidable

local instance : LinearOrder (AtomLayer bounds) :=
  inferInstanceAs (LinearOrder {layer : ℕ // layer ∈ Finset.Icc bounds.ellLo bounds.ellHi})

/-- One unchanged fixed-scale witness simultaneously satisfies the displayed
finite source conditions, original actual selections and paired deficit,
and the whole selected literal-Q branch goodness/nonemptiness criterion.
The constant hierarchy and physical-kernel conclusions remain outside this
finite interface, as specified above. -/
theorem selected_fixedScales_finite_source_boundary (C : ℝ) (hC : 2 ≤ C) :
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
        (((raw n).atomNumber + (raw n).particleLineNumber : ℕ) : ℝ) ≤
          |Real.log parameters.epsilon| ^ parameters.Cstar ∧
        (chainGoodnessSupport n tau d hd).Nonempty ∧
        (raw n).ToyAllThirtyThreeGood (layers n) d parameters.epsilon
          (chainGoodnessSupport n tau d hd) ∧
        (∀ layer : AtomLayer bounds, (layers n).linesOccurringAt layer = Finset.univ) ∧
        (layers n).linesCrossingAt bounds.top = (layers n).rootLines ∧
        ((layers n).linesCrossingAt bounds.top).image (labeled n (by omega)).labels =
          (labeled n (by omega)).labels.rootLabelSet (layers n) ∧
        (layers n).linesCrossingAt bounds.bottom =
          (layers n).linesOccurringAt bounds.bottom ∩
            (layers n).linesOccurringAt bounds.top ∧
        (∀ (layer : AtomLayer bounds)
            (cluster : (moleculeData n).ExactLayerCluster layer),
          (moleculeData n).exactLayerClusterRecollisionNumber
            (wellFormed n (by omega)) layer cluster = 0) ∧
        (∀ layer : AtomLayer bounds,
          (moleculeData n).Definition320ClauseBAt (wellFormed n (by omega)) layer) ∧
        (∀ line : (raw n).Line,
          (labeled n (by omega)).labels line ∈ initialLinkLabelSet (labeled n (by omega)) →
          let bottom := (wellFormed n (by omega)).lineEndWellFormed.bottomEndOf line
          ((moleculeData n).links.linksAtEnd bottom).card = 1 ∨
            ((moleculeData n).links.linksAtEnd bottom).card = 2) ∧
        (∀ (layer : AtomLayer bounds) (line : (raw n).Line),
          line ∈ (layers n).linesCrossingAt layer →
          (∃ other ∈ (layers n).linesCrossingAt layer, other ≠ line ∧
            (raw n).LinesConnectedVia
              ((layers n).toySelectedAtoms bounds.bottom layer) line other) ∨
          (raw n).LineConnectedToCycleWithin (orientation n)
            ((layers n).toySelectedAtoms bounds.bottom layer) line) ∧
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
    selected_fixedScales_arbitrarily_small_with_size_and_source_goodness C hC
  refine ⟨n, hn, hlarge, ?_⟩
  intro C' hC' d L tau hd hL Gamma hGamma Cstar hCstar delta hdelta
  dsimp only
  let B : ℝ := (((raw n).atomNumber + (raw n).particleLineNumber : ℕ) : ℝ)
  have hB : 0 ≤ B := Nat.cast_nonneg _
  have hsmall : 0 < min delta (Real.exp (-(B ^ Cstar⁻¹))) :=
    lt_min hdelta (Real.exp_pos _)
  obtain ⟨parameters, hLayers, hdimension, hheight, hwidth, hgamma, hstar,
      hepsilon, hterminal, hlambda, hprevious, hF, hfull, hCmol, hnoTwo,
      hH0, hforests, hupperCandidates, hpreviousChoice, hupperChoice,
      hlowerCandidates, hlower, hatomSize, hlineSize, hsupport, hgood, hliteral⟩ :=
    hfamily C' hC' d L tau hd hL Gamma hGamma Cstar hCstar
      (min delta (Real.exp (-(B ^ Cstar⁻¹)))) hsmall
  have hsum : B ≤ |Real.log parameters.epsilon| ^ parameters.Cstar := by
    have hlog : Real.log parameters.epsilon < -(B ^ Cstar⁻¹) :=
      (Real.log_lt_iff_lt_exp parameters.epsilon_positive).2
        (hepsilon.trans_le (min_le_right _ _))
    have hthreshold : B ^ Cstar⁻¹ ≤ |Real.log parameters.epsilon| := by
      calc
        B ^ Cstar⁻¹ ≤ -Real.log parameters.epsilon := by linarith
        _ ≤ |Real.log parameters.epsilon| := neg_le_abs _
    have hp := Real.rpow_le_rpow (Real.rpow_nonneg hB _) hthreshold hCstar.le
    rw [hstar]
    simpa only [Real.rpow_inv_rpow hB hCstar.ne'] using hp
  refine ⟨parameters, hLayers, hdimension, hheight, hwidth, hgamma, hstar,
    hepsilon.trans_le (min_le_left _ _), hterminal, hlambda, hprevious, hF, hfull, hCmol, hnoTwo,
    hH0, hforests, hupperCandidates, hpreviousChoice, hupperChoice,
    hlowerCandidates, hlower, hatomSize, hlineSize, hsum, hsupport, hgood,
    chain_linesOccurringAt_eq_univ n, ?_, ?_, chain_adjacent_crossing_eq_intersection n,
    exact_cluster_recollision_zero n (by omega), clauseB n (by omega),
    chain_initial_root_bottom_link_degree n (by omega), root_prefix_alternative n hn,
    hliteral⟩
  · exact (layers n).linesCrossingAt_top_eq_rootLines
  · exact congrArg (fun rootLines : Finset (raw n).Line =>
      rootLines.image (labeled n (by omega)).labels)
      ((layers n).linesCrossingAt_top_eq_rootLines)

end
end Boltzmann.Molecule.ToyLayerChainFixture

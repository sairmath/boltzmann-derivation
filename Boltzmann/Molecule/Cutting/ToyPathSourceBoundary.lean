module

public import Boltzmann.Molecule.Cutting.ToyPathGoodScales
public import Boltzmann.Molecule.Cutting.ToyPathRootAlternatives
public import Boltzmann.Molecule.Cutting.ToyPathConstantRegime
public import Boltzmann.Molecule.Cutting.ToyPathSourceClauses
public import Boltzmann.Molecule.Cutting.ToyScheduledInput

/-!
# One native candidate, its original root alternatives and literal Q branch

The fixed-scale witness, native source caps, two successive maxima and
unchanged paired-bond deficit are retained together. Each actual root obeys
the original closed-prefix alternative. On that same candidate and epsilon,
a genuine measurable singleton/complement split of the given literal Q has
all-33 goodness on its entire selected support. Branch nonemptiness has
exactly the displayed original bottom-density premise.

C is fixed before m and all later scales. The independent quantitative
comparison K*(C')^2 <= C restricts which later constants instantiate the
paper's qualitative regime; it is not claimed for arbitrary later C'. No
physical collision, nonzero Delta contribution or general Proposition 10.4
is asserted. The physical layers are [1,2], independent of the ambient L.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathSequence

open Boltzmann.HardSphere
open Classical

noncomputable section

local instance {bounds : LayerBounds} : LinearOrder (AtomLayer bounds) :=
  inferInstanceAs (LinearOrder {layer : ℕ // layer ∈ Finset.Icc bounds.ellLo bounds.ellHi})

/-- Same-witness source boundary: actual NoTwo, exact F, literal sizes,
selected count deficit, pointwise original root alternatives, and all-good
selected original-Q support, with its exact density nonemptiness criterion. -/
theorem candidate_selected_fixedScales_literal_source_boundary (C : ℝ) (hC : 2 ≤ C) :
    ∃ m : ℕ, ∃ _ : 2 ≤ m, ∃ hlarge : C ^ 2 * 3 < 2 * (m : ℝ) + 7,
      ∀ (C' : ℝ) (_ : 1 ≤ C') (K : ℝ) (_ : 0 < K) (_ : K * C' ^ 2 ≤ C)
        (d L : ℕ) (tau : PositiveLayerWidth) (hd : 1 ≤ d) (_ : 2 ≤ L)
        (Gamma : ℕ) (_ : 1 ≤ Gamma) (Cstar : ℝ) (_ : 0 < Cstar)
        (delta : ℝ) (_ : 0 < delta),
      ∃ parameters : Proposition325Parameters, ∃ hLayers : 2 ≤ parameters.L,
        ∃ hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1,
        ∃ hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2,
        parameters.scaleDimension = d ∧ parameters.L = L ∧ parameters.tau = tau ∧
        parameters.Gamma = Gamma ∧ parameters.Cstar = Cstar ∧
        parameters.epsilon < delta ∧
        initialLinkFarFactor d parameters.epsilon < (tau.1 : ℝ) / (4 * (m : ℝ) + 4) ∧
        (parameters.A parameters.L : ℝ) = |Real.log parameters.epsilon| ∧
        (∀ k, k ≤ parameters.L → (parameters.Lambda k : ℝ) =
          (parameters.A k : ℝ) ^ (10 * d)) ∧
        (∀ k, 1 ≤ k → k ≤ parameters.L → (parameters.A (k - 1) : ℝ) =
          (parameters.Lambda k : ℝ) ^ (10 * d)) ∧
        2 * m + 4 ≤ parameters.A 2 ∧
        terminalRoots m ⊆ paperParticleLabelSet (parameters.A 2) ∧
        let M := candidate parameters hLayers m hcap₁ hcap₂
        let previous := ToyLayerSelection.choose Finset.univ M.data.layers.toyCrossingCount C
          (M.definition71Rho : ℝ)
          (candidate_upper_candidates_nonempty parameters hLayers m hcap₁ hcap₂ hC hlarge)
        let upper := ToyLayerSelection.upperSuccessor M.data.layers C (M.definition71Rho : ℝ)
          (candidate_upper_candidates_nonempty parameters hLayers m hcap₁ hcap₂ hC hlarge)
          (candidate_top_threshold parameters hLayers m hcap₁ hcap₂ hlarge)
        MoleculeData.ExactIsFRepresentative
          (parameters.fParameters (terminalLayer parameters hLayers)) M ∧
        M.data.incidence.IsFull ∧ M.data.incidence.IsCMolecule ∧ M.data.incidence.NoTwoOvSegments ∧
        initialLinkLabelSet M = ∅ ∧
        (∀ layer, (M.data.incidence.inducedBondMultigraph M.wellFormed.bondOrientation
          (M.data.layers.atomsAt layer)).IsForest) ∧
        M.definition71Rho = 2 * m + 7 ∧
        (M.data.incidence.atomNumber : ℝ) ≤ |Real.log parameters.epsilon| ^ parameters.Cstar ∧
        (M.data.incidence.particleLineNumber : ℝ) ≤
          |Real.log parameters.epsilon| ^ parameters.Cstar ∧
        ((M.data.incidence.atomNumber + M.data.incidence.particleLineNumber : ℕ) : ℝ) ≤
          |Real.log parameters.epsilon| ^ parameters.Cstar ∧
        ToyLayerSelection.candidates Finset.univ M.data.layers.toyCrossingCount C
          (M.definition71Rho : ℝ) = {M.data.layers.bounds.bottom} ∧
        previous = M.data.layers.bounds.bottom ∧ upper = M.data.layers.bounds.top ∧
        ToyLayerSelection.candidates (ToyLayerSelection.belowUpper upper)
          (M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper)
          C' (M.data.layers.toyCrossingCount previous) = {M.data.layers.bounds.bottom} ∧
        ∃ hLower : (ToyLayerSelection.candidates (ToyLayerSelection.belowUpper upper)
            (M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper)
            C' (M.data.layers.toyCrossingCount previous)).Nonempty,
          let lower := ToyLayerSelection.choose (ToyLayerSelection.belowUpper upper)
            (M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper)
            C' (M.data.layers.toyCrossingCount previous) hLower
          lower = M.data.layers.bounds.bottom ∧
          M.data.layers.toyExceptionalComponents M.wellFormed.bondOrientation
            (M.data.layers.toyMiddleAtoms lower upper)
            (M.data.layers.linesCrossingAt previous) = ∅ ∧
          M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper lower =
            2 * m + 4 ∧
          (M.data.layers.toyPairedCrossBonds M.wellFormed.bondOrientation lower upper).card + 2 ≤
            M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper lower ∧
          (M.data.layers.toyPairedCrossBonds M.wellFormed.bondOrientation lower upper).card <
            M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper lower ∧
          K * C' ^ M.data.layers.bounds.ellHi ≤ C ∧
          ((M.labels.rootLabelSet M.data.layers).card : ℝ) / M.definition71Rho < 1 / C ^ 2 ∧
          ((M.labels.rootLabelSet M.data.layers).card : ℝ) /
            (M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper lower : ℝ) <
              1 / C ∧
          (∀ layer : AtomLayer M.data.layers.bounds, M.data.layers.linesOccurringAt layer = Finset.univ) ∧
          M.data.layers.linesCrossingAt M.data.layers.bounds.top = M.data.layers.rootLines ∧
          (M.data.layers.linesCrossingAt M.data.layers.bounds.top).image M.labels =
            M.labels.rootLabelSet M.data.layers ∧
          M.data.layers.linesCrossingAt M.data.layers.bounds.bottom =
            M.data.layers.linesOccurringAt M.data.layers.bounds.bottom ∩
              M.data.layers.linesOccurringAt M.data.layers.bounds.top ∧
          (∀ (layer : AtomLayer M.data.layers.bounds) (cluster : M.data.ExactLayerCluster layer),
            M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster = 0) ∧
          (∀ layer : AtomLayer M.data.layers.bounds,
            M.data.Definition320ClauseBAt M.wellFormed layer ∧
              M.data.Definition320ClauseDAt M.wellFormed layer) ∧
          (∀ line : M.data.incidence.Line,
            M.labels line ∈ initialLinkLabelSet M →
            let bottom := M.wellFormed.lineEndWellFormed.bottomEndOf line
            (M.data.links.linksAtEnd bottom).card = 1 ∨ (M.data.links.linksAtEnd bottom).card = 2) ∧
          (∀ (layer : AtomLayer M.data.layers.bounds) (line : M.data.incidence.Line),
            line ∈ M.data.layers.linesCrossingAt layer →
            (∃ other ∈ M.data.layers.linesCrossingAt layer, other ≠ line ∧
              M.data.incidence.LinesConnectedVia
                (M.data.layers.toySelectedAtoms M.data.layers.bounds.bottom layer) line other) ∨
            M.data.incidence.LineConnectedToCycleWithin M.wellFormed.bondOrientation
              (M.data.layers.toySelectedAtoms M.data.layers.bounds.bottom layer) line) ∧
          ∀ (labels : NormalizedLineLabeling M.data.incidence)
            (fA : ApproximateOneParticleDensity d)
            (initialLinks : AdmissibleInitialLinkFactor (d := d)
              M.wellFormed labels parameters.epsilon),
            let schedule := M.wellFormed.parentAcyclic.definition73AtomLinearization
            let reader := M.data.incidence.toyScheduledGoodnessReader M.data.layers schedule tau d hd
            let hpositive : 1 ≤ M.data.layers.bounds.ellLo := by exact Nat.le_refl 1
            let Q := definition73RealTimeZeroExtension
              (definition73FullLiteralEquation78Input
                (candidate_full parameters hLayers m hcap₁ hcap₂)
                hpositive labels tau fA initialLinks)
            let coordinates := M.data.incidence.toyFullRealAssociatedReaderEquiv
              (candidate_full parameters hLayers m hcap₁ hcap₂) d
            let cell := coordinates ⁻¹' {reader}
            MeasurableSet cell ∧ cell.indicator Q + cellᶜ.indicator Q = Q ∧
              M.data.incidence.ToyAllThirtyThreeGood M.data.layers d parameters.epsilon
                (coordinates '' Function.support (cell.indicator Q)) ∧
              ((coordinates '' Function.support (cell.indicator Q)).Nonempty ↔
                ∀ edge : M.data.incidence.BottomEnd,
                  fA (definition73BottomEndStartTime hpositive tau edge)
                    (associatedInputQMLiteralEquation78Phase hpositive tau reader.1 edge) ≠ 0) := by
  obtain ⟨m, hm, hlarge, hfamily⟩ := candidate_selected_fixedScales_with_size_and_gap C hC
  refine ⟨m, hm, hlarge, ?_⟩
  intro C' hC' K _hK hfactor d L tau hd hL Gamma hGamma Cstar hCstar delta hdelta
  let B : ℝ := ((6 * m + 7 : ℕ) : ℝ)
  have hB : 0 ≤ B := Nat.cast_nonneg _
  obtain ⟨parameters, hLayers, hcap₁, hcap₂, hdimension, hheight, hwidth, hgamma, hstar,
      hepsilon, hgap, hterminal, hlambda, hprevious, hA, hlabels, hF, hfull, hCmol, hnoTwo,
      hH0, hforests, hrho, hsizeA, hsizeL, hupperCandidates, hpreviousChoice, hupperChoice,
      hlowerCandidates, hLower, hlowerChoice, hexception, hcount, hbound, hdeficit⟩ :=
    hfamily C' hC' d L tau hd hL Gamma hGamma Cstar hCstar
      (min delta (Real.exp (-(B ^ Cstar⁻¹)))) (lt_min hdelta (Real.exp_pos _))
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
  have htotal :
      (((candidate parameters hLayers m hcap₁ hcap₂).data.incidence.atomNumber +
        (candidate parameters hLayers m hcap₁ hcap₂).data.incidence.particleLineNumber : ℕ) : ℝ) ≤
        |Real.log parameters.epsilon| ^ parameters.Cstar := by
    rw [candidate_atom_particle_count_sum]
    exact hsum
  refine ⟨parameters, hLayers, hcap₁, hcap₂, hdimension, hheight, hwidth, hgamma, hstar,
    hepsilon.trans_le (min_le_left _ _), hgap, hterminal, hlambda, hprevious, hA, hlabels,
    hF, hfull, hCmol, hnoTwo, hH0, hforests, hrho, hsizeA, hsizeL, htotal, hupperCandidates, hpreviousChoice, hupperChoice,
    hlowerCandidates, hLower, hlowerChoice, hexception, hcount, hbound, hdeficit,
    hfactor, candidate_root_div_rho_lt parameters hLayers m hcap₁ hcap₂ hC hlarge,
    ?_, candidate_linesOccurringAt_eq_univ parameters hLayers m hcap₁ hcap₂,
    (candidate parameters hLayers m hcap₁ hcap₂).data.layers.linesCrossingAt_top_eq_rootLines,
    ?_, candidate_adjacent_crossing_eq_intersection parameters hLayers m hcap₁ hcap₂,
    candidate_exact_cluster_recollision_zero parameters hLayers m hcap₁ hcap₂,
    candidate_source_clauseB_clauseD parameters hLayers m hcap₁ hcap₂ (by omega),
    candidate_initial_root_bottom_link_degree parameters hLayers m hcap₁ hcap₂, ?_, ?_⟩
  · rw [hlowerChoice, hpreviousChoice, hupperChoice]
    exact candidate_root_div_connectionCount_lt parameters hLayers m hcap₁ hcap₂ _ hC hlarge
  · exact congrArg (fun roots => roots.image (candidate parameters hLayers m hcap₁ hcap₂).labels)
      (candidate parameters hLayers m hcap₁ hcap₂).data.layers.linesCrossingAt_top_eq_rootLines
  · exact candidate_root_prefix_alternative parameters hLayers m hcap₁ hcap₂ (by omega) _
  · intro labels fA initialLinks
    let M := candidate parameters hLayers m hcap₁ hcap₂
    have hfactor : initialLinkFarFactor d parameters.epsilon ≤
        (tau.1 : ℝ) / (M.data.incidence.atomCount + 1 : ℝ) := by
      change initialLinkFarFactor d parameters.epsilon ≤
        (tau.1 : ℝ) / ((candidate parameters hLayers m hcap₁ hcap₂).data.incidence.atomCount + 1 : ℝ)
      rw [candidate_atomCount]
      push_cast
      convert hgap.le using 1
      congr 1
      ring
    exact M.data.toy_scheduledReader_literalBranch M.wellFormed hfull hCmol
      (by exact Nat.le_refl 1) (candidate_linkCount parameters hLayers m hcap₁ hcap₂)
      M.wellFormed.parentAcyclic.definition73AtomLinearization tau d hd parameters.epsilon
      labels fA initialLinks hfactor

end
end Boltzmann.Molecule.ToyPathSequence

module

public import Boltzmann.Molecule.Cutting.ToyPathCandidateUniformReduction
public import Boltzmann.Molecule.Cutting.ToyPathCandidateReaderGoodness
public import Boltzmann.Molecule.Cutting.ToyPathCandidateReaderInput
public import Boltzmann.Molecule.Cutting.ToyPathSourceBoundary

/-!
# The same source-scale candidate has an actual good reduction reader

The complete existing fixed-scale source boundary is retained, specialized
only to physical dimension three. The same candidate, source parameters,
diameter, layer width, two actual selected maxima, and unchanged paired-bond
deficit are accompanied by a constructed original associated reduction.
Its actual reader has an open all-good neighborhood. The genuine source
initial-value identity makes the original literal Q positive at that reader,
with an exact nonempty all-good singleton branch of the same Q.

The polygon size is fixed before every later scale. The perturbation and
positive goodness gap are selected before the scale family chooses its one
epsilon. No source parameter is silently identified with a different
physical scalar. This does not assert a positive-measure collision-supported
contribution or equality with an independently prescribed flow.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathSequence

open Boltzmann.HardSphere
open Classical
open scoped NNReal

noncomputable section

local instance {bounds : LayerBounds} : LinearOrder (AtomLayer bounds) :=
  inferInstanceAs (LinearOrder {layer : ℕ // layer ∈ Finset.Icc bounds.ellLo bounds.ellHi})

/-- The original complete source boundary and an actual good reduction use
one fixed size and the same arbitrarily small source epsilon. Every original
finite conclusion and literal-Q branch conclusion is retained. -/
theorem candidate_selected_fixedScales_actual_source_realization (C : ℝ) (hC : 2 ≤ C) :
    ∃ m : ℕ, ∃ _ : 2 ≤ m, ∃ hlarge : C ^ 2 * 3 < 2 * (m : ℝ) + 7,
      ∀ (C' : ℝ) (_ : 1 ≤ C') (K : ℝ) (_ : 0 < K) (_ : K * C' ^ 2 ≤ C)
        (L : ℕ) (tau : PositiveLayerWidth) (_ : 2 ≤ L)
        (Gamma : ℕ) (_ : 1 ≤ Gamma) (Cstar : ℝ) (_ : 0 < Cstar)
        (delta : ℝ) (_ : 0 < delta),
      ∃ parameters : Proposition325Parameters, ∃ hLayers : 2 ≤ parameters.L,
        ∃ hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1,
        ∃ hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2,
        parameters.scaleDimension = 3 ∧ parameters.L = L ∧ parameters.tau = tau ∧
        parameters.Gamma = Gamma ∧ parameters.Cstar = Cstar ∧
        parameters.epsilon < delta ∧
        (∃ u : ℝ, 0 < u ∧
          let M := candidate parameters hLayers m hcap₁ hcap₂
          ∃ reduction : AssociatedTopologicalReduction M.data parameters.epsilon
              (toySeparatedPolygonTrajectory m parameters.tau.1 u parameters.epsilon)
              parameters.tau.1,
            reduction.events.eventTime ∈
              definition73AssociatedTimeDomain M.data.layers parameters.tau ∧
            (∀ (segment : M.data.incidence.MaximalOvSegment) (edge : M.data.incidence.Edge),
              edge ∈ segment.val →
              (reduction.segmentPieceEquiv segment).val.particle =
                candidateLineEquivParticle parameters hLayers m hcap₁ hcap₂
                  (M.data.incidence.lineOfEdge edge)) ∧
            (∀ time : ℝ≥0, Nonoverlap parameters.epsilon
              (toySeparatedPolygonTrajectory m parameters.tau.1 u parameters.epsilon time)) ∧
            let reader : Definition73AllEdgeRealAssociatedVariables 3 M.data.incidence :=
              (reduction.toyEdgePhase, reduction.toyAtomTime)
            M.data.incidence.ToyAllThirtyThreeGood M.data.layers 3 parameters.epsilon {reader} ∧
            (∃ U : Set (Definition73AllEdgeRealAssociatedVariables 3 M.data.incidence),
              IsOpen U ∧ reader ∈ U ∧
                M.data.incidence.ToyAllThirtyThreeGood M.data.layers 3 parameters.epsilon U) ∧
            ∀ (source : Proposition325Dependencies 3 parameters),
              Proposition325InitialApproximation source →
              (∀ z : PhasePoint 3, 0 < source.initialOneParticleDensityReal z) →
              let hfull := candidate_full parameters hLayers m hcap₁ hcap₂
              let hpositive : 1 ≤ M.data.layers.bounds.ellLo := le_rfl
              let labels := MoleculeDataIso.canonicalNormalizedLineLabeling M.data
              let initialLinks := AdmissibleInitialLinkFactor.ofBoundary (d := 3)
                M.wellFormed labels parameters.epsilon
                (fun _ => InitialLinkBoundaryConvention.near)
              let Q := definition73RealTimeZeroExtension
                (definition73FullLiteralEquation78Input hfull hpositive labels parameters.tau
                  source.fA initialLinks)
              let coordinates := M.data.incidence.toyFullRealAssociatedReaderEquiv hfull 3
              let cell := coordinates ⁻¹' {reader}
              0 < Q (coordinates.symm reader) ∧
                MeasurableSet cell ∧ Measurable (cell.indicator Q) ∧
                Measurable (cellᶜ.indicator Q) ∧
                cell.indicator Q + cellᶜ.indicator Q = Q ∧
                M.data.incidence.ToyAllThirtyThreeGood M.data.layers 3 parameters.epsilon
                  (coordinates '' Function.support (cell.indicator Q)) ∧
                (coordinates '' Function.support (cell.indicator Q)).Nonempty) ∧
        initialLinkFarFactor 3 parameters.epsilon < (tau.1 : ℝ) / (4 * (m : ℝ) + 4) ∧
        (parameters.A parameters.L : ℝ) = |Real.log parameters.epsilon| ∧
        (∀ k, k ≤ parameters.L → (parameters.Lambda k : ℝ) =
          (parameters.A k : ℝ) ^ (10 * 3)) ∧
        (∀ k, 1 ≤ k → k ≤ parameters.L → (parameters.A (k - 1) : ℝ) =
          (parameters.Lambda k : ℝ) ^ (10 * 3)) ∧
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
            (fA : ApproximateOneParticleDensity 3)
            (initialLinks : AdmissibleInitialLinkFactor (d := 3)
              M.wellFormed labels parameters.epsilon),
            let schedule := M.wellFormed.parentAcyclic.definition73AtomLinearization
            let reader := M.data.incidence.toyScheduledGoodnessReader M.data.layers schedule tau 3 (by decide)
            let hpositive : 1 ≤ M.data.layers.bounds.ellLo := by exact Nat.le_refl 1
            let Q := definition73RealTimeZeroExtension
              (definition73FullLiteralEquation78Input
                (candidate_full parameters hLayers m hcap₁ hcap₂)
                hpositive labels tau fA initialLinks)
            let coordinates := M.data.incidence.toyFullRealAssociatedReaderEquiv
              (candidate_full parameters hLayers m hcap₁ hcap₂) 3
            let cell := coordinates ⁻¹' {reader}
            MeasurableSet cell ∧ cell.indicator Q + cellᶜ.indicator Q = Q ∧
              M.data.incidence.ToyAllThirtyThreeGood M.data.layers 3 parameters.epsilon
                (coordinates '' Function.support (cell.indicator Q)) ∧
              ((coordinates '' Function.support (cell.indicator Q)).Nonempty ↔
                ∀ edge : M.data.incidence.BottomEnd,
                  fA (definition73BottomEndStartTime hpositive tau edge)
                    (associatedInputQMLiteralEquation78Phase hpositive tau reader.1 edge) ≠ 0) := by
  obtain ⟨m, hm, hlarge, hfamily⟩ :=
    candidate_selected_fixedScales_literal_source_boundary C hC
  refine ⟨m, hm, hlarge, ?_⟩
  intro C' hC' K hK hfactor L tau hL Gamma hGamma Cstar hCstar delta hdelta
  obtain ⟨etaR, hetaR, hreductions⟩ :=
    candidate_associated_topological_reduction_uniform_parameters m hm tau
  obtain ⟨etaG, hetaG, hgoodness⟩ :=
    candidate_actual_reader_goodness_family m hm (tau.1 : ℝ) tau.2
  let u := min etaR etaG / 2
  have hu : 0 < u := half_pos (lt_min hetaR hetaG)
  have hubound : u ≤ min etaR etaG := half_le_self (le_of_lt (lt_min hetaR hetaG))
  have huR : u ∈ Set.Ioc 0 etaR := ⟨hu, hubound.trans (min_le_left _ _)⟩
  have huG : u ∈ Set.Ioc 0 etaG := ⟨hu, hubound.trans (min_le_right _ _)⟩
  obtain ⟨gap, hgap, hreaders⟩ := hgoodness u huG
  have hthreshold : 0 < gap ^ (initialLinkUpsilon 3)⁻¹ := Real.rpow_pos_of_pos hgap _
  obtain ⟨parameters, hLayers, hcap₁, hcap₂, hdimension, hheight, hwidth, hgamma, hstar,
      hepsilon, hrest⟩ :=
    hfamily C' hC' K hK hfactor 3 L tau (by decide) hL Gamma hGamma Cstar hCstar
      (min delta (min 1 (gap ^ (initialLinkUpsilon 3)⁻¹)))
      (lt_min hdelta (lt_min zero_lt_one hthreshold))
  have heps : parameters.epsilon ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨parameters.epsilon_positive,
      hepsilon.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hsmall : initialLinkFarFactor 3 parameters.epsilon < gap := by
    have hpower := Real.rpow_lt_rpow parameters.epsilon_positive.le
      (hepsilon.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      (initialLinkUpsilon_pos 3)
    rw [Real.rpow_inv_rpow hgap.le (initialLinkUpsilon_pos 3).ne'] at hpower
    exact hpower
  refine ⟨parameters, hLayers, hcap₁, hcap₂, hdimension, hheight, hwidth, hgamma, hstar,
    hepsilon.trans_le (min_le_left _ _), ?_, hrest⟩
  obtain ⟨reduction, hclock, hdomain, howner, hnonoverlap⟩ :=
    hreductions u huR parameters hLayers hcap₁ hcap₂ parameters.epsilon heps
  obtain ⟨hsingleton, hopen⟩ :=
    hreaders parameters hLayers hcap₁ hcap₂ parameters.epsilon heps reduction hclock hsmall
  subst tau
  refine ⟨u, hu, reduction, hdomain, howner, hnonoverlap, hsingleton, hopen, ?_⟩
  intro source hinitial hpositiveInitial
  exact candidate_actualReader_literalBranch parameters hLayers m hcap₁ hcap₂ 3 _ _
    reduction hdomain source hinitial hpositiveInitial hsingleton

end
end Boltzmann.Molecule.ToyPathSequence

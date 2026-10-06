module

public import Boltzmann.Molecule.Cutting.ToyPathCandidateReaderGoodness
public import Boltzmann.Molecule.Cutting.ToyPathCandidateReaderInput

/-!
# A genuine source-Q branch around an actual good reduction reader

The existing actual-reader family constructs an open good neighborhood;
its preimage through the original full reader chart splits the same literal
source Q. The whole selected support is good and contains that actual
reader. The perturbation interval and gap precede the later source epsilon.

No singleton is used as the selected cell. No assertion of positive mass
for a collision-supported measure, nonzero associated integral, or equality
with an independently prescribed flow is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathSequence

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- The actual-reader goodness family supplies an open, nonempty good
branch of the same genuine literal source input. All source scalars and
original phase/time identities remain those of the supplied actual reduction. -/
theorem candidate_actual_reader_open_input_family
    (m : ℕ) (hm : 2 ≤ m) (tau : PositiveLayerWidth) :
    let alpha := Real.pi / (2 * m + 2)
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / (tau.1 : ℝ)) * Real.sin (angle label)
    let tStar := ((tau.1 : ℝ) * (1 + Real.tan ((0 - 3 / 2) * alpha) / c)) / 2
    let clock := fun u (event :
        {index : Fin 4 × Fin (2 * m + 1) // index.2.val % 2 = index.1.val % 2} ⊕ Unit) =>
      match event with
      | Sum.inl index => toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V
          (toyPolygonPairFirst m index.1.1 index.1.2)
          (toyPolygonPairSecond m index.1.1 index.1.2)
      | Sum.inr _ => tStar
    ∃ eta : ℝ, 0 < eta ∧ ∀ u ∈ Set.Ioc 0 eta,
      ∃ gap : ℝ, 0 < gap ∧
        ∀ (parameters : Proposition325Parameters) (hL : 2 ≤ parameters.L)
          (hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1)
          (hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2),
          parameters.tau = tau → parameters.epsilon < 1 →
          let M := candidate parameters hL m hcap₁ hcap₂
          ∀ reduction : AssociatedTopologicalReduction M.data parameters.epsilon
              (toySeparatedPolygonTrajectory m parameters.tau.1 u parameters.epsilon)
              parameters.tau.1,
            (∀ atom, (reduction.events.eventTime atom : ℝ) =
              clock u (candidateAtomEquivEventIndex parameters hL m hcap₁ hcap₂ atom)) →
            reduction.events.eventTime ∈
              definition73AssociatedTimeDomain M.data.layers parameters.tau →
            initialLinkFarFactor 3 parameters.epsilon < gap →
            ∀ source : Proposition325Dependencies 3 parameters,
              Proposition325InitialApproximation source →
              (∀ z : PhasePoint 3, 0 < source.initialOneParticleDensityReal z) →
              let hfull := candidate_full parameters hL m hcap₁ hcap₂
              let hpositive : 1 ≤ M.data.layers.bounds.ellLo := le_rfl
              let labels := MoleculeDataIso.canonicalNormalizedLineLabeling M.data
              let initialLinks := AdmissibleInitialLinkFactor.ofBoundary (d := 3)
                M.wellFormed labels parameters.epsilon
                (fun _ => InitialLinkBoundaryConvention.near)
              let Q := definition73RealTimeZeroExtension
                (definition73FullLiteralEquation78Input hfull hpositive labels parameters.tau
                  source.fA initialLinks)
              let reader : Definition73AllEdgeRealAssociatedVariables 3 M.data.incidence :=
                (reduction.toyEdgePhase, reduction.toyAtomTime)
              let coordinates := M.data.incidence.toyFullRealAssociatedReaderEquiv hfull 3
              ∃ U : Set (Definition73AllEdgeRealAssociatedVariables 3 M.data.incidence),
                IsOpen U ∧ reader ∈ U ∧
                M.data.incidence.ToyAllThirtyThreeGood M.data.layers 3 parameters.epsilon U ∧
                let cell := coordinates ⁻¹' U
                0 < Q (coordinates.symm reader) ∧ MeasurableSet cell ∧
                  Measurable (cell.indicator Q) ∧ Measurable (cellᶜ.indicator Q) ∧
                  cell.indicator Q + cellᶜ.indicator Q = Q ∧
                  reader ∈ coordinates '' Function.support (cell.indicator Q) ∧
                  M.data.incidence.ToyAllThirtyThreeGood M.data.layers 3 parameters.epsilon
                    (coordinates '' Function.support (cell.indicator Q)) := by
  obtain ⟨eta, heta, hfamily⟩ :=
    candidate_actual_reader_goodness_family m hm (tau.1 : ℝ) tau.2
  refine ⟨eta, heta, ?_⟩
  intro u hu
  obtain ⟨gap, hgap, hreaders⟩ := hfamily u hu
  refine ⟨gap, hgap, ?_⟩
  intro parameters hL hcap₁ hcap₂ hwidth hepsilon
  subst tau
  dsimp only
  intro reduction hclock htimes hsmall source hinitial hpositiveInitial
  obtain ⟨_, U, hopen, hmem, hgood⟩ :=
    hreaders parameters hL hcap₁ hcap₂ parameters.epsilon
      ⟨parameters.epsilon_positive, hepsilon⟩ reduction hclock hsmall
  let M := candidate parameters hL m hcap₁ hcap₂
  let hfull := candidate_full parameters hL m hcap₁ hcap₂
  let hpositive : 1 ≤ M.data.layers.bounds.ellLo := le_rfl
  let labels := MoleculeDataIso.canonicalNormalizedLineLabeling M.data
  let initialLinks := AdmissibleInitialLinkFactor.ofBoundary (d := 3)
    M.wellFormed labels parameters.epsilon (fun _ => InitialLinkBoundaryConvention.near)
  let Q := definition73RealTimeZeroExtension
    (definition73FullLiteralEquation78Input hfull hpositive labels parameters.tau
      source.fA initialLinks)
  let reader : Definition73AllEdgeRealAssociatedVariables 3 M.data.incidence :=
    (reduction.toyEdgePhase, reduction.toyAtomTime)
  let coordinates := M.data.incidence.toyFullRealAssociatedReaderEquiv hfull 3
  let cell := coordinates ⁻¹' U
  have hvalue : 0 < Q (coordinates.symm reader) :=
    candidate_realLiteralInput_pos_of_time_domain parameters hL m hcap₁ hcap₂ 3 source
      hinitial hpositiveInitial reduction.toyEdgePhase reduction.events.eventTime htimes
  have hQ : Measurable Q := measurable_definition73RealTimeZeroExtension
    (measurable_definition73FullLiteralEquation78Input hfull hpositive labels
      parameters.tau source.fA initialLinks)
  obtain ⟨hcell, hsplit, hreader, hselected⟩ :=
    M.data.incidence.toy_open_good_neighborhood_splitting hfull M.data.layers 3
      parameters.epsilon Q reader U hopen hmem hgood hvalue.ne'
  exact ⟨U, hopen, hmem, hgood, hvalue, hcell,
    hQ.indicator hcell, hQ.indicator hcell.compl, hsplit, hreader, hselected⟩

end
end Boltzmann.Molecule.ToyPathSequence

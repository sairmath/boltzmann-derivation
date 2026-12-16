module

public import Boltzmann.Molecule.Cutting.ToyReductionReaderVelocityGap
public import Boltzmann.Molecule.Cutting.ToySeparatedPolygonVelocityRange
public import Boltzmann.Molecule.Cutting.ToySeparatedPolygonTimeGap
public import Boltzmann.Molecule.Cutting.ToyPathCandidatePhysicalReduction

/-!
# Goodness of the original reader of an actual path reduction

One perturbation interval depends only on the original polygon size and
physical layer width. For each fixed positive perturbation, a positive
gap is then fixed before the molecule parameters or diameter are chosen.
The native clock gives time separation, and a fixed finite set of actual
trajectory velocities gives separation of the actual two outgoing readers
at every collision. The existing top-velocity criterion produces an open
all-good neighborhood of the original reduction reader and its singleton.

The theorem concerns a supplied actual reduction with its literal native
clock. It neither assumes a synthetic reader nor constructs a prescribed
operator contribution. Identification of physical scalars with later source
parameter fields and existence of the reduction remain separate results.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathSequence

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- A parameter-independent perturbation bound and then a diameter-independent
gap give all-`{33}` goodness on an open neighborhood of every actual reduction
reader with the original native clock. In particular its original singleton
support is all-good. Every witness uses the same original atoms and edges. -/
theorem candidate_actual_reader_goodness_family
    (m : ℕ) (hm : 2 ≤ m) (tau : ℝ) (htau : 0 < tau) :
    let alpha := Real.pi / (2 * m + 2)
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    let tStar := (tau * (1 + Real.tan ((0 - 3 / 2) * alpha) / c)) / 2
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
        ∀ epsilon ∈ Set.Ioo (0 : ℝ) 1,
          let M := candidate parameters hL m hcap₁ hcap₂
          ∀ reduction : AssociatedTopologicalReduction M.data epsilon
              (toySeparatedPolygonTrajectory m tau u epsilon) ⟨tau, htau.le⟩,
            (∀ atom, (reduction.events.eventTime atom : ℝ) =
              clock u (candidateAtomEquivEventIndex parameters hL m hcap₁ hcap₂ atom)) →
            initialLinkFarFactor 3 epsilon < gap →
            let reader : Definition73AllEdgeRealAssociatedVariables 3 M.data.incidence :=
              (reduction.toyEdgePhase, reduction.toyAtomTime)
            M.data.incidence.ToyAllThirtyThreeGood M.data.layers 3 epsilon {reader} ∧
              ∃ U : Set (Definition73AllEdgeRealAssociatedVariables 3 M.data.incidence),
                IsOpen U ∧ reader ∈ U ∧
                  M.data.incidence.ToyAllThirtyThreeGood M.data.layers 3 epsilon U := by
  obtain ⟨velocityFinite, velocityRange⟩ := toySeparatedPolygonTrajectory_velocity_range m tau
  obtain ⟨velocityGap, hvelocityGap, hvelocity⟩ :=
    toy_reduction_top_velocity_gap_of_finite_range _ velocityFinite
  obtain ⟨eta, heta, htime⟩ := toySeparatedPolygonTrajectory_native_time_gap m hm tau htau
  refine ⟨eta, heta, ?_⟩
  intro u hu
  obtain ⟨timeGap, htimeGap, htimeBound⟩ := htime u hu
  refine ⟨min timeGap velocityGap, lt_min htimeGap hvelocityGap, ?_⟩
  intro parameters hL hcap₁ hcap₂ epsilon _hepsilon
  dsimp only
  intro reduction hclock hsmall
  let M := candidate parameters hL m hcap₁ hcap₂
  let reader : Definition73AllEdgeRealAssociatedVariables 3 M.data.incidence :=
    (reduction.toyEdgePhase, reduction.toyAtomTime)
  have hC := candidate_C parameters hL m hcap₁ hcap₂
  have htimeStrict : ∀ first second : M.data.incidence.Atom, first ≠ second →
      initialLinkFarFactor 3 epsilon < |reader.2 first - reader.2 second| := by
    intro first second hne
    have hindex : candidateAtomEquivEventIndex parameters hL m hcap₁ hcap₂ first ≠
        candidateAtomEquivEventIndex parameters hL m hcap₁ hcap₂ second :=
      fun heq => hne ((candidateAtomEquivEventIndex parameters hL m hcap₁ hcap₂).injective heq)
    have hbound := htimeBound _ _ hindex
    change initialLinkFarFactor 3 epsilon <
      |(reduction.events.eventTime first : ℝ) - (reduction.events.eventTime second : ℝ)|
    rw [hclock first, hclock second]
    exact (hsmall.trans_le (min_le_left _ _)).trans_le hbound
  have hvelocityStrict : ∀ atom : M.data.incidence.Atom,
      ∀ p ∈ M.data.incidence.topPortsAt atom, ∀ q ∈ M.data.incidence.topPortsAt atom,
      M.data.incidence.portEdge p ≠ M.data.incidence.portEdge q →
        initialLinkFarFactor 3 epsilon <
          dist (reader.1 (M.data.incidence.portEdge p)).2
            (reader.1 (M.data.incidence.portEdge q)).2 := by
    intro atom p hp q hq hpq
    exact (hsmall.trans_le (min_le_right _ _)).trans_le
      (hvelocity reduction hC (velocityRange u epsilon) atom p hp q hq hpq)
  obtain ⟨U, hopen, hmem, hgood⟩ :=
    M.data.incidence.toy_exists_open_good_neighborhood_of_top_velocity
      M.wellFormed.linePathWellFormed hC M.wellFormed.parentAcyclic
      M.wellFormed.atomsHaveTwoTopPorts M.wellFormed.atomsHaveTwoBottomPorts
      M.data.layers 3 epsilon reader htimeStrict hvelocityStrict
  refine ⟨hgood.restrict ?_, U, hopen, hmem, hgood⟩
  exact Set.singleton_subset_iff.mpr hmem

end
end Boltzmann.Molecule.ToyPathSequence

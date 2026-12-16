module

public import Boltzmann.Molecule.Definition73ActualReductionTopNullAvoidance
public import Boltzmann.Molecule.Definition73ActualReductionFinalCoordinates
public import Boltzmann.Molecule.Definition73PhysicalInitialBottomCoordinates
public import Boltzmann.Molecule.AssociatedReductionNormalizedInitialCoordinates

/-!
# Actual final configurations avoid null sets at generic physical initial data

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 3.22,
Remark 3.24, Definition 7.3, Proposition 7.5 and Remark 7.6,
printed pages 27--28, 32--33 and 64--67. Fix the original molecule,
positive diameter and layer width, and a measurable ordinary physical
configuration null set BEFORE taking physical-initial almost everywhere.

Every actual normalized reduction starting from a generic initial state
then has its actual final configuration outside that null set. The raw
fiber top-null exclusion, already quantified over ALL normalized output
labelings, is transferred through the genuine physical-to-bottom charts
for ALL input labelings. Only afterward is the reduction's actual labeling
chosen. Its initial-coordinate theorem proves the exact bottom match.

The actual final top reader uses the ORIGINAL horizon and derives strict
terminal-event exclusion from genuine physical-initial genericity. Thus
the actual left-continuous path is read correctly; no outgoing value is
substituted at a terminal collision. The absolute reading time is exactly
original H plus the full clock origin.

No chosen trajectory or reduction is asserted measurable. This is a
uniform null-avoidance theorem for all actual reductions, not an existence
theorem, an everywhere exceptional-set exclusion, a measure-preserving
prescribed flow or the Proposition 7.5 indicator identity. All original
particles, empty ends, labels and time coordinates are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization

open Classical MeasureTheory Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- Every actual normalized reduction from almost every physical initial
configuration avoids a fixed ordinary null set at its ORIGINAL final time.
No measurable choice or extra initial/label/endpoint alignment is needed. -/
theorem ae_definition73PhysicalInitial_actualReduction_final_notMem_of_volume_null
    {data : MoleculeData} {d : ℕ}
    (schedule : data.incidence.Definition73AtomLinearization)
    (hpath : data.incidence.LinePathWellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) (tau : PositiveLayerWidth)
    (nullSet : Set (Configuration d data.incidence.lineCount))
    (hmeas : MeasurableSet nullSet)
    (hnull : (volume : Measure (Configuration d data.incidence.lineCount)) nullSet = 0) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d data.incidence.lineCount)
        (_r : AssociatedTopologicalReduction data epsilon gamma tau.1),
        gamma 0 = initial →
          gamma (associatedTransportTime data tau.1) ∉ nullSet := by
  let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  let readingTime : ℝ := (associatedTransportTime data tau.1 : ℝ) + origin
  have bottomGood :=
    schedule.ae_definition73BottomEndPhase_actualReduction_clockedTop_notMem_of_volume_null
      (data := data) hpath presentations hd he readingTime nullSet hmeas hnull
  have transferred := ae_definition73PhysicalInitial_allNormalizedBottom_coordinates
    hpath.lineEnds origin bottomGood
  filter_upwards [transferred,
    schedule.ae_definition73PhysicalInitial_actualReduction_finalPhase_eq_absoluteTop
      hpath presentations hd he tau] with initial allLabels finalReader
  intro gamma r initialEq
  have permuted :
      (fun particle ↦ gamma 0
        ((r.lineParticleEquiv.symm.trans r.lineParticleEquiv) particle)) = initial := by
    funext particle
    rw [Equiv.trans_apply, Equiv.apply_symm_apply]
    exact congrFun initialEq particle
  have boundary := r.absoluteBottom_eq_clocked_inverse_normalizedInitial r.lineParticleEquiv
  rw [permuted] at boundary
  have avoids := allLabels r.lineParticleEquiv r.lineParticleEquiv
    data.incidence.lineCount gamma tau.1 r boundary
  have configurationEq :
      (fun particle ↦ Kinetic.freeTransport readingTime
        (r.absoluteClockEdgePhase
          (hpath.lineEnds.topEndOf (r.lineParticleEquiv.symm particle)).1)) =
        gamma (associatedTransportTime data tau.1) := by
    funext particle
    obtain ⟨line, rfl⟩ := r.lineParticleEquiv.surjective particle
    rw [Equiv.symm_apply_apply]
    exact (finalReader gamma r initialEq line).symm
  rw [configurationEq] at avoids
  exact avoids

end

end Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization

module

public import Boltzmann.Molecule.Definition73PhysicalInitialBottomCoordinates
public import Boltzmann.Molecule.AssociatedReductionNormalizedInitialCoordinates
public import Boltzmann.Molecule.Definition73AlmostEverywhereActualReductionTimeDomain

/-!
# Genuine physical-initial genericity for every actual normalized reduction

Locked source: arXiv:2408.07818v3, Definitions 3.3 and 3.6--3.8,
Definition 3.22, Remark 3.24, Definition 7.3 and Remark 7.6,
printed pages 26--28, 32--33 and 64--67. Fix the molecule, dimension,
positive diameter and positive layer width BEFORE ordinary initial AE.
Every actual associated reduction of every trajectory starting at that
initial configuration then has regular original absolute-clock coordinates,
times in the WHOLE original strict real domain, and injective atom times.

The exceptional set is transferred from genuine ordinary ALL-bottom
volume through the existing clocked bottom/normalized charts for ALL
finitely many labelings at once. Only afterward is the labeling induced
by the actual reduction selected. Its exact initial-coordinate theorem
cancels the label permutation and identifies the original bottom without
assuming a bottom match, a labeling alignment, or a measurable choice of
trajectory or reduction. This is not an uncountable intersection of AE sets.

The actual physical particle count is the original line count. Every
original line and bottom end, including empty ends, is retained. Actual
reductions retain their own complete physical hypotheses. No reduction
existence, positive mass, arbitrary trajectory uniqueness, prescribed-flow
or oracle identity, printed input-sign correction, or Proposition 7.5 is
asserted. The physical O-event scalar corollary concerns precisely the
original selected overlaps of each actual reduction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization

open Classical MeasureTheory Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {data : MoleculeData} {d : ℕ}

/-- Almost every physical initial configuration works simultaneously for
ALL actual normalized-count reductions, with no supplied bottom alignment. -/
theorem ae_definition73PhysicalInitial_actualReduction_regularContact_domain_injective
    (schedule : data.incidence.Definition73AtomLinearization)
    (hpath : data.incidence.LinePathWellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d data.incidence.lineCount)
        (r : AssociatedTopologicalReduction data epsilon gamma tau.1),
        gamma 0 = initial →
          (∀ atom : data.incidence.Atom,
            (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes) ∈
              (presentations atom).definition73RegularContactStateSet epsilon) ∧
          r.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
          Function.Injective r.absoluteClockAtomTimes := by
  have bottomGood :
      ∀ᵐ bottom : Definition73BottomEndPhaseConfiguration d data.incidence ∂volume,
        ∀ (gamma : RawTrajectory d data.incidence.lineCount)
          (r : AssociatedTopologicalReduction data epsilon gamma tau.1),
          definition73BottomEndPhaseRestriction r.absoluteClockEdgePhase = bottom →
            (∀ atom : data.incidence.Atom,
              (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes) ∈
                (presentations atom).definition73RegularContactStateSet epsilon) ∧
            r.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
            Function.Injective r.absoluteClockAtomTimes := by
    filter_upwards
      [schedule.ae_definition73BottomEndPhase_actualReduction_regularContact
        hpath presentations hd he,
       schedule.ae_definition73BottomEndPhase_actualReduction_mem_realAssociatedTimeDomain_and_injective
        hpath presentations hd he tau] with bottom regular domain
    intro gamma r boundary
    exact ⟨regular data.incidence.lineCount gamma tau.1 r boundary,
      domain data.incidence.lineCount gamma r boundary⟩
  have transferred := ae_definition73PhysicalInitial_allNormalizedBottom_coordinates
    hpath.lineEnds (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)) bottomGood
  filter_upwards [transferred] with initial allLabels
  intro gamma r initialEq
  apply allLabels r.lineParticleEquiv gamma r
  have permuted :
      (fun particle ↦ gamma 0
        ((r.lineParticleEquiv.symm.trans r.lineParticleEquiv) particle)) = initial := by
    funext particle
    rw [Equiv.trans_apply, Equiv.apply_symm_apply]
    exact congrFun initialEq particle
  have boundary := r.absoluteBottom_eq_clocked_inverse_normalizedInitial r.lineParticleEquiv
  rw [permuted] at boundary
  exact boundary

/-- At the same physical-initial genericity level, every selected actual
O-event has nonzero physical contact-normal velocity. -/
theorem ae_definition73PhysicalInitial_actualReduction_overlap_nongrazing
    (schedule : data.incidence.Definition73AtomLinearization)
    (hpath : data.incidence.LinePathWellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d data.incidence.lineCount)
        (r : AssociatedTopologicalReduction data epsilon gamma tau.1),
        gamma 0 = initial →
          ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .O →
            contactNormalVelocityScalar (gamma (r.events.eventTime atom))
              (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf
                (data.incidence.portEdge (presentations atom).bottomFirst))).1.particle
              (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf
                (data.incidence.portEdge (presentations atom).bottomSecond))).1.particle ≠ 0 := by
  filter_upwards
    [schedule.ae_definition73PhysicalInitial_actualReduction_regularContact_domain_injective
      hpath presentations hd he tau] with initial good
  intro gamma r initialEq
  exact (r.absoluteClock_regularContact_iff_overlap_nongrazing presentations).mp
    (good gamma r initialEq).1

end

end Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization

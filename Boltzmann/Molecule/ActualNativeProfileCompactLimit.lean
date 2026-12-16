module

public import Boltzmann.Molecule.ActualJointWholeProfileConsumer
public import Boltzmann.Molecule.ActualRootMaskedCompactLimit
public import Boltzmann.Molecule.Definition73RegularConstructionChoiceIndependence
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# The actual native angular profile has the original compact common limit

Choose the actual C2057 common family and all root tags ONCE, before the
dimension, original fixed phases, diameter, clocks and test. Use the same
concrete normed phase/radial bumps already used by
ActualMaskedCanonicalOrderedLimit and ActualMaskedWholeDomainLimit.
Their positivity, continuity, compact support and unit mass are proved,
not new profile assumptions.

Integrating the positive-profile identity over ALL original fixed phases
identifies its explicit native angular RHS with the exact C2058 ROOT
source at every scale. Thus the already proved source finiteness and ONE
common-scale limit transfer to that RHS. Every selected residual, other
clock, spectator, vector factor and the same joint test remain present.
Presentation-choice independence gives the ORIGINAL regular-source target.

There is no exchange of a scale limit with an inner integral, no freezing
of other shrinking profiles, and no restriction of volume to a zero slice.
This is a compact joint-test limit for one angularized selected native O,
not an iterated native singular kernel or full Proposition 8.18 endpoint.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNativeProfileCompactLimit

open Classical MeasureTheory Filter Set
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualCutTreeRegularContact ActualTerminalClassStarSource
open ActualTerminalPartnerSourceChart ActualTerminalAtomPartition
open ActualTerminalLocalLaws ActualTreeConsumedMasks ActualNonownerNativeCopyFactor
open ActualOrderedNativeElimination ActualJointZeroAnchor
open OriginalMaskedRadialFactor MaskedVectorRemainder
open ActualJointWholeProfileConsumer ActualRootMaskedCompactLimit
open scoped Topology ENNReal InnerProductSpace BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The same actual angular source has finite positive-scale mass and the
original joint compact-test common limit, with concrete canonical local
profiles and no supplied equality, L1, convergence or measurability oracle. -/
theorem exists_actual_native_angular_canonical_compact_limit
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (parts : Finset (TerminalComponent tree))
    (original : data.incidence.Definition73AtomBranchPresentationFamily)
    (shape : ∀ i : {terminal : TerminalComponent tree // terminal ∈ parts},
      (terminalData tree i.val).incidence.PieceIsThree Finset.univ Finset.univ)
    (copy : (i : {terminal : TerminalComponent tree // terminal ∈ parts}) →
      NonOwnerBondAt tree i.val) :
    ∃ (atom : (i : {terminal : TerminalComponent tree // terminal ∈ parts}) →
        (terminalData tree i.val).incidence.Atom)
      (common : data.incidence.Definition73AtomBranchPresentationFamily)
      (active : Finset (TerminalComponent tree)) (inside : active ⊆ parts)
      (incoming outgoing : ↥active → RootCoordinate tree)
      (different : ∀ i : ↥active, incoming i ≠ outgoing i)
      (ownIncoming : ∀ i : ↥active, rootCoordinateOwner tree (incoming i) = i.val)
      (ownOutgoing : ∀ i : ↥active, rootCoordinateOwner tree (outgoing i) = i.val),
      (∀ i : {terminal : TerminalComponent tree // terminal ∈ parts},
        (terminalData tree i.val).incidence.atomKind (atom i) = .O) ∧
      (∀ i : {terminal : TerminalComponent tree // terminal ∈ parts},
        i.val ∈ active ↔ (terminalAtomSigmaEquiv tree ⟨i.val, atom i⟩, true) ∉
          treeConsumedMask tree common) ∧
      (∀ originalAtom : data.incidence.Atom,
        ((terminalAtomSigmaEquiv tree).symm originalAtom).1 ∉ parts →
          common originalAtom = original originalAtom) ∧
      ∀ (schedule : data.incidence.Definition73AtomLinearization)
        (i : ↥active) (d : ℕ) (_hd : 0 < d) (epsilon : ℝ) (_he : 0 < epsilon)
        (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
        (_hQ : Continuous Q) (_hcompact : HasCompactSupport Q)
        (_nonnegativeQ : ∀ state, 0 ≤ Q state),
      let vectorProfile := (⟨1, 2, zero_lt_one, one_lt_two⟩ :
        ContDiffBump (0 : PhasePoint d)).normed volume
      let radialProfile := (⟨1, 2, zero_lt_one, one_lt_two⟩ :
        ContDiffBump (0 : ℝ)).normed volume
      let scaledVectors := fun (scale : ℝ) (_ : data.incidence.Atom) (_ : Bool)
        (point : PhasePoint d) => ENNReal.ofReal
          (scale ^ Module.finrank ℝ (PhasePoint d) * vectorProfile (scale • point))
      let scaledRadial := fun (scale : ℝ) (_ : data.incidence.Atom) (radius : ℝ) =>
        ENNReal.ofReal (scale * radialProfile (scale * radius))
      let keep : ↥active → {terminal : TerminalComponent tree // terminal ∈ parts} :=
        fun j => ⟨j.val, inside j.property⟩
      let originalAtom := fun j : ↥active =>
        terminalAtomSigmaEquiv tree ⟨j.val, atom (keep j)⟩
      let extractionMask := treeConsumedMask tree common ∪ Finset.univ.image
        (fun j : ↥active => (originalAtom j, true))
      let selected : {r : RootCoordinate tree // r ∉ Set.range outgoing} :=
        ⟨incoming i, incoming_not_selected tree active incoming outgoing different
          ownIncoming ownOutgoing i⟩
      let anchor := spectatorRetraction tree active incoming outgoing different
        ownIncoming ownOutgoing (Sum.inr (copy (keep i)).1.val)
      let unequal := copied_anchor_ne_incoming tree active incoming outgoing different
        ownIncoming ownOutgoing i.val (copy (keep i)) i (le_refl _)
      let chart := simultaneousResidualChart tree active incoming outgoing different
        ownIncoming ownOutgoing d
      let rootPairing := fun scale : ℝ =>
        ∫⁻ fixed : Definition73FixedPhaseConfiguration d data.incidence,
          (∫⁻ roots, (∫⁻ times : data.incidence.Atom → ℝ,
            maskedRemainderDensity common epsilon (treeConsumedMask tree common)
              (scaledVectors scale) (scaledRadial scale) (fun state => ENNReal.ofReal (Q state))
              (allEdgeReader tree d fixed (rootBlockReader tree d roots), times)
            ∂Measure.pi (fun _ : data.incidence.Atom => (volume : Measure ℝ)))
            ∂rootBlockMeasure tree d)
          ∂(volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
      let angularPairing := fun scale : ℝ =>
        ∫⁻ fixed : Definition73FixedPhaseConfiguration d data.incidence,
          (∫⁻ residual : ↥active → PhasePoint d,
            (∫⁻ otherTimes : {a : data.incidence.Atom // a ≠ originalAtom i} → ℝ,
              (∫⁻ rest : {r : {r : RootCoordinate tree // r ∉ Set.range outgoing} //
                    r ≠ selected} → PhasePoint d,
                (∫⁻ velocity : Velocity d, ∫⁻ time : ℝ, ∫⁻ radius : Ioi (0 : ℝ),
                  ENNReal.ofReal (radius.val ^ (d - 1)) *
                    ∫⁻ omega : HardSphere.CollisionNormal d,
                      let offset := residualOffset tree active outgoing d
                        (Sum.inr (copy (keep i)).1.val) residual
                      let anchorPhase := offset + rest ⟨anchor, unequal⟩
                      let spectators := Function.update
                        (fun r => if h : r = selected then 0 else rest ⟨r, h⟩) selected
                        (anchorPhase.1 + time • (anchorPhase.2 - velocity) -
                          radius.val • (omega : Velocity d), velocity)
                      let times := Function.update
                        (fun a => if h : a = originalAtom i then 0 else otherTimes ⟨a, h⟩)
                        (originalAtom i) time
                      scaledRadial scale (originalAtom i) (radius.val - epsilon) *
                        (ENNReal.ofReal (radius.val / epsilon) *
                          ENNReal.ofReal (-min
                            (⟪anchorPhase.2 - velocity, (omega : Velocity d)⟫_ℝ) 0)) *
                        ((∏ j : ↥active, scaledVectors scale (originalAtom j) true (residual j)) *
                          remainingAfterRadialFlux common epsilon extractionMask
                            (scaledVectors scale) (scaledRadial scale) (originalAtom i)
                            (fun state => ENNReal.ofReal (Q state))
                            (allEdgeReader tree d fixed
                              (rootBlockReader tree d (chart.symm (residual, spectators))), times))
                      ∂HardSphere.collisionSphereMeasure d
                  ∂(volume.comap (Subtype.val : Ioi (0 : ℝ) → ℝ)))
                ∂Measure.pi (fun _ :
                  {r : {r : RootCoordinate tree // r ∉ Set.range outgoing} // r ≠ selected} =>
                    (volume : Measure (PhasePoint d))))
              ∂Measure.pi (fun _ : {a : data.incidence.Atom // a ≠ originalAtom i} =>
                (volume : Measure ℝ)))
            ∂Measure.pi (fun _ : ↥active => (volume : Measure (PhasePoint d))))
          ∂(volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
      (∀ scale : ℝ, rootPairing scale = angularPairing scale) ∧
      (∀ scale : ℝ, 0 < scale → angularPairing scale < ⊤) ∧
      Tendsto angularPairing atTop
        (𝓝 (∫⁻ state, ENNReal.ofReal (Q state)
          ∂schedule.definition73ScheduledRegularJointMeasure original epsilon)) := by
  obtain ⟨atom, common, active, inside, incoming, outgoing, different, ownIncoming,
    ownOutgoing, kind, activeIff, outside, _nativeIncoming, pairing⟩ :=
    exists_actual_joint_whole_profile_pairing tree parts original shape copy
  refine ⟨atom, common, active, inside, incoming, outgoing, different, ownIncoming,
    ownOutgoing, kind, activeIff, outside, ?_⟩
  intro schedule i d hd epsilon he Q hQ hcompact nonnegativeQ
    vectorProfile radialProfile scaledVectors scaledRadial keep originalAtom extractionMask
    selected anchor unequal chart rootPairing angularPairing
  let phaseBump : ContDiffBump (0 : PhasePoint d) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let realBump : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have vectorMeasurable (scale : ℝ) (a : data.incidence.Atom) (b : Bool) :
      Measurable (scaledVectors scale a b) := by
    have hScale : Continuous (fun point : PhasePoint d => scale • point) :=
      continuous_const_smul scale
    have hDensity : Continuous (fun point : PhasePoint d =>
        scale ^ Module.finrank ℝ (PhasePoint d) * phaseBump.normed volume (scale • point)) :=
      continuous_const.mul (phaseBump.continuous_normed.comp hScale)
    exact hDensity.measurable.ennreal_ofReal
  have radialMeasurable (scale : ℝ) (a : data.incidence.Atom) :
      Measurable (scaledRadial scale a) := by
    have hScale : Continuous (fun radius : ℝ => scale * radius) :=
      continuous_const.mul continuous_id
    have hDensity : Continuous (fun radius : ℝ =>
        scale * realBump.normed volume (scale * radius)) :=
      continuous_const.mul (realBump.continuous_normed.comp hScale)
    exact hDensity.measurable.ennreal_ofReal
  have equal (scale : ℝ) : rootPairing scale = angularPairing scale := by
    apply lintegral_congr
    intro fixed
    exact pairing i d hd fixed epsilon he (scaledVectors scale) (scaledRadial scale)
      (vectorMeasurable scale) (radialMeasurable scale)
      (fun state => ENNReal.ofReal (Q state)) hQ.measurable.ennreal_ofReal
  have originalResult := finite_and_tendsto_actualRootMaskedProfile_regularSource
    tree schedule common hd he Q hQ hcompact nonnegativeQ
    (fun _ _ => vectorProfile) (fun _ => radialProfile)
    (fun _ _ point => phaseBump.nonneg_normed point)
    (fun _ radius => realBump.nonneg_normed radius)
    (fun _ _ => phaseBump.hasCompactSupport_normed)
    (fun _ => realBump.hasCompactSupport_normed)
    (fun _ _ => phaseBump.integral_normed)
    (fun _ => realBump.integral_normed)
  have sourceResult :
      (∀ scale : ℝ, 0 < scale → rootPairing scale < ⊤) ∧
      Tendsto rootPairing atTop
        (𝓝 (∫⁻ state, ENNReal.ofReal (Q state)
          ∂schedule.definition73ScheduledRegularJointMeasure common epsilon)) := by
    simpa only [rootPairing, scaledVectors, scaledRadial, volume_pi] using originalResult
  refine ⟨equal, ?_, ?_⟩
  · intro scale positive
    rw [← equal scale]
    exact sourceResult.1 scale positive
  · have limit := sourceResult.2.congr' (Filter.Eventually.of_forall equal)
    have sameSource := schedule.definition73ScheduledRegularJointMeasure_eq_of_choices
      (d := d) schedule wf.linePathWellFormed common original epsilon
    simpa only [sameSource] using limit

end

end Boltzmann.Molecule.ActualNativeProfileCompactLimit

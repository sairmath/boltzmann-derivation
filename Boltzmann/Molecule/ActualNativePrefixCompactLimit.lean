module

public import Boltzmann.Molecule.ActualWholeNativePrefixIntegral
public import Boltzmann.Molecule.ActualRootMaskedCompactLimit
public import Boltzmann.Molecule.Definition73RegularConstructionChoiceIndependence
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# The SAME actual finite native prefix has the original common compact limit

One invocation of C2086 chooses the actual common presentation, active set
and root tags before every prefix and all analytical data. Concrete normed
phase/radial bumps discharge all profile hypotheses internally. The exact
positive-scale whole-source equality is integrated over ALL original fixed
phases, so the existing ROOT common-limit theorem transfers directly.

Every admissible prefix, including the whole selected execution and the
empty case, retains the full original signed clocks, residuals, spectator
source, remaining profiles and SAME compact nonnegative joint test. Only
the limiting scheduled measure is changed back to the caller's original
presentation by the proved choice-independence theorem.

No inner limit is exchanged, no remaining profile is frozen and no new
source, L1, measurability or convergence premise is supplied. This does not
identify the limit with independently defined ordered native contact kernels or
prove the full Proposition 8.18 legal-operation endpoint.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNativePrefixCompactLimit

open Classical MeasureTheory Filter Set
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalClassStarSource ActualTerminalPartnerSourceChart ActualTerminalAtomPartition
open ActualTerminalLocalLaws ActualTreeConsumedMasks ActualNonownerNativeCopyFactor
open ActualOrderedNativeElimination ActualOrderedComplementZero ActualFinitePrefixIntegral
open ActualWholeNativePrefixIntegral ActualRootMaskedCompactLimit MaskedVectorRemainder
open scoped Topology ENNReal BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The original ROOT source and every actual finite native prefix have
the SAME finite positive-scale pairing and ONE original joint compact limit.
The actual witnesses are selected once; canonical profiles introduce no
new analytical premises and no index of a nonempty active set is required. -/
theorem exists_actual_native_prefix_canonical_compact_limit
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (parts : Finset (TerminalComponent tree))
    (original : data.incidence.Definition73AtomBranchPresentationFamily)
    (shape : ∀ i : {t : TerminalComponent tree // t ∈ parts},
      (terminalData tree i.val).incidence.PieceIsThree Finset.univ Finset.univ)
    (copy : (i : {t : TerminalComponent tree // t ∈ parts}) → NonOwnerBondAt tree i.val) :
    ∃ (atom : (i : {t : TerminalComponent tree // t ∈ parts}) →
        (terminalData tree i.val).incidence.Atom)
      (common : data.incidence.Definition73AtomBranchPresentationFamily)
      (active : Finset (TerminalComponent tree)) (inside : active ⊆ parts)
      (incoming outgoing : ↥active → RootCoordinate tree)
      (different : ∀ i : ↥active, incoming i ≠ outgoing i)
      (ownIncoming : ∀ i : ↥active, rootCoordinateOwner tree (incoming i) = i.val)
      (ownOutgoing : ∀ i : ↥active, rootCoordinateOwner tree (outgoing i) = i.val),
      (∀ i : {t : TerminalComponent tree // t ∈ parts},
        (terminalData tree i.val).incidence.atomKind (atom i) = .O) ∧
      (∀ i : {t : TerminalComponent tree // t ∈ parts}, i.val ∈ active ↔
        (terminalAtomSigmaEquiv tree ⟨i.val, atom i⟩, true) ∉ treeConsumedMask tree common) ∧
      (∀ a : data.incidence.Atom,
        ((terminalAtomSigmaEquiv tree).symm a).1 ∉ parts → common a = original a) ∧
      ∀ (m : ℕ) (_hm : m ≤ (selectedExecutionOrder tree active).length)
        (schedule : data.incidence.Definition73AtomLinearization)
        (d : ℕ) (_hd : 0 < d) (epsilon : ℝ) (_he : 0 < epsilon)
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
      let keep : ↥active → {t : TerminalComponent tree // t ∈ parts} :=
        fun i => ⟨i.val, inside i.property⟩
      let rootPairing := fun scale : ℝ =>
        ∫⁻ fixed : Definition73FixedPhaseConfiguration d data.incidence,
          (∫⁻ roots, (∫⁻ times : data.incidence.Atom → ℝ,
            maskedRemainderDensity common epsilon (treeConsumedMask tree common)
              (scaledVectors scale) (scaledRadial scale) (fun state => ENNReal.ofReal (Q state))
              (allEdgeReader tree d fixed (rootBlockReader tree d roots), times)
            ∂Measure.pi (fun _ : data.incidence.Atom => (volume : Measure ℝ)))
            ∂rootBlockMeasure tree d)
          ∂(volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
      let prefixPairing := fun scale : ℝ =>
        ∫⁻ fixed : Definition73FixedPhaseConfiguration d data.incidence,
          finitePrefixIntegral tree active incoming outgoing different ownIncoming ownOutgoing
            (fun i => atom (keep i)) (fun i => copy (keep i)) common d fixed epsilon
            (scaledVectors scale) (scaledRadial scale) (fun state => ENNReal.ofReal (Q state)) m
          ∂(volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
      (∀ scale : ℝ, rootPairing scale = prefixPairing scale) ∧
      (∀ scale : ℝ, 0 < scale → prefixPairing scale < ⊤) ∧
      Tendsto prefixPairing atTop
        (𝓝 (∫⁻ state, ENNReal.ofReal (Q state)
          ∂schedule.definition73ScheduledRegularJointMeasure original epsilon)) := by
  obtain ⟨atom, common, active, inside, incoming, outgoing, different, ownIncoming,
    ownOutgoing, kind, activeIff, outside, wholeLaw⟩ :=
    exists_actual_whole_source_eq_native_prefix tree parts original shape copy
  refine ⟨atom, common, active, inside, incoming, outgoing, different, ownIncoming,
    ownOutgoing, kind, activeIff, outside, ?_⟩
  intro m hm schedule d hd epsilon he Q hQ hcompact nonnegativeQ
    vectorProfile radialProfile scaledVectors scaledRadial keep rootPairing prefixPairing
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
  have equal (scale : ℝ) : rootPairing scale = prefixPairing scale := by
    apply lintegral_congr
    intro fixed
    exact wholeLaw m hm d hd fixed epsilon he (scaledVectors scale) (scaledRadial scale)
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

end Boltzmann.Molecule.ActualNativePrefixCompactLimit

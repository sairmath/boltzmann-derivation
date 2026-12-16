module

public import Boltzmann.Molecule.ActualNativePrefixCompactLimit
public import Boltzmann.Molecule.ActualNativePrefixTerminalPairing

/-!
# One canonical normalized terminal limit for every actual native prefix

C2087 selects the actual common family and ROOT tags once. C2089's universal
SAME-family equality identifies the independently defined complete-terminal
ordered profile pairing with the original scalar times that source. Concrete
normed bumps supply every profile hypothesis internally. The finite epsilon
scalar then transports positive-scale finiteness and the existing common
joint limit; the target is the caller's ORIGINAL scheduled source multiplied
by its ORIGINAL E_M, not a newly chosen presentation or a replacement measure.

Every admissible finite prefix is simultaneously linked to this one pairing.
The empty active case uses prefix zero and needs no selected index. Consumed
rows, unselected and isolated empty terminals, ALL original fixed phases,
all signed clocks and the SAME compact nonnegative Q remain in the pairing.
No source, L1, alignment or convergence premise is added. This is not an
independent child-limit exchange or a canonical singular-kernel identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNativeTerminalCanonicalLimit

open Classical MeasureTheory Filter Set
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalClassStarSource ActualTerminalPartnerSourceChart ActualTerminalAtomPartition
open ActualTerminalLocalLaws ActualTreeConsumedMasks ActualNonownerNativeCopyFactor
open ActualOrderedNativeElimination ActualOrderedComplementZero ActualFinitePrefixIntegral
open ActualNativePrefixCompactLimit ActualNativePrefixTerminalPairing MaskedVectorRemainder
open scoped Topology ENNReal BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The actual OWN-normalized complete-terminal ordered pairing is finite
at positive common scales and converges jointly to the original normalized
regular source. ONE geometric choice also identifies every admissible native
prefix with this same pairing, before taking the common limit. -/
theorem exists_actual_normalized_terminal_canonical_limit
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
      ∀ (schedule : data.incidence.Definition73AtomLinearization)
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
      let coefficient := ENNReal.ofReal
        (definition73AssociatedEpsilonFactor d data.incidence epsilon)
      let pairing := fun scale : ℝ =>
        orderedNormalizedTerminalPairing tree d common epsilon
          (scaledVectors scale) (scaledRadial scale) (fun state => ENNReal.ofReal (Q state))
      let prefixPairing := fun (m : ℕ) (scale : ℝ) =>
        ∫⁻ fixed : Definition73FixedPhaseConfiguration d data.incidence,
          finitePrefixIntegral tree active incoming outgoing different ownIncoming ownOutgoing
            (fun i => atom (keep i)) (fun i => copy (keep i)) common d fixed epsilon
            (scaledVectors scale) (scaledRadial scale) (fun state => ENNReal.ofReal (Q state)) m
      (∀ scale : ℝ, 0 < scale → pairing scale < ⊤) ∧
      Tendsto pairing atTop
        (𝓝 (∫⁻ state, ENNReal.ofReal (Q state)
          ∂coefficient • schedule.definition73ScheduledRegularJointMeasure original epsilon)) ∧
      (∀ (m : ℕ), m ≤ (selectedExecutionOrder tree active).length →
        ∀ scale : ℝ, coefficient * prefixPairing m scale = pairing scale) := by
  obtain ⟨atom, common, active, inside, incoming, outgoing, different, ownIncoming,
    ownOutgoing, kind, activeIff, outside, compactLaw⟩ :=
    exists_actual_native_prefix_canonical_compact_limit tree parts original shape copy
  refine ⟨atom, common, active, inside, incoming, outgoing, different, ownIncoming,
    ownOutgoing, kind, activeIff, outside, ?_⟩
  intro schedule d hd epsilon he Q hQ hcompact nonnegativeQ
    vectorProfile radialProfile scaledVectors scaledRadial keep coefficient pairing prefixPairing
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
  let rootPairing := fun scale : ℝ =>
    ∫⁻ fixed : Definition73FixedPhaseConfiguration d data.incidence,
      ∫⁻ roots, ∫⁻ times : data.incidence.Atom → ℝ,
        maskedRemainderDensity common epsilon (treeConsumedMask tree common)
          (scaledVectors scale) (scaledRadial scale) (fun state => ENNReal.ofReal (Q state))
          (allEdgeReader tree d fixed (rootBlockReader tree d roots), times)
          ∂Measure.pi (fun _ : data.incidence.Atom => (volume : Measure ℝ))
        ∂rootBlockMeasure tree d
  have sourceEqual (m : ℕ) (hm : m ≤ (selectedExecutionOrder tree active).length)
      (scale : ℝ) : rootPairing scale = prefixPairing m scale :=
    (compactLaw m hm schedule d hd epsilon he Q hQ hcompact nonnegativeQ).1 scale
  have normalizedRoot (scale : ℝ) : coefficient * rootPairing scale = pairing scale :=
    rootPairing_eq_orderedNormalizedTerminalPairing tree d common epsilon he
      (scaledVectors scale) (scaledRadial scale) (vectorMeasurable scale) (radialMeasurable scale)
      (fun state => ENNReal.ofReal (Q state)) hQ.measurable.ennreal_ofReal
  have prefixEqual (m : ℕ) (hm : m ≤ (selectedExecutionOrder tree active).length)
      (scale : ℝ) : coefficient * prefixPairing m scale = pairing scale :=
    (congrArg (fun value : ℝ≥0∞ => coefficient * value) (sourceEqual m hm scale).symm).trans
      (normalizedRoot scale)
  have zeroFacts := compactLaw 0 (Nat.zero_le _) schedule d hd epsilon he
    Q hQ hcompact nonnegativeQ
  have zeroFinite (scale : ℝ) (positive : 0 < scale) : prefixPairing 0 scale < ⊤ :=
    zeroFacts.2.1 scale positive
  have zeroLimit : Tendsto (prefixPairing 0) atTop
      (𝓝 (∫⁻ state, ENNReal.ofReal (Q state)
        ∂schedule.definition73ScheduledRegularJointMeasure original epsilon)) := zeroFacts.2.2
  have coefficientFinite : coefficient ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨?_, ?_, prefixEqual⟩
  · intro scale positive
    rw [← prefixEqual 0 (Nat.zero_le _) scale]
    exact ENNReal.mul_lt_top coefficientFinite.lt_top (zeroFinite scale positive)
  · have multiplied := ENNReal.Tendsto.const_mul zeroLimit (Or.inr coefficientFinite)
    have transported := multiplied.congr'
      (Filter.Eventually.of_forall (prefixEqual 0 (Nat.zero_le _)))
    simpa only [lintegral_smul_measure, smul_eq_mul] using transported

end

end Boltzmann.Molecule.ActualNativeTerminalCanonicalLimit

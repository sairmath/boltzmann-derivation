module

public import Boltzmann.Molecule.ActualWholeNativePrefixIntegral
public import Boltzmann.Molecule.ActualTerminalNormalization
public import Boltzmann.Molecule.ActualTerminalOrderedSource

/-!
# The actual native prefix equals the literal normalized terminal pairing

The right side is independently the complete ordered terminal-block integral
of the OWN-normalized literal profile products and the SAME original test.
Its measures are the existing native owner/untouched/signed-clock factors;
the actual source reader supplies every inherited fixed value. All original
fixed phases are integrated outermost, and no complete terminal is removed.

The pointwise consumed equations on genuine ROOT coordinates identify the
literal terminal product with the original masked density. Its measurability
is derived from that equality. Actual measure-preserving terminal grouping
and finite Tonelli then give the exact ordered lower integral. The C2086
witnesses are selected once, before m, dimension, profiles, epsilon and Q.

No compactness, L1, finiteness, local-source identity or alignment premise is
added: measurable nonnegative profiles and tests may have infinite values.
This is the finite positive-profile distributional pairing bridge. It does
not identify the ordered factors with canonical singular contact kernels,
take inner contact limits, or claim complete Proposition 8.18.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNativePrefixTerminalPairing

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualCutTreeRegularContact ActualTerminalClassStarSource
open ActualTerminalPartnerSourceChart ActualTerminalAtomPartition
open ActualTerminalLocalLaws ActualTreeConsumedMasks ActualNonownerNativeCopyFactor
open ActualOrderedNativeElimination ActualOrderedComplementZero ActualFinitePrefixIntegral
open ActualWholeNativePrefixIntegral ActualTerminalConsumedMask
open ActualTerminalSourceFactors ActualTerminalNormalization
open ActualTerminalOrderedSource FiniteOrderedJointIntegral MaskedVectorRemainder
open scoped ENNReal

noncomputable section

attribute [local instance] Classical.propDecidable

private instance phaseSigmaFinite (d : ℕ) :
    SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private instance phasePiSigmaFinite (d : ℕ) (I : Type*) [Fintype I] :
    SigmaFinite (volume : Measure (I → PhasePoint d)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

private instance realPiSigmaFinite (I : Type*) [Fintype I] :
    SigmaFinite (volume : Measure (I → ℝ)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

private instance terminalSigmaFinite {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ) (terminal : TerminalComponent tree) :
    SigmaFinite (terminalMeasure tree d terminal) := by
  unfold terminalMeasure terminalPhaseMeasure
  infer_instance

/-- Literal independent right-hand side: complete terminal order, each
terminal's OWN epsilon factor and inherited profile, and one joint test.
The source reader retains every original coordinate and signed clock. -/
def orderedNormalizedTerminalPairing
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (vectors : data.incidence.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ fixed : Definition73FixedPhaseConfiguration d data.incidence,
    orderedLIntegral (terminalEquivFin tree) (terminalMeasure tree d)
      (fun blocks =>
        let source := sourceReader tree d blocks
        Q (allEdgeReader tree d fixed source.1, source.2) *
          normalizedTerminalOutputProduct tree d presentations epsilon vectors radial fixed
            (starReader tree d source.1, source.2))

private theorem normalized_root_eq_ordered
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (epsilon : ℝ) (he : 0 < epsilon)
    (vectors : data.incidence.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
    (hv : ∀ a b, Measurable (vectors a b)) (hr : ∀ a, Measurable (radial a))
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (hQ : Measurable Q) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
      (∫⁻ roots, ∫⁻ times : data.incidence.Atom → ℝ,
        maskedRemainderDensity presentations epsilon (treeConsumedMask tree presentations)
          vectors radial Q (allEdgeReader tree d fixed (rootBlockReader tree d roots), times)
          ∂Measure.pi (fun _ : data.incidence.Atom => (volume : Measure ℝ))
        ∂rootBlockMeasure tree d) =
      orderedLIntegral (terminalEquivFin tree) (terminalMeasure tree d)
        (fun blocks =>
          let source := sourceReader tree d blocks
          Q (allEdgeReader tree d fixed source.1, source.2) *
            normalizedTerminalOutputProduct tree d presentations epsilon vectors radial fixed
              (starReader tree d source.1, source.2)) := by
  let coefficient := ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon)
  let state := fun input : RootSourceVariables tree d =>
    (allEdgeReader tree d fixed (rootBlockReader tree d input.1), input.2)
  let density := fun input : RootSourceVariables tree d =>
    maskedRemainderDensity presentations epsilon (treeConsumedMask tree presentations)
      vectors radial Q (state input)
  let literal := fun blocks : (∀ terminal : TerminalComponent tree, TerminalBlock tree d terminal) =>
    let source := sourceReader tree d blocks
    Q (allEdgeReader tree d fixed source.1, source.2) *
      normalizedTerminalOutputProduct tree d presentations epsilon vectors radial fixed
        (starReader tree d source.1, source.2)
  have measurableState : Measurable state :=
    ((((measurable_allEdgeReader tree d fixed).comp
      (measurable_rootBlockReader tree d)).comp measurable_fst).prodMk measurable_snd)
  have measurableDensity : Measurable density :=
    (measurable_maskedRemainderDensity presentations epsilon
      (treeConsumedMask tree presentations) vectors radial hv hr Q hQ).comp measurableState
  have readback (input : RootSourceVariables tree d) :
      literal (sourceGrouping tree d input) = coefficient * density input := by
    have factor := terminalOutputProduct_eq_maskedRemainder tree d presentations epsilon
      vectors radial fixed (starReader tree d (rootBlockReader tree d input.1), input.2) Q
      (rootBlockReader_consumedEquations tree d presentations input.1 fixed epsilon input.2)
    change Q (state input) *
        terminalOutputProduct tree d presentations epsilon vectors radial fixed
          (starReader tree d (rootBlockReader tree d input.1), input.2) = density input at factor
    dsimp only [literal, sourceReader]
    rw [MeasurableEquiv.symm_apply_apply]
    dsimp only [rootSourceReader]
    rw [normalizedTerminalOutputProduct_eq_scalar tree d presentations he]
    change Q (state input) * (coefficient * _) = coefficient * density input
    rw [mul_left_comm]
    exact congrArg (fun value : ℝ≥0∞ => coefficient * value) factor
  have literal_eq : literal = fun blocks =>
      coefficient * density ((sourceGrouping tree d).symm blocks) := by
    funext blocks
    simpa only [MeasurableEquiv.apply_symm_apply] using
      readback ((sourceGrouping tree d).symm blocks)
  have measurableLiteral : Measurable literal := by
    rw [literal_eq]
    exact measurable_const.mul
      (measurableDensity.comp (sourceGrouping tree d).symm.measurable)
  have rootFubini :
      (∫⁻ input, density input ∂rootSourceMeasure tree d) =
        ∫⁻ roots, ∫⁻ times : data.incidence.Atom → ℝ,
          density (roots, times)
          ∂Measure.pi (fun _ : data.incidence.Atom => (volume : Measure ℝ))
          ∂rootBlockMeasure tree d := by
    simpa only [rootSourceMeasure, volume_pi] using
      (lintegral_prod (μ := rootBlockMeasure tree d)
        (ν := (volume : Measure (Definition73RealAtomTimes data.incidence)))
        density measurableDensity.aemeasurable)
  change coefficient *
      (∫⁻ roots, ∫⁻ times : data.incidence.Atom → ℝ, density (roots, times)
        ∂Measure.pi (fun _ : data.incidence.Atom => (volume : Measure ℝ))
        ∂rootBlockMeasure tree d) =
    orderedLIntegral (terminalEquivFin tree) (terminalMeasure tree d) literal
  calc
    _ = coefficient * ∫⁻ input, density input ∂rootSourceMeasure tree d :=
      congrArg (fun value : ℝ≥0∞ => coefficient * value) rootFubini.symm
    _ = ∫⁻ input, coefficient * density input ∂rootSourceMeasure tree d :=
      (lintegral_const_mul' coefficient density ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ input, literal (sourceGrouping tree d input) ∂rootSourceMeasure tree d :=
      lintegral_congr fun input => (readback input).symm
    _ = ∫⁻ blocks, literal blocks ∂Measure.pi (terminalMeasure tree d) :=
      (measurePreserving_sourceGrouping tree d).lintegral_comp_emb
        (sourceGrouping tree d).measurableEmbedding literal
    _ = _ := lintegral_pi_eq_ordered (terminalEquivFin tree)
      (terminalMeasure tree d) literal measurableLiteral

/-- Universal SAME-family bridge, so a caller retaining C2087's actual
witnesses need not select another family or chart. All original fixed
parameters are jointly integrated, with no finite-mass restriction. -/
theorem rootPairing_eq_orderedNormalizedTerminalPairing
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (he : 0 < epsilon)
    (vectors : data.incidence.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
    (hv : ∀ a b, Measurable (vectors a b)) (hr : ∀ a, Measurable (radial a))
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (hQ : Measurable Q) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
      (∫⁻ fixed : Definition73FixedPhaseConfiguration d data.incidence,
        ∫⁻ roots, ∫⁻ times : data.incidence.Atom → ℝ,
          maskedRemainderDensity presentations epsilon (treeConsumedMask tree presentations)
            vectors radial Q (allEdgeReader tree d fixed (rootBlockReader tree d roots), times)
            ∂Measure.pi (fun _ : data.incidence.Atom => (volume : Measure ℝ))
          ∂rootBlockMeasure tree d) =
      orderedNormalizedTerminalPairing tree d presentations epsilon vectors radial Q := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  unfold orderedNormalizedTerminalPairing
  exact lintegral_congr fun fixed =>
    normalized_root_eq_ordered tree d presentations fixed epsilon he vectors radial hv hr Q hQ

/-- One selection of actual witnesses identifies EVERY finite native
prefix with the independently defined complete normalized terminal
pairing. Infinite nonnegative values, empty active sets, consumed selected
rows, unselected terminals and isolated empty components are retained. -/
theorem exists_nativePrefix_eq_orderedNormalizedTerminalPairing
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
        (d : ℕ) (_hd : 0 < d) (epsilon : ℝ) (_he : 0 < epsilon)
        (vectors : data.incidence.Atom → Bool → PhasePoint d → ℝ≥0∞)
        (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
        (_hv : ∀ a b, Measurable (vectors a b)) (_hr : ∀ a, Measurable (radial a))
        (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
        (_hQ : Measurable Q),
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
          (∫⁻ fixed : Definition73FixedPhaseConfiguration d data.incidence,
            finitePrefixIntegral tree active incoming outgoing different ownIncoming ownOutgoing
              (fun i => atom ⟨i.val, inside i.property⟩)
              (fun i => copy ⟨i.val, inside i.property⟩)
              common d fixed epsilon vectors radial Q m) =
          orderedNormalizedTerminalPairing tree d common epsilon vectors radial Q := by
  obtain ⟨atom, common, active, inside, incoming, outgoing, different, ownIncoming,
    ownOutgoing, kind, activeIff, outside, wholeLaw⟩ :=
    exists_actual_whole_source_eq_native_prefix tree parts original shape copy
  refine ⟨atom, common, active, inside, incoming, outgoing, different, ownIncoming,
    ownOutgoing, kind, activeIff, outside, ?_⟩
  intro m hm d hd epsilon he vectors radial hv hr Q hQ
  have equality := lintegral_congr
    (μ := (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))) fun fixed =>
    wholeLaw m hm d hd fixed epsilon he vectors radial hv hr Q hQ
  exact (congrArg (fun value : ℝ≥0∞ =>
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) * value)
    equality.symm).trans
      (rootPairing_eq_orderedNormalizedTerminalPairing
        tree d common epsilon he vectors radial hv hr Q hQ)

end

end Boltzmann.Molecule.ActualNativePrefixTerminalPairing

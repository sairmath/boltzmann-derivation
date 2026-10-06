module

public import Boltzmann.Molecule.ActualComplementResidualChart
public import Boltzmann.Molecule.Definition814MaskedVectorRemainder

/-!
# Extract the actual unconsumed complementary O profile in the original source

The source is the original ROOT measure and COMPLETE original signed-clock
volume, with the same actual tree mask, original presentation family, fixed
tuple, epsilon and joint Q. C2040 determines whether the original true row
is consumed. In that branch its profile is already one; no new profile or
integration variable is inserted.

In the genuinely independent branch, C2040's scalar-one chart makes this
original vector profile exactly `vectors originalAtom true residual`.
The remaining density is written using the existing masked-density syntax
with this ONE coordinate inserted in the extraction mask. This is only a
finite-product extraction: that larger mask is NOT asserted to be a new
geometric consumed mask. All other ordered vector profiles, every radial
profile, each original flux and SAME Q remain unchanged at the inverse chart.

No singular source, profile limit, candidate measure, conditional kernel,
or P8.18 conclusion is asserted. The actual ordered-elimination consumer retains the same source.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualComplementProfileIntegral

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalClassStarSource ActualTerminalPartnerSourceChart
open ActualTerminalAtomPartition ActualTerminalLocalLaws ActualTreeConsumedMasks
open ActualNonownerNativeCopyFactor ActualComplementResidualChart
open ActualThreeOriginalAtomReadback MaskedVectorRemainder
open RawIncidence.OvSegment.OriginalChainBranchResidual
open scoped ENNReal BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

private theorem extract_true_profile
    {M : RawIncidence} {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (mask : Finset (M.Atom × Bool)) (atom : M.Atom)
    (kind : M.atomKind atom = .O) (unmarked : (atom, true) ∉ mask)
    (vectors : M.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : M.Atom → ℝ → ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    maskedRemainderDensity presentations epsilon mask vectors radial Q state =
      vectors atom true (branchPrintedResidual presentations epsilon state (atom, true)) *
        maskedRemainderDensity presentations epsilon (insert (atom, true) mask)
          vectors radial Q state := by
  let before := fun other : M.Atom => maskedResidualProfiles mask vectors radial other
    (definition73AllEdgeLiteralPrintedResidual presentations epsilon state other)
  let after := fun other : M.Atom =>
    maskedResidualProfiles (insert (atom, true) mask) vectors radial other
      (definition73AllEdgeLiteralPrintedResidual presentations epsilon state other)
  have selected : before atom =
      vectors atom true (branchPrintedResidual presentations epsilon state (atom, true)) *
        after atom := by
    simp [before, after, maskedResidualProfiles, maskedVectorCoordinateProfile,
      branchPrintedResidual, kind, unmarked, mul_comm, mul_left_comm]
  have unchanged : ∀ other ∈ Finset.univ.erase atom, before other = after other := by
    intro other member
    have different := (Finset.mem_erase.mp member).1
    simp [before, after, maskedResidualProfiles, maskedVectorCoordinateProfile, different]
  have product : (∏ other, before other) =
      vectors atom true (branchPrintedResidual presentations epsilon state (atom, true)) *
        ∏ other, after other := by
    rw [← Finset.mul_prod_erase Finset.univ before (Finset.mem_univ atom),
      ← Finset.mul_prod_erase Finset.univ after (Finset.mem_univ atom), selected,
      Finset.prod_congr rfl unchanged]
    ac_rfl
  simp only [maskedRemainderDensity, definition73AllEdgeProfileFluxProduct_eq]
  change Q state * ((∏ other, before other) *
      definition73AllEdgePrintedFluxProduct presentations epsilon state) =
    vectors atom true (branchPrintedResidual presentations epsilon state (atom, true)) *
      (Q state * ((∏ other, after other) *
        definition73AllEdgePrintedFluxProduct presentations epsilon state))
  rw [product]
  ac_rfl

/-- The actual complementary true-row application, not a supplied
change-of-variables law. C2039 constructs every geometric slot input below
from the genuine fixed-first presentation lift, before any test is chosen.
The consumed case contributes no additional factor or residual integral.
The other case retains all original factors and Q on exactly the same
inverse source chart, with the complete original clock tuple integrated. -/
theorem complementary_masked_profile_integral
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (copy : NonOwnerBondAt tree terminal)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (atom : (terminalData tree terminal).incidence.Atom)
    (kind : (terminalData tree terminal).incidence.atomKind atom = .O)
    (first second : Definition73StarEdge (terminalData tree terminal).incidence)
    (firstSlot : first.val = branchBottomEdge
      (terminalPresentations tree presentations terminal) (atom, true))
    (secondSlot : second.val = branchTopEdge
      (terminalPresentations tree presentations terminal) (atom, true))
    (firstDifferent : first ≠ nativeStar tree terminal copy)
    (secondDifferent : second ≠ nativeStar tree terminal copy) :
    let selected := terminalAtomSigmaEquiv tree ⟨terminal, atom⟩
    let mask := treeConsumedMask tree presentations
    ((selected, true) ∈ mask ∧
      ∀ (d : ℕ) (vectors : data.incidence.Atom → Bool → PhasePoint d → ℝ≥0∞)
        (residual : PhasePoint d),
        maskedVectorCoordinateProfile mask vectors selected true residual = 1) ∨
    (∃ (incoming outgoing : RootCoordinate tree) (different : incoming ≠ outgoing),
      rootCoordinateOwner tree incoming = terminal ∧
      rootCoordinateOwner tree outgoing = terminal ∧
      outgoing ≠ Sum.inr copy.1.val ∧ (selected, true) ∉ mask ∧
      ∀ (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
        (epsilon : ℝ)
        (vectors : data.incidence.Atom → Bool → PhasePoint d → ℝ≥0∞)
        (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
        (_hv : ∀ a b, Measurable (vectors a b))
        (_hr : ∀ a, Measurable (radial a))
        (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
        (_hQ : Measurable Q),
        (∫⁻ roots,
          (∫⁻ times : data.incidence.Atom → ℝ,
            maskedRemainderDensity presentations epsilon mask vectors radial Q
              (allEdgeReader tree d fixed (rootBlockReader tree d roots), times)
            ∂Measure.pi (fun _ : data.incidence.Atom => (volume : Measure ℝ)))
          ∂rootBlockMeasure tree d) =
        ∫⁻ residual : PhasePoint d,
          ∫⁻ spectators,
            (∫⁻ times : data.incidence.Atom → ℝ,
              (let roots := (complementResidualChart tree d incoming outgoing different).symm
                  (residual, spectators)
               vectors selected true residual *
                maskedRemainderDensity presentations epsilon (insert (selected, true) mask)
                  vectors radial Q
                  (allEdgeReader tree d fixed (rootBlockReader tree d roots), times))
              ∂Measure.pi (fun _ : data.incidence.Atom => (volume : Measure ℝ)))
            ∂Measure.pi (fun _ : {other : RootCoordinate tree // other ≠ outgoing} =>
              (volume : Measure (PhasePoint d)))) := by
  dsimp only
  have originalKind : data.incidence.atomKind
      (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩) = .O :=
    (terminalAtomSigmaEquiv_kind tree terminal atom).trans kind
  rcases complementary_original_row_source tree terminal shape copy presentations atom true
      kind first second firstSlot secondSlot firstDifferent secondDifferent with
    ⟨member, _zero⟩ |
      ⟨incoming, outgoing, different, ownIncoming, ownOutgoing, notCopy, unmarked, read⟩
  · refine Or.inl ⟨member, ?_⟩
    intro d vectors residual
    exact maskedVectorCoordinateProfile_of_marked_overlap _ vectors _ true originalKind
      member residual
  · refine Or.inr ⟨incoming, outgoing, different, ownIncoming, ownOutgoing, notCopy,
      unmarked, ?_⟩
    intro d fixed epsilon vectors radial hv hr Q hQ
    let selected := terminalAtomSigmaEquiv tree ⟨terminal, atom⟩
    let mask := treeConsumedMask tree presentations
    let clocks : Measure (data.incidence.Atom → ℝ) :=
      Measure.pi fun _ : data.incidence.Atom => (volume : Measure ℝ)
    let spectators : Measure ({other : RootCoordinate tree // other ≠ outgoing} → PhasePoint d) :=
      Measure.pi fun _ : {other : RootCoordinate tree // other ≠ outgoing} =>
        (volume : Measure (PhasePoint d))
    letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
      change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
      infer_instance
    letI : SigmaFinite clocks := Measure.pi.sigmaFinite _
    letI : SigmaFinite spectators := Measure.pi.sigmaFinite _
    let chart := complementResidualChart tree d incoming outgoing different
    let F := fun (roots : RootBlocks tree d) (times : data.incidence.Atom → ℝ) =>
      maskedRemainderDensity presentations epsilon mask vectors radial Q
        (allEdgeReader tree d fixed (rootBlockReader tree d roots), times)
    have hF : Measurable (Function.uncurry F) :=
      (measurable_maskedRemainderDensity presentations epsilon mask vectors radial hv hr Q hQ).comp
        ((((measurable_allEdgeReader tree d fixed).comp
          (measurable_rootBlockReader tree d)).comp measurable_fst).prodMk measurable_snd)
    have hClockIntegral : Measurable (fun point => ∫⁻ times, F (chart.symm point) times ∂clocks) :=
      (hF.lintegral_prod_right (ν := clocks)).comp chart.symm.measurable
    calc
      (∫⁻ roots, (∫⁻ times, F roots times ∂clocks) ∂rootBlockMeasure tree d) =
          ∫⁻ point, (∫⁻ times, F (chart.symm point) times ∂clocks)
            ∂(volume : Measure (PhasePoint d)).prod spectators := by
        simpa only [chart, spectators, MeasurableEquiv.symm_apply_apply] using
          (measurePreserving_complementResidualChart tree d incoming outgoing different).lintegral_comp_emb
            chart.measurableEmbedding
              (fun point => ∫⁻ times, F (chart.symm point) times ∂clocks)
      _ = ∫⁻ residual : PhasePoint d, ∫⁻ rest,
          (∫⁻ times, F (chart.symm (residual, rest)) times ∂clocks) ∂spectators :=
        lintegral_prod _ hClockIntegral.aemeasurable
      _ = _ := by
        apply lintegral_congr
        intro residual
        apply lintegral_congr
        intro rest
        apply lintegral_congr
        intro times
        dsimp only [F]
        rw [extract_true_profile presentations epsilon mask selected originalKind unmarked,
          (read d fixed epsilon times residual rest).1]

end

end Boltzmann.Molecule.ActualComplementProfileIntegral

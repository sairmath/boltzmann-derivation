module

public import Boltzmann.Molecule.NativePrefixMeasurability

/-!
# The exact jointly measurable actual finite-prefix density

This is the literal innermost density of C2073 finitePrefixIntegral.
Residuals, only the attached prefix angular parameters, all spectator
coordinates and all original signed clocks vary jointly. The whole old
weight, all extracted residual vector factors and the original finite
radial/flux remainder remain in their original multiplication order.

The final integral bridge is definitional. These declarations supply the
actual measurable input for Tonelli and the angular-prefix split; no source
identity, independence or limit premise is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualPrefixJointDensity

open Classical MeasureTheory Set
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualCutTreeRegularContact ActualTerminalClassStarSource
open ActualTerminalPartnerSourceChart ActualTerminalAtomPartition
open ActualTreeConsumedMasks ActualNonownerNativeCopyFactor
open ActualOrderedNativeElimination ActualOrderedComplementZero
open ActualFinitePrefixIntegral NativePrefixMeasurability FiniteOriginalRadialRemainder
open scoped ENNReal BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The SAME actual prefix density, before any retained-coordinate fill
or marginal integration. The input is `(((residual, theta), spectators), times)`.
The extraction mask remains the original tree mask union all active true
rows, whereas the finite radial/flux extracted set is the actual take-m image. -/
def prefixDensity
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (active : Finset (TerminalComponent tree))
    (incoming outgoing : ↥active → RootCoordinate tree)
    (different : ∀ i, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i, rootCoordinateOwner tree (outgoing i) = i.val)
    (atom : (i : ↥active) → (terminalData tree i.val).incidence.Atom)
    (copy : (i : ↥active) → NonOwnerBondAt tree i.val)
    (common : data.incidence.Definition73AtomBranchPresentationFamily)
    (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence) (epsilon : ℝ)
    (vectors : data.incidence.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (m : ℕ)
    (point : (((↥active → PhasePoint d) × (PrefixIndex tree active m → Angular d)) ×
        ({r : RootCoordinate tree // r ∉ Set.range outgoing} → PhasePoint d)) ×
      (data.incidence.Atom → ℝ)) : ℝ≥0∞ :=
  let originalAtom := fun i : ↥active => terminalAtomSigmaEquiv tree ⟨i.val, atom i⟩
  let extracted := ((selectedExecutionOrder tree active).take m).toFinset.image originalAtom
  let extractionMask := treeConsumedMask tree common ∪ Finset.univ.image
    (fun i : ↥active => (originalAtom i, true))
  let rebuilt := prefixReconstruction tree active incoming outgoing different ownIncoming
    ownOutgoing atom copy d epsilon radial point.1.1.1 m point.1.1.2 point.1.2
  let clocks := prefixClocks tree active atom d m point.1.1.2 point.2
  let roots := (simultaneousResidualChart tree active incoming outgoing different
    ownIncoming ownOutgoing d).symm (point.1.1.1, rebuilt.1)
  rebuilt.2 * ((∏ i : ↥active, vectors (originalAtom i) true (point.1.1.1 i)) *
    remainingAfterFiniteRadialFlux common epsilon extractionMask vectors radial extracted Q
      (allEdgeReader tree d fixed (rootBlockReader tree d roots), clocks))

/-- Joint measurability of the actual complete density. The original
profile and Q measurability hypotheses suffice; the prefix, original
reader, full clocks and finite remainder are not extra caller oracles. -/
theorem measurable_prefixDensity
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (active : Finset (TerminalComponent tree))
    (incoming outgoing : ↥active → RootCoordinate tree)
    (different : ∀ i, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i, rootCoordinateOwner tree (outgoing i) = i.val)
    (atom : (i : ↥active) → (terminalData tree i.val).incidence.Atom)
    (copy : (i : ↥active) → NonOwnerBondAt tree i.val)
    (common : data.incidence.Definition73AtomBranchPresentationFamily)
    (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence) (epsilon : ℝ)
    (vectors : data.incidence.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (hv : ∀ a b, Measurable (vectors a b)) (hr : ∀ a, Measurable (radial a))
    (hQ : Measurable Q) (m : ℕ) :
    Measurable (prefixDensity tree active incoming outgoing different ownIncoming ownOutgoing
      atom copy common d fixed epsilon vectors radial Q m) := by
  let S := {r : RootCoordinate tree // r ∉ Set.range outgoing}
  let P := PrefixIndex tree active m
  let U := (((↥active → PhasePoint d) × (P → Angular d)) × (S → PhasePoint d)) ×
    (data.incidence.Atom → ℝ)
  let originalAtom := fun i : ↥active => terminalAtomSigmaEquiv tree ⟨i.val, atom i⟩
  let extracted := ((selectedExecutionOrder tree active).take m).toFinset.image originalAtom
  let extractionMask := treeConsumedMask tree common ∪ Finset.univ.image
    (fun i : ↥active => (originalAtom i, true))
  let rebuild : U → (S → PhasePoint d) × ℝ≥0∞ := fun point =>
    prefixReconstruction tree active incoming outgoing different ownIncoming ownOutgoing
      atom copy d epsilon radial point.1.1.1 m point.1.1.2 point.1.2
  let clocks : U → data.incidence.Atom → ℝ := fun point =>
    prefixClocks tree active atom d m point.1.1.2 point.2
  let chart := simultaneousResidualChart tree active incoming outgoing different
    ownIncoming ownOutgoing d
  let roots : U → RootBlocks tree d := fun point =>
    chart.symm (point.1.1.1, (rebuild point).1)
  let original : U → Definition73AllEdgeRealAssociatedVariables d data.incidence := fun point =>
    (allEdgeReader tree d fixed (rootBlockReader tree d (roots point)), clocks point)
  have hRebuild : Measurable rebuild :=
    (measurable_prefixReconstruction tree active incoming outgoing different ownIncoming
      ownOutgoing atom copy d epsilon radial hr m).comp measurable_fst
  have hClockInput : Measurable (fun point : U => (point.1.1.2, point.2)) :=
    measurable_fst.fst.snd.prodMk measurable_snd
  have hClocks : Measurable clocks :=
    (measurable_prefixClocks tree active atom d m).comp hClockInput
  have hResidual : Measurable (fun point : U => point.1.1.1) :=
    measurable_fst.fst.fst
  have hRoots : Measurable roots :=
    chart.symm.measurable.comp (hResidual.prodMk hRebuild.fst)
  have hPhases : Measurable (fun point : U =>
      allEdgeReader tree d fixed (rootBlockReader tree d (roots point))) :=
    (measurable_allEdgeReader tree d fixed).comp
      ((measurable_rootBlockReader tree d).comp hRoots)
  have hOriginal : Measurable original := hPhases.prodMk hClocks
  have hVector : Measurable (fun point : U =>
      ∏ i : ↥active, vectors (originalAtom i) true (point.1.1.1 i)) := by
    apply Finset.measurable_prod
    intro i _
    exact (hv (originalAtom i) true).comp ((measurable_pi_apply i).comp hResidual)
  have hRemainder := measurable_remainingAfterFiniteRadialFlux common epsilon extractionMask
    vectors radial hv hr extracted Q hQ
  change Measurable (fun point : U => (rebuild point).2 *
    ((∏ i : ↥active, vectors (originalAtom i) true (point.1.1.1 i)) *
      remainingAfterFiniteRadialFlux common epsilon extractionMask vectors radial extracted Q
        (original point)))
  exact hRebuild.snd.mul (hVector.mul (hRemainder.comp hOriginal))

/-- Literal definitional bridge to the existing actual prefix integral.
All original residual and attached angular products, and both actual
retained marginals, stay in their original order with their original base. -/
theorem finitePrefixIntegral_eq_density
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (active : Finset (TerminalComponent tree))
    (incoming outgoing : ↥active → RootCoordinate tree)
    (different : ∀ i, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i, rootCoordinateOwner tree (outgoing i) = i.val)
    (atom : (i : ↥active) → (terminalData tree i.val).incidence.Atom)
    (copy : (i : ↥active) → NonOwnerBondAt tree i.val)
    (common : data.incidence.Definition73AtomBranchPresentationFamily)
    (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence) (epsilon : ℝ)
    (vectors : data.incidence.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (m : ℕ) :
    let S := {r : RootCoordinate tree // r ∉ Set.range outgoing}
    let order := (selectedExecutionOrder tree active).take m
    let selected := fun i : ↥active => (⟨incoming i,
      incoming_not_selected tree active incoming outgoing different ownIncoming ownOutgoing i⟩ : S)
    let originalAtom := fun i : ↥active => terminalAtomSigmaEquiv tree ⟨i.val, atom i⟩
    finitePrefixIntegral tree active incoming outgoing different ownIncoming ownOutgoing
      atom copy common d fixed epsilon vectors radial Q m =
      ∫⁻ residual : ↥active → PhasePoint d,
        (∫⁻ theta : PrefixIndex tree active m → Angular d,
          lmarginal (fun _ : S => (volume : Measure (PhasePoint d)))
            (Finset.univ \ order.toFinset.image selected)
            (fun spectators =>
              lmarginal (fun _ : data.incidence.Atom => (volume : Measure ℝ))
                (Finset.univ \ order.toFinset.image originalAtom)
                (fun times => prefixDensity tree active incoming outgoing different
                  ownIncoming ownOutgoing atom copy common d fixed epsilon vectors radial Q m
                  (((residual, theta), spectators), times))
                (fun _ => 0))
            (fun _ => 0)
          ∂Measure.pi (fun _ : PrefixIndex tree active m => angularBaseMeasure d))
        ∂Measure.pi (fun _ : ↥active => (volume : Measure (PhasePoint d))) := rfl

end

end Boltzmann.Molecule.ActualPrefixJointDensity

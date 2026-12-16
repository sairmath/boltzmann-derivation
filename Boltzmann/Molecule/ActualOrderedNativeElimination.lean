module

public import Boltzmann.Molecule.ActualComplementProfileIntegral
public import Boltzmann.Molecule.ActualComplementZeroRowPrefix

/-!
# Simultaneous actual complementary rows on ONE original ROOT source

The finite family consists of distinct actual terminals of the SAME tree,
with the SAME original presentation family. In the unconsumed alternative
of C2040, the two complementary root tags are both owned at that terminal.
This proves that outgoing tags are injective and that every incoming tag
is a spectator of the entire family, not just its own one-row chart.

The simultaneous shear has scalar one. Its finite-product application
extracts exactly the selected ORIGINAL true-row profiles from the actual
tree mask. The enlarged mask is extraction syntax only, NOT a new tree mask.
Every other factor, original fixed parameter, clock and SAME Q is retained.
Empty terminal selections and all nonselected/atom-empty coordinates remain.

This removes the positive-scale next-row source/alignment issue without
restarting C2041 on an incorrectly identified consumed mask. It does not
pass any contact limit or identify the remaining native singular execution.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOrderedNativeElimination

open Classical MeasureTheory Set
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalAtomPartition ActualTerminalLocalLaws ActualTreeConsumedMasks
open ActualTerminalClassStarSource ActualTerminalPartnerSourceChart
open ActualNonownerNativeCopyFactor ActualComplementResidualChart
open ActualThreeOriginalAtomReadback
open ActualCutTreeRegularContact
open MaskedVectorRemainder
open RawIncidence.OvSegment.OriginalChainBranchResidual
open scoped ENNReal BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

private theorem extract_true_rows
    {M : RawIncidence} {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (mask : Finset (M.Atom × Bool)) (atoms : Finset M.Atom)
    (kind : ∀ atom ∈ atoms, M.atomKind atom = .O)
    (unmarked : ∀ atom ∈ atoms, (atom, true) ∉ mask)
    (vectors : M.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : M.Atom → ℝ → ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    maskedRemainderDensity presentations epsilon mask vectors radial Q state =
      (∏ atom ∈ atoms,
        vectors atom true (branchPrintedResidual presentations epsilon state (atom, true))) *
      maskedRemainderDensity presentations epsilon
        (mask ∪ atoms.image (fun atom => (atom, true))) vectors radial Q state := by
  let after := mask ∪ atoms.image (fun atom => (atom, true))
  let residual := definition73AllEdgeLiteralPrintedResidual presentations epsilon state
  have localFactor (atom : M.Atom) :
      maskedResidualProfiles mask vectors radial atom (residual atom) =
        (if atom ∈ atoms then vectors atom true (residual atom).1.2 else 1) *
          maskedResidualProfiles after vectors radial atom (residual atom) := by
    have noFalse : (atom, false) ∉ atoms.image (fun a => (a, true)) := by simp
    have hasTrue : (atom, true) ∈ atoms.image (fun a => (a, true)) ↔ atom ∈ atoms := by simp
    by_cases member : atom ∈ atoms
    · have overlap := kind atom member
      have absent := unmarked atom member
      simp only [maskedResidualProfiles, maskedVectorCoordinateProfile, after,
        Finset.mem_union, noFalse, hasTrue, or_false, overlap, true_and,
        absent, member, or_true, ite_true, ite_false, mul_one]
      ac_rfl
    · simp only [maskedResidualProfiles, maskedVectorCoordinateProfile, after,
        Finset.mem_union, noFalse, hasTrue, or_false, member, ite_false, one_mul]
  have product :
      (∏ atom : M.Atom, maskedResidualProfiles mask vectors radial atom (residual atom)) =
        (∏ atom ∈ atoms, vectors atom true (residual atom).1.2) *
          ∏ atom : M.Atom, maskedResidualProfiles after vectors radial atom (residual atom) := by
    simp_rw [localFactor]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_mem_eq]
  rw [maskedRemainderDensity_eq_factor_once,
    maskedRemainderDensity_eq_factor_once]
  change Q state * ((∏ atom : M.Atom,
      maskedResidualProfiles mask vectors radial atom (residual atom)) *
        definition73AllEdgePrintedFluxProduct presentations epsilon state) =
    (∏ atom ∈ atoms, vectors atom true (residual atom).1.2) *
      (Q state * ((∏ atom : M.Atom,
        maskedResidualProfiles after vectors radial atom (residual atom)) *
          definition73AllEdgePrintedFluxProduct presentations epsilon state))
  rw [product]
  ac_rfl

variable {data : MoleculeData} {wf : data.WellFormed}
  (tree : CutTree data wf) (parts : Finset (TerminalComponent tree))

local notation "I" => {terminal : TerminalComponent tree // terminal ∈ parts}

private theorem originalAtom_injective
    (atom : (i : I) → (terminalData tree i.val).incidence.Atom) :
    Function.Injective (fun i : I => terminalAtomSigmaEquiv tree ⟨i.val, atom i⟩) := by
  intro i j equal
  exact Subtype.ext (congrArg Sigma.fst ((terminalAtomSigmaEquiv tree).injective equal))

/-- Simultaneous extraction on the original actual mask. The union on the
right only records which profiles have been written outside the remainder. -/
theorem actual_terminal_rows_density
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (atom : (i : I) → (terminalData tree i.val).incidence.Atom)
    (kind : ∀ i, (terminalData tree i.val).incidence.atomKind (atom i) = .O)
    (unmarked : ∀ i,
      (terminalAtomSigmaEquiv tree ⟨i.val, atom i⟩, true) ∉ treeConsumedMask tree presentations)
    (d : ℕ) (epsilon : ℝ)
    (vectors : data.incidence.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    let originalAtom := fun i : I => terminalAtomSigmaEquiv tree ⟨i.val, atom i⟩
    maskedRemainderDensity presentations epsilon (treeConsumedMask tree presentations)
        vectors radial Q state =
      (∏ i : I, vectors (originalAtom i) true
        (branchPrintedResidual presentations epsilon state (originalAtom i, true))) *
      maskedRemainderDensity presentations epsilon
        (treeConsumedMask tree presentations ∪
          Finset.univ.image (fun i : I => (originalAtom i, true))) vectors radial Q state := by
  intro originalAtom
  let atoms := Finset.univ.image originalAtom
  have kinds : ∀ a ∈ atoms, data.incidence.atomKind a = .O := by
    intro a member
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp member
    exact (terminalAtomSigmaEquiv_kind tree i.val (atom i)).trans (kind i)
  have absent : ∀ a ∈ atoms, (a, true) ∉ treeConsumedMask tree presentations := by
    intro a member
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp member
    exact unmarked i
  have extracted := extract_true_rows presentations epsilon (treeConsumedMask tree presentations)
    atoms kinds absent vectors radial Q state
  have product : (∏ a ∈ atoms,
      vectors a true (branchPrintedResidual presentations epsilon state (a, true))) =
      ∏ i : I, vectors (originalAtom i) true
        (branchPrintedResidual presentations epsilon state (originalAtom i, true)) := by
    exact Finset.prod_image (fun i _ j _ equal => originalAtom_injective tree parts atom equal)
  rw [product] at extracted
  simpa only [atoms, Finset.image_image, Function.comp_def] using extracted

/-- Distinct actual terminal indices cannot write the same owned root. -/
theorem outgoing_injective
    (outgoing : I → RootCoordinate tree)
    (ownOutgoing : ∀ i : I, rootCoordinateOwner tree (outgoing i) = i.val) :
    Function.Injective outgoing := by
  intro i j equal
  apply Subtype.ext
  exact (ownOutgoing i).symm.trans ((congrArg (rootCoordinateOwner tree) equal).trans
    (ownOutgoing j))

/-- Actual terminal ownership makes every incoming tag a spectator of
the WHOLE family, not merely of its own outgoing-coordinate replacement. -/
theorem incoming_not_selected
    (incoming outgoing : I → RootCoordinate tree)
    (different : ∀ i : I, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i : I, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i : I, rootCoordinateOwner tree (outgoing i) = i.val)
    (i : I) : incoming i ∉ Set.range outgoing := by
  rintro ⟨j, equal⟩
  have same : j = i := Subtype.ext ((ownOutgoing j).symm.trans
    ((congrArg (rootCoordinateOwner tree) equal).trans (ownIncoming i)))
  subst j
  exact different i equal.symm

private def rootSplit (outgoing : I → RootCoordinate tree)
    (ownOutgoing : ∀ i : I, rootCoordinateOwner tree (outgoing i) = i.val) (d : ℕ) :
    RootBlocks tree d ≃ᵐ
      (I → PhasePoint d) × ({other : RootCoordinate tree // other ∉ Set.range outgoing} → PhasePoint d) :=
  (MeasurableEquiv.sumPiEquivProdPi
    (fun _ : RootCoordinate tree => PhasePoint d)).symm.trans
    ((MeasurableEquiv.piEquivPiSubtypeProd
      (fun _ : RootCoordinate tree => PhasePoint d) (fun other => other ∈ Set.range outgoing)).trans
      (MeasurableEquiv.prodCongr
        (MeasurableEquiv.piCongrLeft
          (fun _ : Set.range outgoing => PhasePoint d)
          (Equiv.ofInjective outgoing (outgoing_injective tree parts outgoing ownOutgoing))).symm
        (MeasurableEquiv.refl
          ({other : RootCoordinate tree // other ∉ Set.range outgoing} → PhasePoint d))))

private theorem rootSplit_apply (outgoing : I → RootCoordinate tree)
    (ownOutgoing : ∀ i : I, rootCoordinateOwner tree (outgoing i) = i.val)
    (d : ℕ) (roots : RootBlocks tree d) :
    rootSplit tree parts outgoing ownOutgoing d roots =
      ((fun i : I => Sum.elim roots.1 roots.2 (outgoing i)),
        fun other => Sum.elim roots.1 roots.2 other.val) := rfl

private theorem measurePreserving_rootSplit (outgoing : I → RootCoordinate tree)
    (ownOutgoing : ∀ i : I, rootCoordinateOwner tree (outgoing i) = i.val) (d : ℕ) :
    MeasurePreserving (rootSplit tree parts outgoing ownOutgoing d) (rootBlockMeasure tree d)
      ((Measure.pi fun _ : I => (volume : Measure (PhasePoint d))).prod
        (Measure.pi fun _ : {other : RootCoordinate tree // other ∉ Set.range outgoing} =>
          (volume : Measure (PhasePoint d)))) := by
  letI : Fintype (Set.range outgoing) := Subtype.fintype _
  letI : Fintype {other : RootCoordinate tree // other ∉ Set.range outgoing} := Subtype.fintype _
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (Measure.pi fun _ : Set.range outgoing =>
      (volume : Measure (PhasePoint d))) := Measure.pi.sigmaFinite _
  letI : SigmaFinite (Measure.pi fun _ : I =>
      (volume : Measure (PhasePoint d))) := Measure.pi.sigmaFinite _
  letI : SigmaFinite (Measure.pi fun _ :
      {other : RootCoordinate tree // other ∉ Set.range outgoing} =>
        (volume : Measure (PhasePoint d))) := Measure.pi.sigmaFinite _
  have flatten := measurePreserving_sumPiEquivProdPi_symm
    (fun _ : RootCoordinate tree => (volume : Measure (PhasePoint d)))
  have split := measurePreserving_piEquivPiSubtypeProd
    (fun _ : RootCoordinate tree => (volume : Measure (PhasePoint d)))
    (fun other => other ∈ Set.range outgoing)
  have forward := measurePreserving_piCongrLeft
    (fun _ : Set.range outgoing => (volume : Measure (PhasePoint d)))
    (Equiv.ofInjective outgoing (outgoing_injective tree parts outgoing ownOutgoing))
  have reindex := MeasurePreserving.symm _ forward
  exact ((reindex.prod (MeasurePreserving.id (Measure.pi fun _ :
    {other : RootCoordinate tree // other ∉ Set.range outgoing} =>
      (volume : Measure (PhasePoint d))))).comp split).comp flatten

/-- The actual finite family shear writes every selected outgoing root as
its ORIGINAL incoming spectator plus the selected original residual. -/
def simultaneousResidualChart (incoming outgoing : I → RootCoordinate tree)
    (different : ∀ i : I, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i : I, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i : I, rootCoordinateOwner tree (outgoing i) = i.val) (d : ℕ) :
    RootBlocks tree d ≃ᵐ
      (I → PhasePoint d) × ({other : RootCoordinate tree // other ∉ Set.range outgoing} → PhasePoint d) :=
  (rootSplit tree parts outgoing ownOutgoing d).trans
    { toFun := fun pair => ((fun i => pair.1 i - pair.2
        ⟨incoming i, incoming_not_selected tree parts incoming outgoing different ownIncoming ownOutgoing i⟩),
        pair.2)
      invFun := fun pair => ((fun i => pair.1 i + pair.2
        ⟨incoming i, incoming_not_selected tree parts incoming outgoing different ownIncoming ownOutgoing i⟩),
        pair.2)
      left_inv := by
        intro pair
        apply Prod.ext
        · funext i
          exact sub_add_cancel _ _
        · rfl
      right_inv := by
        intro pair
        apply Prod.ext
        · funext i
          exact add_sub_cancel_right _ _
        · rfl
      measurable_toFun := by
        apply Measurable.prodMk _ measurable_snd
        apply measurable_pi_iff.mpr
        intro i
        exact ((measurable_pi_apply i).comp measurable_fst).sub
          ((measurable_pi_apply (⟨incoming i,
            incoming_not_selected tree parts incoming outgoing different ownIncoming ownOutgoing i⟩ :
              {other : RootCoordinate tree // other ∉ Set.range outgoing})).comp measurable_snd)
      measurable_invFun := by
        apply Measurable.prodMk _ measurable_snd
        apply measurable_pi_iff.mpr
        intro i
        exact ((measurable_pi_apply i).comp measurable_fst).add
          ((measurable_pi_apply (⟨incoming i,
            incoming_not_selected tree parts incoming outgoing different ownIncoming ownOutgoing i⟩ :
              {other : RootCoordinate tree // other ∉ Set.range outgoing})).comp measurable_snd) }

/-- Joint scalar-one transport of the ACTUAL independent ROOT source.
No native singular source or additional alignment equation is assumed. -/
theorem measurePreserving_simultaneousResidualChart
    (incoming outgoing : I → RootCoordinate tree)
    (different : ∀ i : I, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i : I, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i : I, rootCoordinateOwner tree (outgoing i) = i.val) (d : ℕ) :
    MeasurePreserving
      (simultaneousResidualChart tree parts incoming outgoing different ownIncoming ownOutgoing d)
      (rootBlockMeasure tree d)
      ((Measure.pi fun _ : I => (volume : Measure (PhasePoint d))).prod
        (Measure.pi fun _ : {other : RootCoordinate tree // other ∉ Set.range outgoing} =>
          (volume : Measure (PhasePoint d)))) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  let selected := Measure.pi fun _ : I => (volume : Measure (PhasePoint d))
  let spectators := Measure.pi fun _ :
    {other : RootCoordinate tree // other ∉ Set.range outgoing} =>
      (volume : Measure (PhasePoint d))
  letI : SigmaFinite selected := Measure.pi.sigmaFinite _
  letI : SigmaFinite spectators := Measure.pi.sigmaFinite _
  let input := fun i : I => (⟨incoming i,
    incoming_not_selected tree parts incoming outgoing different ownIncoming ownOutgoing i⟩ :
      {other : RootCoordinate tree // other ∉ Set.range outgoing})
  have shifted (rest : {other : RootCoordinate tree // other ∉ Set.range outgoing} → PhasePoint d) :
      MeasurePreserving (fun phases : I → PhasePoint d => fun i => phases i - rest (input i))
        selected selected :=
    measurePreserving_pi _ _ (fun i => measurePreserving_definition814SerialResidual (rest (input i)))
  have hm : Measurable (fun pair :
      ({other : RootCoordinate tree // other ∉ Set.range outgoing} → PhasePoint d) ×
        (I → PhasePoint d) => fun i => pair.2 i - pair.1 (input i)) :=
    measurable_pi_iff.mpr fun i =>
      ((measurable_pi_apply i).comp measurable_snd).sub
        ((measurable_pi_apply (input i)).comp measurable_fst)
  have shear := (MeasurePreserving.id spectators).skew_product hm
    (Filter.Eventually.of_forall fun rest => (shifted rest).map_eq)
  simpa only [simultaneousResidualChart, MeasurableEquiv.coe_trans,
    MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Function.comp_def, Prod.swap, id_eq,
    input, selected, spectators] using
    ((Measure.measurePreserving_swap).comp
      (shear.comp Measure.measurePreserving_swap)).comp
      (measurePreserving_rootSplit tree parts outgoing ownOutgoing d)

/-- Exact joint inverse: selected residual coordinates have distinct root tags; every
unselected root (including ALL incoming roots) is a literal spectator. -/
theorem simultaneousResidualChart_inverse_readback
    (incoming outgoing : I → RootCoordinate tree)
    (different : ∀ i : I, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i : I, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i : I, rootCoordinateOwner tree (outgoing i) = i.val) (d : ℕ)
    (residual : I → PhasePoint d)
    (spectators : {other : RootCoordinate tree // other ∉ Set.range outgoing} → PhasePoint d) :
    let roots := (simultaneousResidualChart tree parts incoming outgoing different
      ownIncoming ownOutgoing d).symm (residual, spectators)
    (∀ i : I, Sum.elim roots.1 roots.2 (outgoing i) = residual i + spectators
      ⟨incoming i, incoming_not_selected tree parts incoming outgoing different ownIncoming ownOutgoing i⟩) ∧
    (∀ other : {other : RootCoordinate tree // other ∉ Set.range outgoing},
      Sum.elim roots.1 roots.2 other.val = spectators other) := by
  dsimp only
  let input := fun i : I => (⟨incoming i,
    incoming_not_selected tree parts incoming outgoing different ownIncoming ownOutgoing i⟩ :
      {other : RootCoordinate tree // other ∉ Set.range outgoing})
  have read := (rootSplit tree parts outgoing ownOutgoing d).apply_symm_apply
    ((fun i => residual i + spectators (input i)), spectators)
  rw [rootSplit_apply] at read
  exact ⟨fun i => congrFun (congrArg Prod.fst read) i,
    fun other => congrFun (congrArg Prod.snd read) other⟩

/-- Actual finite next-row consumer. C2040 supplies the root tags and
source readback from the genuine native slots; these are not new source
or alignment premises. The hypothesis `unmarked` selects precisely its
independent alternative. Already-consumed rows contribute one by C2041.
The family and its joint chart are chosen BEFORE d, fixed, clocks and Q. -/
theorem exists_actual_simultaneous_complement_profile_integral
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (shape : ∀ i : I,
      (terminalData tree i.val).incidence.PieceIsThree Finset.univ Finset.univ)
    (copy : (i : I) → NonOwnerBondAt tree i.val)
    (atom : (i : I) → (terminalData tree i.val).incidence.Atom)
    (kind : ∀ i, (terminalData tree i.val).incidence.atomKind (atom i) = .O)
    (first second : (i : I) → Definition73StarEdge (terminalData tree i.val).incidence)
    (firstSlot : ∀ i, (first i).val = branchBottomEdge
      (terminalPresentations tree presentations i.val) (atom i, true))
    (secondSlot : ∀ i, (second i).val = branchTopEdge
      (terminalPresentations tree presentations i.val) (atom i, true))
    (firstDifferent : ∀ i, first i ≠ nativeStar tree i.val (copy i))
    (secondDifferent : ∀ i, second i ≠ nativeStar tree i.val (copy i))
    (unmarked : ∀ i,
      (terminalAtomSigmaEquiv tree ⟨i.val, atom i⟩, true) ∉ treeConsumedMask tree presentations) :
    ∃ (incoming outgoing : I → RootCoordinate tree)
      (different : ∀ i, incoming i ≠ outgoing i)
      (ownIncoming : ∀ i, rootCoordinateOwner tree (incoming i) = i.val)
      (ownOutgoing : ∀ i, rootCoordinateOwner tree (outgoing i) = i.val),
      (∀ (i : I) (d : ℕ)
        (fixed : Definition73FixedPhaseConfiguration d data.incidence)
        (epsilon : ℝ) (times : data.incidence.Atom → ℝ) (roots : RootBlocks tree d),
        branchPrintedResidual presentations epsilon
            (allEdgeReader tree d fixed (rootBlockReader tree d roots), times)
            (terminalAtomSigmaEquiv tree ⟨i.val, atom i⟩, true) =
          Sum.elim roots.1 roots.2 (outgoing i) - Sum.elim roots.1 roots.2 (incoming i)) ∧
      (∀ (i : I) (d : ℕ)
        (fixed : Definition73FixedPhaseConfiguration d data.incidence)
        (times : data.incidence.Atom → ℝ) (roots : RootBlocks tree d),
        (terminalState tree d fixed
          (starReader tree d (rootBlockReader tree d roots), times) i.val).1 (first i).val =
            Sum.elim roots.1 roots.2 (incoming i)) ∧
      ∀ (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
        (epsilon : ℝ)
        (vectors : data.incidence.Atom → Bool → PhasePoint d → ℝ≥0∞)
        (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
        (_hv : ∀ a b, Measurable (vectors a b)) (_hr : ∀ a, Measurable (radial a))
        (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
        (_hQ : Measurable Q),
        let originalAtom := fun i : I => terminalAtomSigmaEquiv tree ⟨i.val, atom i⟩
        let mask := treeConsumedMask tree presentations
        let extractionMask := mask ∪ Finset.univ.image (fun i : I => (originalAtom i, true))
        (∫⁻ roots,
          (∫⁻ times : data.incidence.Atom → ℝ,
            maskedRemainderDensity presentations epsilon mask vectors radial Q
              (allEdgeReader tree d fixed (rootBlockReader tree d roots), times)
            ∂Measure.pi (fun _ : data.incidence.Atom => (volume : Measure ℝ)))
          ∂rootBlockMeasure tree d) =
          ∫⁻ residual : I → PhasePoint d,
            (∫⁻ spectators,
              (∫⁻ times : data.incidence.Atom → ℝ,
                (let roots := (simultaneousResidualChart tree parts incoming outgoing different
                    ownIncoming ownOutgoing d).symm (residual, spectators)
                 (∏ i : I, vectors (originalAtom i) true (residual i)) *
                  maskedRemainderDensity presentations epsilon extractionMask vectors radial Q
                    (allEdgeReader tree d fixed (rootBlockReader tree d roots), times))
                ∂Measure.pi (fun _ : data.incidence.Atom => (volume : Measure ℝ)))
              ∂Measure.pi (fun _ : {other : RootCoordinate tree // other ∉ Set.range outgoing} =>
                (volume : Measure (PhasePoint d))))
            ∂Measure.pi (fun _ : I => (volume : Measure (PhasePoint d))) := by
  have choices (i : I) : ∃ (left right : RootCoordinate tree) (_different : left ≠ right),
      rootCoordinateOwner tree left = i.val ∧ rootCoordinateOwner tree right = i.val ∧
      ∀ (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
        (epsilon : ℝ) (times : data.incidence.Atom → ℝ) (roots : RootBlocks tree d),
        branchPrintedResidual presentations epsilon
            (allEdgeReader tree d fixed (rootBlockReader tree d roots), times)
            (terminalAtomSigmaEquiv tree ⟨i.val, atom i⟩, true) =
          Sum.elim roots.1 roots.2 right - Sum.elim roots.1 roots.2 left ∧
        (terminalState tree d fixed
          (starReader tree d (rootBlockReader tree d roots), times) i.val).1 (first i).val =
            Sum.elim roots.1 roots.2 left := by
    rcases complementary_original_row_source tree i.val (shape i) (copy i) presentations
        (atom i) true (kind i) (first i) (second i) (firstSlot i) (secondSlot i)
        (firstDifferent i) (secondDifferent i) with
      ⟨member, _zero⟩ |
        ⟨left, right, unequal, ownLeft, ownRight, _notCopy, _unmarked, read⟩
    · exact False.elim (unmarked i member)
    · refine ⟨left, right, unequal, ownLeft, ownRight, ?_⟩
      intro d fixed epsilon times roots
      let chart := complementResidualChart tree d left right unequal
      have source := read d fixed epsilon times (chart roots).1 (chart roots).2
      have row := source.1
      have same : branchPrintedResidual presentations epsilon
          (allEdgeReader tree d fixed (rootBlockReader tree d roots), times)
          (terminalAtomSigmaEquiv tree ⟨i.val, atom i⟩, true) = (chart roots).1 := by
        simpa only [chart, Prod.eta, MeasurableEquiv.symm_apply_apply] using row
      refine ⟨same, ?_⟩
      have restored : (terminalState tree d fixed
          (starReader tree d (rootBlockReader tree d roots), times) i.val).1 (first i).val =
            (chart roots).2 ⟨left, unequal⟩ := by
        simpa only [chart, Prod.eta, MeasurableEquiv.symm_apply_apply] using source.2.1
      exact restored.trans rfl
  choose incoming outgoing different ownIncoming ownOutgoing sourceReads using choices
  have rows (i : I) (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
      (epsilon : ℝ) (times : data.incidence.Atom → ℝ) (roots : RootBlocks tree d) :=
    (sourceReads i d fixed epsilon times roots).1
  have incomingRead (i : I) (d : ℕ)
      (fixed : Definition73FixedPhaseConfiguration d data.incidence)
      (times : data.incidence.Atom → ℝ) (roots : RootBlocks tree d) :=
    (sourceReads i d fixed 0 times roots).2
  refine ⟨incoming, outgoing, different, ownIncoming, ownOutgoing, rows, incomingRead, ?_⟩
  intro d fixed epsilon vectors radial hv hr Q hQ originalAtom mask extractionMask
  let clocks := Measure.pi fun _ : data.incidence.Atom => (volume : Measure ℝ)
  let selected := Measure.pi fun _ : I => (volume : Measure (PhasePoint d))
  let spectators := Measure.pi fun _ :
    {other : RootCoordinate tree // other ∉ Set.range outgoing} =>
      (volume : Measure (PhasePoint d))
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite clocks := Measure.pi.sigmaFinite _
  letI : SigmaFinite selected := Measure.pi.sigmaFinite _
  letI : SigmaFinite spectators := Measure.pi.sigmaFinite _
  let chart := simultaneousResidualChart tree parts incoming outgoing different ownIncoming ownOutgoing d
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
          ∂selected.prod spectators := by
      simpa only [chart, selected, spectators, MeasurableEquiv.symm_apply_apply] using
        (measurePreserving_simultaneousResidualChart tree parts incoming outgoing different
          ownIncoming ownOutgoing d).lintegral_comp_emb chart.measurableEmbedding
          (fun point => ∫⁻ times, F (chart.symm point) times ∂clocks)
    _ = ∫⁻ residual, (∫⁻ rest,
        (∫⁻ times, F (chart.symm (residual, rest)) times ∂clocks) ∂spectators) ∂selected :=
      lintegral_prod _ hClockIntegral.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro residual
      apply lintegral_congr
      intro rest
      apply lintegral_congr
      intro times
      let roots := chart.symm (residual, rest)
      let state := (allEdgeReader tree d fixed (rootBlockReader tree d roots), times)
      have read := simultaneousResidualChart_inverse_readback tree parts incoming outgoing
        different ownIncoming ownOutgoing d residual rest
      have rowValue (i : I) :
          branchPrintedResidual presentations epsilon state (originalAtom i, true) = residual i := by
        rw [rows i d fixed epsilon times roots, read.1 i,
          read.2 ⟨incoming i,
            incoming_not_selected tree parts incoming outgoing different ownIncoming ownOutgoing i⟩]
        exact add_sub_cancel_right _ _
      have density := actual_terminal_rows_density tree parts presentations atom kind unmarked
        d epsilon vectors radial Q state
      change F roots times = _
      change maskedRemainderDensity presentations epsilon mask vectors radial Q state = _
      rw [density]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      rw [rowValue i]

end

end Boltzmann.Molecule.ActualOrderedNativeElimination

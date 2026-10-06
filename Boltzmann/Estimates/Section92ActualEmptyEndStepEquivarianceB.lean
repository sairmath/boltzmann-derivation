module

public import Boltzmann.Estimates.Section92ActualEmptyEndCutEquivarianceB
public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBSpine
public import Boltzmann.Molecule.ActualNormalCRecoveredStep
public import Boltzmann.Molecule.ActualNormalCStepAngular
public import Boltzmann.Molecule.ActualComplementPartnerReadback
public import Boltzmann.Molecule.ActualNormalCFreeReadback
public import Boltzmann.Molecule.ActualTopCFreeBottom
public import Boltzmann.Molecule.ActualTopCPostFirstLive

/-!
# The co-spine steps copy the empty-end coordinates (B chain)

Locked arXiv:2408.07818v3: Definition 8.12 and Proposition 8.14 (printed
pp. 71–73), the proof of Proposition 9.3 (pp. 78–82), Proposition 9.2(3)
(p. 77).

Throughout, `pair : EmptyPairB data wf S g h`
(`Section92ActualEmptyEndCutEquivarianceB`) is a pair of substitutions of
empty-end coordinates intertwined by the cut (`g` on the free output, `h` on
`data`); `emptyPairB_substEmptyB` (all empty ends, arbitrary values) and
`emptyPairB_substSetB` (a set of empty ends) are the instances.

## What is proved

* `id_prod_map_apply_comm`: for ANY kernel `η` (no s-finiteness) with
  `η (g x) = η x`, `((Kernel.id ×ₖ η).map f) (g x) = (((Kernel.id ×ₖ η).map f) x).map h`
  whenever `f (g x, y) = h (f (x, y))`.
* **Kernel form.** For every step kernel `K` of a kept or `{33B}` node,
  `K (g s) = (K s).map h` (`h` measurable): `recovered_apply_of_emptyPairB`
  (the generic `((Kernel.id ×ₖ N.comap c _).map recoverOriginalCutPair)` shape),
  `recoveredStepKernel_apply_of_emptyPairB`, `normalStepKernel_apply_of_emptyPairB`,
  `sameSideStepKernel_apply_of_emptyPairB`, `mixedStepKernel_apply_of_emptyPairB`
  (these three use the private `ActualNativeFreeSpine.copied`, definitionally
  `copiedBoundary`), `normalCStepKernel_apply_of_emptyPairB`
  (`ActualNormalCRecoveredStep.stepKernel`, both geometries, through
  `copiedTop`/`copiedBottom`), `keptStep_kernel_apply_of_emptyPairB`
  (`KeptStep.kernel`, all six kinds) and `twoSidedLeaf_stepKernel_apply_of_emptyPairB`
  (`ThirtyThreeB.TwoSidedLeaf.stepKernel`). This is the form used for Tonelli:
  the kernel at the substituted free state is the image of the kernel at the
  free state under the substitution of the parent state;
  `lintegral_apply_of_comm` turns it into
  `∫⁻ y, Q y ∂K (g s) = ∫⁻ y, Q (h y) ∂K s`.
* **Selected normal O node.** `normalThreeFlux_of_anchor`:
  `ActualNormalThreeAngularChart.flux deletion old (g s) θ = flux deletion old s θ`, and
  `normalThreeRestore_of_emptyPairB`:
  `restore deletion old ε (g s) θ = h (restore deletion old ε s θ)`, both under
  the hypothesis `(g s).1 old = s.1 old` (the anchor is not substituted; it holds
  when `old` is not an empty end, `EmptyPairB.left_apply_of_ne`). The empty-end
  identification of the restoration is the one of the cut
  (`deletedFullFreeEdgeEquiv_symm_edgeMap_empty`), not another bijection.
* **Selected normal C node**, both geometries, with NO anchor hypothesis:
  `normalCStepFlux_of_emptyPairB`:
  `ActualNormalCStepAngular.flux … geometry (g s) θ = flux … geometry s θ`, and
  `normalCStepRestore_of_emptyPairB`:
  `ActualNormalCStepAngular.restore … geometry ε (g s) θ = h (restore … geometry ε s θ)`
  (from `normalCTopRestore_of_emptyPairB` for `ActualTopCSourceAngular.restore`
  and `normalCBottomRestore_of_emptyPairB` for
  `ActualNormalCFreeRawAngular.restore`). The anchors (bottom/top end of
  `firstFreeLine`) are proved nonempty: `firstFreeLine_bottom_ne_emptyEndB`,
  `firstFreeLine_top_ne_emptyEndB`, since their original line passes through
  the site (`eq_of_lineOfEdge_eq_emptyB`, `outputOldLine_freeEmptyImageB`).

## Nonclaims

The anchor hypothesis at a selected O node is NOT proved here: if `old` were
an empty end, the flux and the restored partner phase would read a substituted
coordinate and the statements would fail. Only the coordinates are treated:
no measure, source or bound is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualEmptyEndStepEquivarianceB

open MeasureTheory ProbabilityTheory Boltzmann.Molecule
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open GeneralCutRawStateRecovery MixedFixedRootComposition ActualNativeFreeSpine
open Section92ActualEmptyEndCutEquivarianceB
open scoped ENNReal

noncomputable section

/-! ## Kernels whose first factor is the Dirac at the current state -/

/-- **The basic commutation.** No s-finiteness is needed: a kernel product
with a non-s-finite factor is zero. -/
theorem id_prod_map_apply_comm {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (η : Kernel X Y) {g : X → X} (hη : ∀ x, η (g x) = η x)
    {f : X × Y → Z} (hf : Measurable f) {h : Z → Z} (hh : Measurable h)
    (hfg : ∀ x y, f (g x, y) = h (f (x, y))) (x : X) :
    (((Kernel.id : Kernel X X).prod η).map f) (g x) =
      ((((Kernel.id : Kernel X X).prod η).map f) x).map h := by
  by_cases sFinite : IsSFiniteKernel η
  · haveI := sFinite
    rw [Kernel.map_apply _ hf, Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.prod_apply,
      Kernel.id_apply, Kernel.id_apply, hη, Measure.dirac_prod, Measure.dirac_prod,
      Measure.map_map hf measurable_prodMk_left, Measure.map_map hf measurable_prodMk_left,
      Measure.map_map hh (hf.comp measurable_prodMk_left)]
    congr 1
    funext y
    exact hfg x y
  · rw [Kernel.prod_of_not_isSFiniteKernel_right _ sFinite, Kernel.map_zero, Kernel.zero_apply,
      Kernel.zero_apply, Measure.map_zero]

/-- The integral form of a kernel commutation. -/
theorem lintegral_apply_of_comm {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {K : Kernel X Y} {g : X → X} {h : Y → Y} (hh : Measurable h)
    (comm : ∀ x, K (g x) = (K x).map h) {Q : Y → ℝ≥0∞} (hQ : Measurable Q) (x : X) :
    ∫⁻ y, Q y ∂K (g x) = ∫⁻ y, Q (h y) ∂K x := by
  rw [comm, lintegral_map hQ hh]

/-! ## The kept and `{33B}` step kernels -/

section Kernels

variable {data : MoleculeData} {wf : data.WellFormed} {S : Finset data.incidence.Atom} {d : ℕ}

/-- **The generic recovered step.** -/
theorem recovered_apply_of_emptyPairB {P : Type*} [MeasurableSpace P]
    (N : Kernel P (Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf S false).incidence))
    (c : Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf S true).incidence →
      P) (hc : Measurable c)
    {g : Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf S true).incidence →
      Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf S true).incidence}
    {h : Definition73AllEdgeRealAssociatedVariables d data.incidence →
      Definition73AllEdgeRealAssociatedVariables d data.incidence}
    (pair : EmptyPairB data wf S g h) (hh : Measurable h) (cinv : ∀ s, c (g s) = c s)
    (s : Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf S true).incidence) :
    (((Kernel.id : Kernel
        (Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf S true).incidence)
        (Definition73AllEdgeRealAssociatedVariables d
          (generalCutOutputData data wf S true).incidence)).prod (N.comap c hc)).map
      (recoverOriginalCutPair data wf S d)) (g s) =
    ((((Kernel.id : Kernel
        (Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf S true).incidence)
        (Definition73AllEdgeRealAssociatedVariables d
          (generalCutOutputData data wf S true).incidence)).prod (N.comap c hc)).map
      (recoverOriginalCutPair data wf S d)) s).map h :=
  id_prod_map_apply_comm (N.comap c hc)
    (fun x => by rw [Kernel.comap_apply, Kernel.comap_apply, cinv])
    (measurable_recoverOriginalCutPair data wf S d) hh (fun x y => pair.recover x y) s

theorem recoveredStepKernel_apply_of_emptyPairB (full : data.IsFull)
    (native : Kernel
      (Definition73FixedPhaseConfiguration d (generalCutOutputData data wf S false).incidence)
      (Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf S false).incidence))
    {g : Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf S true).incidence →
      Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf S true).incidence}
    {h : Definition73AllEdgeRealAssociatedVariables d data.incidence →
      Definition73AllEdgeRealAssociatedVariables d data.incidence}
    (pair : EmptyPairB data wf S g h) (hh : Measurable h)
    (s : Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf S true).incidence) :
    recoveredStepKernel data wf S full d native (g s) =
      (recoveredStepKernel data wf S full d native s).map h :=
  recovered_apply_of_emptyPairB native (copiedBoundary data wf S full d)
    (measurable_copiedBoundary data wf S full d) pair hh (pair.copiedBoundary full) s

/-- **The `{33B}` step kernel.** -/
theorem twoSidedLeaf_stepKernel_apply_of_emptyPairB
    (leaf : ThirtyThreeB.TwoSidedLeaf (generalCutOutputData data wf S false)
      (generalCutOutputData_wellFormed data wf S false))
    (full : data.IsFull) (epsilon : ℝ)
    {g : Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf S true).incidence →
      Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf S true).incidence}
    {h : Definition73AllEdgeRealAssociatedVariables d data.incidence →
      Definition73AllEdgeRealAssociatedVariables d data.incidence}
    (pair : EmptyPairB data wf S g h) (hh : Measurable h)
    (s : Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf S true).incidence) :
    leaf.stepKernel full d epsilon (g s) = (leaf.stepKernel full d epsilon s).map h :=
  recoveredStepKernel_apply_of_emptyPairB full _ pair hh s

end Kernels

section NativeSteps

variable {source target : MoleculeData} (deletion : ODeletion source target) {d : ℕ}

local notation "S" => Finset.univ.erase deletion.site.atom
local notation "Out" side:max => MoleculeData.incidence
  (generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) side)

theorem normalStepKernel_apply_of_emptyPairB (full : source.IsFull)
    (shape : (Out false).PieceIsThree Finset.univ Finset.univ) (epsilon : ℝ)
    {g : Definition73AllEdgeRealAssociatedVariables d (Out true) →
      Definition73AllEdgeRealAssociatedVariables d (Out true)}
    {h : Definition73AllEdgeRealAssociatedVariables d source.incidence →
      Definition73AllEdgeRealAssociatedVariables d source.incidence}
    (pair : EmptyPairB source deletion.sourceWellFormed S g h) (hh : Measurable h)
    (s : Definition73AllEdgeRealAssociatedVariables d (Out true)) :
    normalStepKernel deletion full shape d epsilon (g s) =
      (normalStepKernel deletion full shape d epsilon s).map h :=
  recovered_apply_of_emptyPairB _
    (copiedBoundary source deletion.sourceWellFormed S full d) _ pair hh
    (pair.copiedBoundary full) s

theorem sameSideStepKernel_apply_of_emptyPairB (full : source.IsFull)
    (shape : (Out false).PieceIsTwo Finset.univ Finset.univ)
    (sameSide : (∀ edge : (Out false).Edge,
        edge ∈ (Out false).fixedEndEdges ↔ (Out false).IsBottomEnd edge) ∨
      (∀ edge : (Out false).Edge, edge ∈ (Out false).fixedEndEdges ↔ (Out false).IsTopEnd edge))
    (epsilon : ℝ)
    {g : Definition73AllEdgeRealAssociatedVariables d (Out true) →
      Definition73AllEdgeRealAssociatedVariables d (Out true)}
    {h : Definition73AllEdgeRealAssociatedVariables d source.incidence →
      Definition73AllEdgeRealAssociatedVariables d source.incidence}
    (pair : EmptyPairB source deletion.sourceWellFormed S g h) (hh : Measurable h)
    (s : Definition73AllEdgeRealAssociatedVariables d (Out true)) :
    sameSideStepKernel deletion full shape sameSide d epsilon (g s) =
      (sameSideStepKernel deletion full shape sameSide d epsilon s).map h :=
  recovered_apply_of_emptyPairB _
    (copiedBoundary source deletion.sourceWellFormed S full d) _ pair hh
    (pair.copiedBoundary full) s

theorem mixedStepKernel_apply_of_emptyPairB (full : source.IsFull)
    (shape : (Out false).PieceIsTwo Finset.univ Finset.univ)
    (upper lower : (Out false).Port)
    (upperSide : (Out false).portSide upper = .top)
    (lowerSide : (Out false).portSide lower = .bottom)
    (upperFixed : (Out false).edgeForm ((Out false).portEdge upper) = .nonemptyEnd .fixed)
    (lowerFixed : (Out false).edgeForm ((Out false).portEdge lower) = .nonemptyEnd .fixed)
    (epsilon : ℝ)
    {g : Definition73AllEdgeRealAssociatedVariables d (Out true) →
      Definition73AllEdgeRealAssociatedVariables d (Out true)}
    {h : Definition73AllEdgeRealAssociatedVariables d source.incidence →
      Definition73AllEdgeRealAssociatedVariables d source.incidence}
    (pair : EmptyPairB source deletion.sourceWellFormed S g h) (hh : Measurable h)
    (s : Definition73AllEdgeRealAssociatedVariables d (Out true)) :
    mixedStepKernel deletion full shape upper lower upperSide lowerSide upperFixed lowerFixed
        d epsilon (g s) =
      (mixedStepKernel deletion full shape upper lower upperSide lowerSide upperFixed lowerFixed
        d epsilon s).map h :=
  recovered_apply_of_emptyPairB _
    (copiedBoundary source deletion.sourceWellFormed S full d) _ pair hh
    (pair.copiedBoundary full) s

end NativeSteps

section CStep

variable (data : MoleculeData) (wf : data.WellFormed) (site : data.incidence.Atom) {d : ℕ}

/-- **The kept normal C step**, both geometries. -/
theorem normalCStepKernel_apply_of_emptyPairB (full : data.IsFull)
    (kind : data.incidence.atomKind site = .C)
    (shape : (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site) (epsilon : ℝ)
    {g : Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wf (Finset.univ.erase site) true).incidence →
      Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wf (Finset.univ.erase site) true).incidence}
    {h : Definition73AllEdgeRealAssociatedVariables d data.incidence →
      Definition73AllEdgeRealAssociatedVariables d data.incidence}
    (pair : EmptyPairB data wf (Finset.univ.erase site) g h) (hh : Measurable h)
    (s : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf (Finset.univ.erase site) true).incidence) :
    ActualNormalCRecoveredStep.stepKernel data wf site full kind shape geometry d epsilon (g s) =
      (ActualNormalCRecoveredStep.stepKernel data wf site full kind shape geometry d epsilon s).map h := by
  cases geometry with
  | inl first =>
      exact recovered_apply_of_emptyPairB _ (ActualTopCCopiedAnchor.copiedTop data wf site full)
        (ActualTopCNativeAngular.measurable_copiedTop data wf site full) pair hh
        (fun u => by
          funext edge
          exact congrFun (pair.copiedBoundary full u) _) s
  | inr last =>
      exact recovered_apply_of_emptyPairB _ (ActualNormalCNativeState.copiedBottom data wf site full)
        (ActualNormalCNativeAngular.measurable_copiedBottom data wf site full) pair hh
        (fun u => by
          funext edge
          exact congrFun (pair.copiedBoundary full u) _) s

end CStep

section Kept

variable {data : MoleculeData} {wf : data.WellFormed} {d : ℕ}

/-- **Every kept step kernel**, all six kinds. -/
theorem keptStep_kernel_apply_of_emptyPairB {selection : Finset data.incidence.Atom}
    (step : KeptStep data wf selection) (full : data.IsFull) (epsilon : ℝ)
    {g : Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wf selection true).incidence →
      Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wf selection true).incidence}
    {h : Definition73AllEdgeRealAssociatedVariables d data.incidence →
      Definition73AllEdgeRealAssociatedVariables d data.incidence}
    (pair : EmptyPairB data wf selection g h) (hh : Measurable h)
    (s : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection true).incidence) :
    step.kernel full d epsilon (g s) = (step.kernel full d epsilon s).map h := by
  cases step with
  | normalThree deletion shape =>
      exact normalStepKernel_apply_of_emptyPairB deletion full shape epsilon pair hh s
  | sameSideTwo deletion shape sameSide =>
      exact sameSideStepKernel_apply_of_emptyPairB deletion full shape sameSide epsilon pair hh s
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed =>
      exact mixedStepKernel_apply_of_emptyPairB deletion full shape upper lower upperSide
        lowerSide upperFixed lowerFixed epsilon pair hh s
  | normalC site kind shape geometry =>
      exact normalCStepKernel_apply_of_emptyPairB data wf site full kind shape geometry epsilon
        pair hh s
  | twoC site _kind _shape side _sideShape =>
      exact recoveredStepKernel_apply_of_emptyPairB full _ pair hh s
  | isolated selection _unaffected =>
      exact recoveredStepKernel_apply_of_emptyPairB full _ pair hh s

end Kept

/-! ## The selected normal O node -/

section NormalThree

variable {source target : MoleculeData} (deletion : ODeletion source target) {d : ℕ}

local notation "S" => Finset.univ.erase deletion.site.atom
local notation "A" => MoleculeData.incidence
  (generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true)

-- copy of the private `no_affected_univ` in `ActualComplementPartnerReadback`
private theorem no_affected_univB {M : RawIncidence} (path : M.LinePathWellFormed)
    (edgeClass : M.MaximalOvSegment) :
    ¬ RawIncidence.OvSegment.AffectedSegmentPorts.OriginalClassAffected path Finset.univ edgeClass := by
  rintro ⟨_, atom, _, outside⟩
  exact outside (Finset.mem_univ atom)

-- copy of the private `allSelected_empty_decode` in `ActualComplementPartnerReadback`
private theorem allSelected_empty_decodeB (data : MoleculeData) (wf : data.WellFormed)
    (edge : (generalCutOutputData data wf Finset.univ true).incidence.Edge)
    (empty : (generalCutOutputData data wf Finset.univ true).incidence.edgeForm edge =
      .emptyEnd) :
    (ActualDeletedFreeCutEdges.freeCutEmptyOriginalEquiv data wf Finset.univ ⟨edge, empty⟩).val =
      ActualDeletedFullSelection.allSelectedFreeEdgeEquiv data wf edge := by
  obtain ⟨original, rfl⟩ :=
    (ActualDeletedFullSelection.allSelectedFreeEdgeEquiv data wf).symm.surjective edge
  rw [Equiv.apply_symm_apply]
  let untouched : RawIncidence.OvSegment.GeneralCutRaw.UntouchedOriginalEdge
      wf.linePathWellFormed Finset.univ :=
    ⟨original, fun affected => no_affected_univB wf.linePathWellFormed _ affected.2⟩
  have originalEmpty : data.incidence.edgeForm original = .emptyEnd := by
    have form := ActualDeletedFullSelection.allSelectedFreeEdgeEquiv_form data wf
      ((ActualDeletedFullSelection.allSelectedFreeEdgeEquiv data wf).symm original)
    rw [Equiv.apply_symm_apply] at form
    exact form.trans empty
  have nonfixed : data.incidence.edgeForm untouched.val ≠ .nonemptyEnd .fixed := by
    change data.incidence.edgeForm original ≠ .nonemptyEnd .fixed
    rw [originalEmpty]
    intro equal
    cases equal
  let star : Definition73StarEdge
      (generalCutOutputData data wf Finset.univ true).incidence :=
    ⟨(ActualDeletedFullSelection.allSelectedFreeEdgeEquiv data wf).symm original,
      (RawIncidence.mem_starEdges _ _).mpr (Or.inr (Or.inr empty))⟩
  have named : MoleculeData.GeneralCutOutputCarriers.generalCutOutputStarSumEquiv data wf
      Finset.univ (Sum.inl star) =
      RawIncidence.OvSegment.GeneralCutStarData.generalCutStarNamedEquiv wf.linePathWellFormed
        wf.parentAcyclic Finset.univ ⟨Sum.inl untouched, nonfixed⟩ := by
    apply Subtype.ext
    change (generalCutOutputEdgeEquiv data wf Finset.univ true
      ((ActualDeletedFullSelection.allSelectedFreeEdgeEquiv data wf).symm original)).val =
        RawIncidence.OvSegment.GeneralCutRaw.generalCutEdgeNaming wf.linePathWellFormed
          wf.parentAcyclic Finset.univ (Sum.inl untouched)
    simp only [ActualDeletedFullSelection.allSelectedFreeEdgeEquiv, Equiv.symm_trans_apply,
      Equiv.apply_symm_apply]
    rfl
  change (RawIncidence.OvSegment.GeneralCutStarData.generalCutStarEdgeEquiv wf.linePathWellFormed
    wf.parentAcyclic Finset.univ
    (MoleculeData.GeneralCutOutputCarriers.generalCutOutputStarSumEquiv data wf Finset.univ
      (Sum.inl star))).val = original
  rw [named]
  exact RawIncidence.OvSegment.GeneralCutStarData.generalCutStarEdgeEquiv_untouched
    wf.linePathWellFormed wf.parentAcyclic Finset.univ untouched nonfixed

-- copy of the private `edgeOfEq` in `ActualComplementPartnerReadback`
private def edgeOfEqB (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (same : selection = Finset.univ) :
    (generalCutOutputData data wf selection true).incidence.Edge ≃ data.incidence.Edge := by
  rw [same]
  exact ActualDeletedFullSelection.allSelectedFreeEdgeEquiv data wf

-- copy of the private `empty_of_eq` in `ActualComplementPartnerReadback`
private theorem empty_of_eqB (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (same : selection = Finset.univ)
    (edge : (generalCutOutputData data wf selection true).incidence.Edge)
    (empty : (generalCutOutputData data wf selection true).incidence.edgeForm edge = .emptyEnd) :
    edgeOfEqB data wf selection same edge =
      (ActualDeletedFreeCutEdges.freeCutEmptyOriginalEquiv data wf selection ⟨edge, empty⟩).val := by
  subst selection
  exact (allSelected_empty_decodeB data wf edge empty).symm

-- copy of the private `allSelectedStateOfEq` in `ActualDeletedComplementSource`
private def stateOfEqB (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (same : selection = Finset.univ) (d : ℕ) :
    Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wf selection true).incidence ≃ᵐ
      Definition73AllEdgeRealAssociatedVariables d data.incidence := by
  subst selection
  exact ActualAllSelectedState.allSelectedFreeStateEquiv data wf d

private theorem stateOfEqB_snd_congr (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (same : selection = Finset.univ) {d : ℕ}
    (y y' : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection true).incidence) (sameTime : y.2 = y'.2) :
    (stateOfEqB data wf selection same d y).2 = (stateOfEqB data wf selection same d y').2 := by
  subst selection
  show (ActualAllSelectedState.allSelectedFreeStateEquiv data wf d y).2 =
    (ActualAllSelectedState.allSelectedFreeStateEquiv data wf d y').2
  have step : (ActualAllSelectedState.allSelectedFreeStateEquiv data wf d y).2 =
      (ActualAllSelectedState.allSelectedFreeStateEquiv data wf d (y'.1, y.2)).2 := rfl
  rw [step, sameTime]

-- copy of the private `empty_not_removed` in `ActualDeletedFreeCutEdges`
private theorem empty_not_removedB (e : source.incidence.Edge)
    (empty : source.incidence.edgeForm e = .emptyEnd) : e ∉ deletion.site.removedEdges := by
  intro removed
  rcases (deletion.site.mem_removedEdges_iff e).mp removed with
    firstLower | firstUpper | secondLower | secondUpper
  · exact deletion.firstReplacementForm.first_ne_emptyEnd (firstLower ▸ empty)
  · exact deletion.firstReplacementForm.second_ne_emptyEnd (firstUpper ▸ empty)
  · exact deletion.secondReplacementForm.first_ne_emptyEnd (secondLower ▸ empty)
  · exact deletion.secondReplacementForm.second_ne_emptyEnd (secondUpper ▸ empty)

/-- The whole-target chart sends an old empty end of the free output to the
deletion image of its original empty end. -/
theorem deletedFullFreeEdgeEquiv_old_emptyB (f : (A).Edge) (empty : (A).edgeForm f = .emptyEnd) :
    ActualDeletedFullSelection.deletedFullFreeEdgeEquiv deletion (Sum.inl f) =
      deletion.edgeMap (ActualDeletedFreeCutEdges.freeCutEmptyOriginalEquiv source
        deletion.sourceWellFormed S ⟨f, empty⟩).val := by
  change edgeOfEqB target deletion.targetWellFormed
    (ActualDeletedCutAtomPortEquiv.targetSelection deletion S)
    (ActualDeletedFullSelection.targetSelection_erase_site_eq_univ deletion)
    (ActualDeletedFreeEdgeEquiv.deletedFreeCutEdgeEquiv deletion S (Finset.notMem_erase _ _)
      (Sum.inl f)) = _
  rw [ActualDeletedFreeEdgeEquiv.deletedFreeCutEdgeEquiv_old_empty deletion S
    (Finset.notMem_erase _ _) ⟨f, empty⟩]
  rw [empty_of_eqB target deletion.targetWellFormed
    (ActualDeletedCutAtomPortEquiv.targetSelection deletion S)
    (ActualDeletedFullSelection.targetSelection_erase_site_eq_univ deletion)
    _ (ActualDeletedFreeCutEdges.deletedFreeCutEmptyEquiv deletion S (Sum.inl ⟨f, empty⟩)).property]
  exact ActualDeletedFreeCutEdges.deletedFreeCutEmptyEquiv_old_decode deletion S ⟨f, empty⟩

/-- Every target phase of the whole-target chart, through the inverse chart. -/
theorem deletedWholeStateEquiv_fst_apply
    (u : Definition73AllEdgeRealAssociatedVariables d (A))
    (extra : {edge : target.incidence.Edge //
      (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
        target.incidence.edgeForm edge = EdgeForm.emptyEnd} → PhasePoint d)
    (t : target.incidence.Edge) :
    (ActualDeletedComplementSource.deletedWholeStateEquiv deletion d (u, extra)).1 t =
      Sum.elim u.1 extra ((ActualDeletedFullSelection.deletedFullFreeEdgeEquiv deletion).symm t) := by
  have read := ActualComplementPartnerReadback.deletedWholeStateEquiv_phase deletion u extra
    ((ActualDeletedFullSelection.deletedFullFreeEdgeEquiv deletion).symm t)
  rw [Equiv.apply_symm_apply] at read
  exact read

/-- The clocks of the whole-target chart read only the clocks. -/
theorem deletedWholeStateEquiv_snd_congr
    (u u' : Definition73AllEdgeRealAssociatedVariables d (A)) (sameTime : u.2 = u'.2)
    (extra : {edge : target.incidence.Edge //
      (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
        target.incidence.edgeForm edge = EdgeForm.emptyEnd} → PhasePoint d) :
    (ActualDeletedComplementSource.deletedWholeStateEquiv deletion d (u, extra)).2 =
      (ActualDeletedComplementSource.deletedWholeStateEquiv deletion d (u', extra)).2 := by
  change (stateOfEqB target deletion.targetWellFormed
      (ActualDeletedCutAtomPortEquiv.targetSelection deletion S)
      (ActualDeletedFullSelection.targetSelection_erase_site_eq_univ deletion) d
      (ActualDeletedFreeState.deletedFreeStateEquiv deletion S (Finset.notMem_erase _ _) d
        (u, extra))).2 =
    (stateOfEqB target deletion.targetWellFormed
      (ActualDeletedCutAtomPortEquiv.targetSelection deletion S)
      (ActualDeletedFullSelection.targetSelection_erase_site_eq_univ deletion) d
      (ActualDeletedFreeState.deletedFreeStateEquiv deletion S (Finset.notMem_erase _ _) d
        (u', extra))).2
  apply stateOfEqB_snd_congr
  have step : (ActualDeletedFreeState.deletedFreeStateEquiv deletion S (Finset.notMem_erase _ _) d
      (u, extra)).2 =
      (ActualDeletedFreeState.deletedFreeStateEquiv deletion S (Finset.notMem_erase _ _) d
        ((u'.1, u.2), extra)).2 := rfl
  rw [step, sameTime]

/-- An empty end of the source is read at its free image. -/
theorem deletedFullFreeEdgeEquiv_symm_edgeMap_empty (e : source.incidence.Edge)
    (empty : source.incidence.edgeForm e = .emptyEnd) :
    (ActualDeletedFullSelection.deletedFullFreeEdgeEquiv deletion).symm (deletion.edgeMap e) =
      Sum.inl (freeEmptyImageB source deletion.sourceWellFormed S e empty) := by
  rw [Equiv.symm_apply_eq, deletedFullFreeEdgeEquiv_old_emptyB deletion _
    (freeEmptyImageB_emptyEnd source deletion.sourceWellFormed S e empty)]
  have decode := congrArg Subtype.val
    ((ActualDeletedFreeCutEdges.freeCutEmptyOriginalEquiv source deletion.sourceWellFormed
      S).apply_symm_apply ⟨e, empty⟩)
  exact congrArg deletion.edgeMap decode.symm

/-- A nonempty edge of the source never reads an empty end of the free output. -/
theorem deletedFullFreeEdgeEquiv_symm_edgeMap_nonempty (e : source.incidence.Edge)
    (nonempty : source.incidence.edgeForm e ≠ .emptyEnd) (f : (A).Edge)
    (read : (ActualDeletedFullSelection.deletedFullFreeEdgeEquiv deletion).symm
      (deletion.edgeMap e) = Sum.inl f) :
    (A).edgeForm f ≠ .emptyEnd := by
  intro empty
  apply nonempty
  have mapped := congrArg (ActualDeletedFullSelection.deletedFullFreeEdgeEquiv deletion) read
  rw [Equiv.apply_symm_apply, deletedFullFreeEdgeEquiv_old_emptyB deletion f empty] at mapped
  let original := ActualDeletedFreeCutEdges.freeCutEmptyOriginalEquiv source
    deletion.sourceWellFormed S ⟨f, empty⟩
  have same : original.val = e :=
    deletion.edgeMap_eq_of_retained_left (empty_not_removedB deletion original.val original.property)
      mapped.symm
  rw [← same]
  exact original.property

/-- The partner phase of the restoration, read at the anchor `old`. -/
def normalThreePhaseB (old : (A).Edge) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d (A))
    (theta : ActualNormalThreeAngularChart.AngularVariables d) : PhasePoint d :=
  ((state.1 old).1 + theta.1 • ((state.1 old).2 - theta.2.2) -
    epsilon • (theta.2.1 : Velocity d), theta.2.2)

/-- **The flux of a selected normal O node does not read a substituted
coordinate** when its anchor is not substituted. -/
theorem normalThreeFlux_of_anchor (old : (A).Edge)
    (s s' : Definition73AllEdgeRealAssociatedVariables d (A)) (anchor : s'.1 old = s.1 old)
    (theta : ActualNormalThreeAngularChart.AngularVariables d) :
    ActualNormalThreeAngularChart.flux deletion old s' theta =
      ActualNormalThreeAngularChart.flux deletion old s theta := by
  unfold ActualNormalThreeAngularChart.flux
  rw [anchor]

/-- **The restoration of a selected normal O node copies the empty ends.** -/
theorem normalThreeRestore_of_emptyPairB
    {g : Definition73AllEdgeRealAssociatedVariables d (A) →
      Definition73AllEdgeRealAssociatedVariables d (A)}
    {h : Definition73AllEdgeRealAssociatedVariables d source.incidence →
      Definition73AllEdgeRealAssociatedVariables d source.incidence}
    (pair : EmptyPairB source deletion.sourceWellFormed S g h) (old : (A).Edge) (epsilon : ℝ)
    (s : Definition73AllEdgeRealAssociatedVariables d (A)) (anchor : (g s).1 old = s.1 old)
    (theta : ActualNormalThreeAngularChart.AngularVariables d) :
    ActualNormalThreeAngularChart.restore deletion old epsilon (g s) theta =
      h (ActualNormalThreeAngularChart.restore deletion old epsilon s theta) := by
  have phaseSame : normalThreePhaseB deletion old epsilon (g s) theta =
      normalThreePhaseB deletion old epsilon s theta := by
    unfold normalThreePhaseB
    rw [anchor]
  have readRestore : ∀ (u : Definition73AllEdgeRealAssociatedVariables d (A))
      (e : source.incidence.Edge),
      (ActualNormalThreeAngularChart.restore deletion old epsilon u theta).1 e =
        Sum.elim u.1 (fun _ => normalThreePhaseB deletion old epsilon u theta)
          ((ActualDeletedFullSelection.deletedFullFreeEdgeEquiv deletion).symm
            (deletion.edgeMap e)) := fun u e =>
    deletedWholeStateEquiv_fst_apply deletion u _ (deletion.edgeMap e)
  have copy : ∀ (e : source.incidence.Edge) (empty : source.incidence.edgeForm e = .emptyEnd),
      (ActualNormalThreeAngularChart.restore deletion old epsilon s theta).1 e =
        s.1 (freeEmptyImageB source deletion.sourceWellFormed S e empty) := by
    intro e empty
    rw [readRestore, deletedFullFreeEdgeEquiv_symm_edgeMap_empty deletion e empty, Sum.elim_inl]
  refine Prod.ext (funext fun e => ?_) ?_
  · rw [readRestore, phaseSame]
    by_cases empty : source.incidence.edgeForm e = .emptyEnd
    · rw [deletedFullFreeEdgeEquiv_symm_edgeMap_empty deletion e empty, Sum.elim_inl]
      exact (pair.matched s _ copy e empty).symm
    · rw [(pair.right _).1 e empty, readRestore]
      cases split : (ActualDeletedFullSelection.deletedFullFreeEdgeEquiv deletion).symm
          (deletion.edgeMap e) with
      | inl f =>
          exact (pair.left s).1 f
            (deletedFullFreeEdgeEquiv_symm_edgeMap_nonempty deletion e empty f split)
      | inr extra => rfl
  · rw [(pair.right _).2]
    have wholeTime := deletedWholeStateEquiv_snd_congr deletion (g s) s (pair.left s).2
      (fun _ => normalThreePhaseB deletion old epsilon s theta)
    have timeRead : ∀ u : Definition73AllEdgeRealAssociatedVariables d (A),
        (ActualNormalThreeAngularChart.restore deletion old epsilon u theta).2 =
          Function.update (ActualODeletionZeroExpansion.zeroExpansion deletion
            (ActualDeletedComplementSource.deletedWholeStateEquiv deletion d
              (u, fun _ => normalThreePhaseB deletion old epsilon u theta))).2
            deletion.site.atom theta.1 := fun _ => rfl
    have zeroTime : ∀ Z Z' : Definition73AllEdgeRealAssociatedVariables d target.incidence,
        Z.2 = Z'.2 → (ActualODeletionZeroExpansion.zeroExpansion deletion Z).2 =
          (ActualODeletionZeroExpansion.zeroExpansion deletion Z').2 := by
      intro Z Z' sameTime
      have step : (ActualODeletionZeroExpansion.zeroExpansion deletion Z).2 =
          (ActualODeletionZeroExpansion.zeroExpansion deletion (Z'.1, Z.2)).2 := rfl
      rw [step, sameTime]
    rw [timeRead, timeRead, phaseSame, zeroTime _ _ wholeTime]

end NormalThree

/-! ## The selected normal C node -/

section CommonCut

variable (data : MoleculeData) (wf : data.WellFormed) (S : Finset data.incidence.Atom)

/-- The whole-cut coordinate of an original end that is not fixed is its
untouched naming. -/
theorem originalEdgeInCut_of_endB (e : data.incidence.Edge) (endMem : e ∈ data.incidence.endEdges)
    (nonfixed : data.incidence.edgeForm e ≠ .nonemptyEnd .fixed) :
    RawIncidence.OvSegment.GeneralCutPhaseEmbedding.originalEdgeInCut wf.linePathWellFormed
        wf.parentAcyclic S e =
      RawIncidence.OvSegment.GeneralCutRaw.generalCutEdgeNaming wf.linePathWellFormed
        wf.parentAcyclic S (Sum.inl (RawIncidence.OvSegment.GeneralCutInheritedEnds.generalCutEndUntouched
          wf.linePathWellFormed S ⟨e, endMem⟩)) := by
  have star : e ∈ data.incidence.starEdges := by
    by_contra notStar
    exact nonfixed ((data.incidence.mem_fixedEndEdges e).mp
      ((data.incidence.not_mem_starEdges_iff_mem_fixedEndEdges e).mp notStar))
  have read := RawIncidence.OvSegment.GeneralCutPhaseEmbedding.originalEdgeInCut_star
    wf.linePathWellFormed wf.parentAcyclic S ⟨e, star⟩
  change RawIncidence.OvSegment.GeneralCutPhaseEmbedding.originalEdgeInCut wf.linePathWellFormed
    wf.parentAcyclic S e = _ at read
  rw [read]
  let untouched := RawIncidence.OvSegment.GeneralCutInheritedEnds.generalCutEndUntouched
    wf.linePathWellFormed S ⟨e, endMem⟩
  have label : (⟨e, star⟩ : Definition73StarEdge data.incidence) =
      RawIncidence.OvSegment.GeneralCutStarData.generalCutStarEdgeEquiv wf.linePathWellFormed
        wf.parentAcyclic S
        (RawIncidence.OvSegment.GeneralCutStarData.generalCutStarNamedEquiv wf.linePathWellFormed
          wf.parentAcyclic S ⟨Sum.inl untouched, nonfixed⟩) :=
    Subtype.ext (RawIncidence.OvSegment.GeneralCutStarData.generalCutStarEdgeEquiv_untouched
      wf.linePathWellFormed wf.parentAcyclic S untouched nonfixed).symm
  rw [label, Equiv.symm_apply_apply]
  rfl

/-- **The original line of the free image of an empty end** is the line of
that empty end. -/
theorem outputOldLine_freeEmptyImageB (e : data.incidence.Edge)
    (empty : data.incidence.edgeForm e = .emptyEnd) :
    TerminalFixedLine.outputOldLine data wf S true
        ((generalCutOutputData data wf S true).incidence.lineOfEdge
          (freeEmptyImageB data wf S e empty)) =
      data.incidence.lineOfEdge e := by
  rw [TerminalFixedLine.outputOldLine_lineOfEdge]
  have whole : ((generalCutOutputRealization data wf S true).edgeEquiv.symm
      (freeEmptyImageB data wf S e empty)).val =
      RawIncidence.OvSegment.GeneralCutPhaseEmbedding.originalEdgeInCut wf.linePathWellFormed
        wf.parentAcyclic S e :=
    (originalEdgeInCut_freeEmptyImageB data wf S e empty).symm
  have endMem : e ∈ data.incidence.endEdges :=
    (data.incidence.mem_endEdges e).mpr (Or.inr (Or.inr empty))
  have nonfixed : data.incidence.edgeForm e ≠ .nonemptyEnd .fixed := by
    rw [empty]
    intro impossible
    cases impossible
  rw [whole, originalEdgeInCut_of_endB data wf S e endMem nonfixed]
  exact RawIncidence.OvSegment.GeneralCutRaw.generalCutRaw_untouched_lineOfEdge
    wf.linePathWellFormed wf.parentAcyclic S _

/-- The free image of an empty end is the bottom end of its own line. -/
theorem bottomEndOf_lineOfEdge_freeEmptyImageB (e : data.incidence.Edge)
    (empty : data.incidence.edgeForm e = .emptyEnd) :
    ((generalCutOutputData_wellFormed data wf S true).linePathWellFormed.lineEnds.bottomEndOf
        ((generalCutOutputData data wf S true).incidence.lineOfEdge
          (freeEmptyImageB data wf S e empty))).1 =
      freeEmptyImageB data wf S e empty :=
  congrArg Subtype.val
    ((generalCutOutputData_wellFormed data wf S true).linePathWellFormed.lineEnds.bottomEndOf_lineOfEdge
      ⟨freeEmptyImageB data wf S e empty,
        (generalCutOutputData data wf S true).incidence.isBottomEnd_of_emptyEnd
          (freeEmptyImageB_emptyEnd data wf S e empty)⟩)

/-- An empty end is the only edge of its line. -/
theorem eq_of_lineOfEdge_eq_emptyB {M : RawIncidence} (path : M.LinePathWellFormed)
    {e x : M.Edge} (empty : M.edgeForm e = .emptyEnd)
    (same : M.lineOfEdge x = M.lineOfEdge e) : x = e := by
  have bottom : (path.lineEnds.bottomEndOf (M.lineOfEdge e)).1 = e :=
    congrArg Subtype.val (path.lineEnds.bottomEndOf_lineOfEdge ⟨e, M.isBottomEnd_of_emptyEnd empty⟩)
  have single := path.edgesOfLine_eq_singleton_of_bottom_emptyEnd (M.lineOfEdge e)
    (by rw [bottom]; exact empty)
  have member : x ∈ M.edgesOfLine (M.lineOfEdge e) :=
    Finset.mem_filter.mpr ⟨M.mem_edgeFinset x, same⟩
  rw [single, bottom, Finset.mem_singleton] at member
  exact member

/-- On the image of a free line, a nonempty original edge has a nonempty free
bottom end. -/
theorem free_bottom_nonempty_of_lineB (b : data.incidence.Edge)
    (nonempty : data.incidence.edgeForm b ≠ .emptyEnd)
    (line : (generalCutOutputData data wf S true).incidence.Line)
    (read : TerminalFixedLine.outputOldLine data wf S true line = data.incidence.lineOfEdge b) :
    (generalCutOutputData data wf S true).incidence.edgeForm
      ((generalCutOutputData_wellFormed data wf S true).linePathWellFormed.lineEnds.bottomEndOf
        line).1 ≠ .emptyEnd := by
  intro empty
  let original := ActualDeletedFreeCutEdges.freeCutEmptyOriginalEquiv data wf S ⟨_, empty⟩
  have image : freeEmptyImageB data wf S original.val original.property =
      ((generalCutOutputData_wellFormed data wf S true).linePathWellFormed.lineEnds.bottomEndOf
        line).1 :=
    congrArg Subtype.val
      ((ActualDeletedFreeCutEdges.freeCutEmptyOriginalEquiv data wf S).symm_apply_apply ⟨_, empty⟩)
  have lineRead := outputOldLine_freeEmptyImageB data wf S original.val original.property
  rw [image, RawIncidence.LineEndWellFormed.lineOfEdge_bottomEndOf, read] at lineRead
  exact nonempty
    ((eq_of_lineOfEdge_eq_emptyB wf.linePathWellFormed original.property lineRead) ▸
      original.property)

-- copy of the private `bottom_line_evaluate` in `ActualTopCFreeBottom`
theorem bottomToLine_applyB {N : RawIncidence} (ends : N.LineEndWellFormed) {d : ℕ}
    (bottom : Definition73BottomEndPhaseConfiguration d N) (line : N.Line) :
    definition73BottomEndToLinePhaseMeasurableEquiv ends d bottom line =
      bottom (ends.bottomEndOf line) := by
  have read := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : N.Line => PhasePoint d) ends.lineEquivBottomEnd.symm bottom
    (ends.lineEquivBottomEnd line)
  rw [Equiv.symm_apply_apply] at read
  exact read

theorem bottomToLine_symm_applyB {N : RawIncidence} (ends : N.LineEndWellFormed) {d : ℕ}
    (live : Definition73LinePhaseConfiguration d N) (b : N.BottomEnd) :
    (definition73BottomEndToLinePhaseMeasurableEquiv ends d).symm live b =
      live (N.lineOfEdge b.1) := by
  have read := bottomToLine_applyB ends
    ((definition73BottomEndToLinePhaseMeasurableEquiv ends d).symm live) (N.lineOfEdge b.1)
  rw [MeasurableEquiv.apply_symm_apply, ends.bottomEndOf_lineOfEdge] at read
  exact read.symm

/-- The atom output coordinates read only nonempty edges and the clock. -/
theorem kernelOutputCoordinates_of_onlyEmptyB {M : RawIncidence} (path : M.LinePathWellFormed)
    {atom : M.Atom} (presentation : M.Definition73AtomBranchPresentation atom) {d : ℕ}
    {g : Definition73AllEdgeRealAssociatedVariables d M → Definition73AllEdgeRealAssociatedVariables d M}
    (only : OnlyEmptyB M g) (s : Definition73AllEdgeRealAssociatedVariables d M) :
    presentation.kernelOutputCoordinates (g s) = presentation.kernelOutputCoordinates s := by
  change (((g s).1 (M.portEdge presentation.topFirst), (g s).1 (M.portEdge presentation.topSecond)),
      (g s).2 atom) =
    ((s.1 (M.portEdge presentation.topFirst), s.1 (M.portEdge presentation.topSecond)), s.2 atom)
  rw [(only s).1 _ (M.portEdge_ne_emptyEnd path _), (only s).1 _ (M.portEdge_ne_emptyEnd path _),
    (only s).2]

end CommonCut

section NormalC

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)
  (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
  (shape : (generalCutOutputData source wf (Finset.univ.erase site) false).incidence.PieceIsThree
    Finset.univ Finset.univ)

/-- The free line of the connecting C strand is not an empty line. -/
theorem firstFreeLine_bottom_ne_emptyEndB :
    (generalCutOutputData source wf (Finset.univ.erase site) true).incidence.edgeForm
      ((generalCutOutputData_wellFormed source wf (Finset.univ.erase site)
        true).linePathWellFormed.lineEnds.bottomEndOf
        (ActualNormalCIncomingReaders.firstFreeLine source wf site full kind shape)).1 ≠
      .emptyEnd := by
  have read := ActualNormalCIncomingReaders.firstFreeLine_read source wf site full kind shape
  change TerminalFixedLine.outputOldLine source wf (Finset.univ.erase site) true
      (ActualNormalCIncomingReaders.firstFreeLine source wf site full kind shape) =
    source.incidence.lineOfEdge (source.incidence.portEdge
      (ActualNormalCPhaseSplit.sitePresentation source wf site full kind shape).bottomFirst) at read
  exact free_bottom_nonempty_of_lineB source wf (Finset.univ.erase site) _
    (source.incidence.portEdge_ne_emptyEnd wf.linePathWellFormed _) _ read

theorem firstFreeLine_top_ne_emptyEndB :
    (generalCutOutputData source wf (Finset.univ.erase site) true).incidence.edgeForm
      ((generalCutOutputData_wellFormed source wf (Finset.univ.erase site)
        true).linePathWellFormed.lineEnds.topEndOf
        (ActualNormalCIncomingReaders.firstFreeLine source wf site full kind shape)).1 ≠
      .emptyEnd :=
  ((generalCutOutputData_wellFormed source wf (Finset.univ.erase site)
    true).linePathWellFormed.exists_traversal_of_bottom_not_emptyEnd _
      (firstFreeLine_bottom_ne_emptyEndB source wf site full kind shape)).1

theorem missingLine_not_mem_rangeB :
    ActualNormalCPhaseSplit.missingLine source wf site full kind shape ∉
      Set.range (ActualNormalCSourceReadback.freeLineEmbedding source wf site full kind shape) := by
  rintro ⟨line, read⟩
  have inl := ActualNormalCPhaseSplit.lineSumEquiv_inl source wf site full kind shape line
  have same := (ActualNormalCPhaseSplit.lineSumEquiv source wf site full kind shape).injective
    (inl.trans read)
  cases same

theorem line_casesB (line : source.incidence.Line) :
    (∃ free, ActualNormalCSourceReadback.freeLineEmbedding source wf site full kind shape free =
      line) ∨ line = ActualNormalCPhaseSplit.missingLine source wf site full kind shape := by
  obtain ⟨label, rfl⟩ :=
    (ActualNormalCPhaseSplit.lineSumEquiv source wf site full kind shape).surjective line
  cases label with
  | inl free =>
      exact Or.inl ⟨free, (ActualNormalCPhaseSplit.lineSumEquiv_inl source wf site full kind
        shape free).symm⟩
  | inr point =>
      cases point
      exact Or.inr rfl

/-- The C anchors of both geometries are not substituted. -/
theorem freeRawAnchor_of_emptyPairB {d : ℕ}
    {g : Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData source wf (Finset.univ.erase site) true).incidence →
      Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData source wf (Finset.univ.erase site) true).incidence}
    {h : Definition73AllEdgeRealAssociatedVariables d source.incidence →
      Definition73AllEdgeRealAssociatedVariables d source.incidence}
    (pair : EmptyPairB source wf (Finset.univ.erase site) g h)
    (s : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source wf (Finset.univ.erase site) true).incidence) :
    ActualNormalCFreeRawAngular.rawAnchor source wf site full kind shape (g s) =
      ActualNormalCFreeRawAngular.rawAnchor source wf site full kind shape s :=
  (pair.left s).1 _ (firstFreeLine_top_ne_emptyEndB source wf site full kind shape)

theorem topRawAnchor_of_emptyPairB {d : ℕ}
    {g : Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData source wf (Finset.univ.erase site) true).incidence →
      Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData source wf (Finset.univ.erase site) true).incidence}
    {h : Definition73AllEdgeRealAssociatedVariables d source.incidence →
      Definition73AllEdgeRealAssociatedVariables d source.incidence}
    (pair : EmptyPairB source wf (Finset.univ.erase site) g h)
    (s : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source wf (Finset.univ.erase site) true).incidence) :
    ActualTopCSourceAngular.rawAnchor source wf site full kind shape (g s) =
      ActualTopCSourceAngular.rawAnchor source wf site full kind shape s := by
  change ActualTopCChosenPair.bottomAnchor source wf site full kind shape
      (definition73BottomEndPhaseRestriction (g s).1) =
    ActualTopCChosenPair.bottomAnchor source wf site full kind shape
      (definition73BottomEndPhaseRestriction s.1)
  unfold ActualTopCChosenPair.bottomAnchor
  rw [bottomToLine_applyB, bottomToLine_applyB]
  exact (pair.left s).1 _ (firstFreeLine_bottom_ne_emptyEndB source wf site full kind shape)

/-- **The flux of a selected C node is unchanged**, both geometries. -/
theorem normalCStepFlux_of_emptyPairB (geometry : ActualMixedNormalAngularPrefix.CGeometry source site)
    {d : ℕ}
    {g : Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData source wf (Finset.univ.erase site) true).incidence →
      Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData source wf (Finset.univ.erase site) true).incidence}
    {h : Definition73AllEdgeRealAssociatedVariables d source.incidence →
      Definition73AllEdgeRealAssociatedVariables d source.incidence}
    (pair : EmptyPairB source wf (Finset.univ.erase site) g h)
    (s : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source wf (Finset.univ.erase site) true).incidence)
    (theta : ActualNormalThreeAngularChart.AngularVariables d) :
    ActualNormalCStepAngular.flux source wf site full kind shape geometry (g s) theta =
      ActualNormalCStepAngular.flux source wf site full kind shape geometry s theta := by
  cases geometry with
  | inl first =>
      change ActualTopCAngularVariables.flux
          (ActualTopCSourceAngular.rawAnchor source wf site full kind shape (g s)) theta =
        ActualTopCAngularVariables.flux
          (ActualTopCSourceAngular.rawAnchor source wf site full kind shape s) theta
      rw [topRawAnchor_of_emptyPairB source wf site full kind shape pair s]
  | inr last =>
      change ActualNormalCFreeRawAngular.incomingFlux source wf site full kind shape (g s)
          theta.2.1 theta.2.2 =
        ActualNormalCFreeRawAngular.incomingFlux source wf site full kind shape s theta.2.1 theta.2.2
      unfold ActualNormalCFreeRawAngular.incomingFlux
      rw [freeRawAnchor_of_emptyPairB source wf site full kind shape pair s]

end NormalC

section BottomC

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)
  (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
  (shape : (generalCutOutputData source wf (Finset.univ.erase site) false).incidence.PieceIsThree
    Finset.univ Finset.univ) {d : ℕ}
  (schedule : source.incidence.Definition73AtomLinearization)
  (last : (schedule.indexOf site).val + 1 = source.incidence.atomCount)
  (presentations : source.incidence.Definition73AtomBranchPresentationFamily)

/-- Every original bottom of the last-C decoder is the line extension of the
free bottoms. -/
theorem rawStepDecode_bottomB (phase : PhasePoint d)
    (history : Definition73GrowingHistoryPrefix d
      (generalCutOutputData source wf (Finset.univ.erase site) true).incidence
      (generalCutOutputData source wf (Finset.univ.erase site) true).incidence.atomCount)
    (output : Definition73LocalPhaseTimeOutput d) (b : source.incidence.BottomEnd) :
    (ActualNormalCBottomAngular.rawStepDecode source wf site full kind shape schedule last
        presentations phase history output).1 b.1 =
      BackwardSpectatorReconstruction.lineExtend
        (ActualNormalCSourceReadback.freeLineEmbedding source wf site full kind shape)
        (ActualNormalCPhaseSplit.reconstructPrefix source wf site full kind shape schedule
          presentations phase history).1
        (definition73BottomEndToLinePhaseMeasurableEquiv
          (generalCutOutputData_wellFormed source wf (Finset.univ.erase site)
            true).linePathWellFormed.lineEnds d history.1)
        (source.incidence.lineOfEdge b.1) := by
  have chart := congrFun (congrArg Prod.fst
    (ActualNormalCLastStep.terminalDecode_history source wf site schedule last presentations
      (definition73GrowingHistoryAppend _
        ((ActualNormalCPhaseSplit.reconstructPrefix source wf site full kind shape schedule
          presentations phase history).2, output)))) b
  refine chart.trans ?_
  exact bottomToLine_symm_applyB wf.linePathWellFormed.lineEnds _ b

theorem rawStepDecode_retainedB (phase : PhasePoint d)
    (history : Definition73GrowingHistoryPrefix d
      (generalCutOutputData source wf (Finset.univ.erase site) true).incidence
      (generalCutOutputData source wf (Finset.univ.erase site) true).incidence.atomCount)
    (output : Definition73LocalPhaseTimeOutput d) (b : source.incidence.BottomEnd)
    (line : (generalCutOutputData source wf (Finset.univ.erase site) true).incidence.Line)
    (hline : ActualNormalCSourceReadback.freeLineEmbedding source wf site full kind shape line =
      source.incidence.lineOfEdge b.1) :
    (ActualNormalCBottomAngular.rawStepDecode source wf site full kind shape schedule last
        presentations phase history output).1 b.1 =
      history.1 ((generalCutOutputData_wellFormed source wf (Finset.univ.erase site)
        true).linePathWellFormed.lineEnds.bottomEndOf line) := by
  rw [rawStepDecode_bottomB, ← hline, BackwardSpectatorReconstruction.lineExtend_retained]
  exact bottomToLine_applyB _ _ _

theorem rawStepDecode_missingB (phase : PhasePoint d)
    (history : Definition73GrowingHistoryPrefix d
      (generalCutOutputData source wf (Finset.univ.erase site) true).incidence
      (generalCutOutputData source wf (Finset.univ.erase site) true).incidence.atomCount)
    (output : Definition73LocalPhaseTimeOutput d) (b : source.incidence.BottomEnd)
    (missing : source.incidence.lineOfEdge b.1 =
      ActualNormalCPhaseSplit.missingLine source wf site full kind shape) :
    (ActualNormalCBottomAngular.rawStepDecode source wf site full kind shape schedule last
        presentations phase history output).1 b.1 = phase := by
  rw [rawStepDecode_bottomB, missing, BackwardSpectatorReconstruction.lineExtend_omitted _ _ _ _
    (missingLine_not_mem_rangeB source wf site full kind shape)]
  exact ActualNormalCPhaseSplit.reconstructPrefix_missing source wf site full kind shape schedule
    presentations phase history

/-- The outputs of the last-C decoder read only the free outputs. -/
theorem rawStepDecode_outputs_congrB (phase : PhasePoint d)
    (output : Definition73LocalPhaseTimeOutput d)
    (history history' : Definition73GrowingHistoryPrefix d
      (generalCutOutputData source wf (Finset.univ.erase site) true).incidence
      (generalCutOutputData source wf (Finset.univ.erase site) true).incidence.atomCount)
    (same : history.2 = history'.2) :
    (definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed presentations
        (ActualNormalCBottomAngular.rawStepDecode source wf site full kind shape schedule last
          presentations phase history output)).2 =
      (definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed presentations
        (ActualNormalCBottomAngular.rawStepDecode source wf site full kind shape schedule last
          presentations phase history' output)).2 := by
  have c1 := congrArg Prod.snd
    (ActualNormalCLastStep.terminalDecode_history source wf site schedule last presentations
      (definition73GrowingHistoryAppend _
        ((ActualNormalCPhaseSplit.reconstructPrefix source wf site full kind shape schedule
          presentations phase history).2, output)))
  have c2 := congrArg Prod.snd
    (ActualNormalCLastStep.terminalDecode_history source wf site schedule last presentations
      (definition73GrowingHistoryAppend _
        ((ActualNormalCPhaseSplit.reconstructPrefix source wf site full kind shape schedule
          presentations phase history').2, output)))
  refine c1.trans (Eq.trans ?_ c2.symm)
  have tails : (definition73GrowingHistoryAppend _
      ((ActualNormalCPhaseSplit.reconstructPrefix source wf site full kind shape schedule
        presentations phase history).2, output)).2 =
      (definition73GrowingHistoryAppend _
        ((ActualNormalCPhaseSplit.reconstructPrefix source wf site full kind shape schedule
          presentations phase history').2, output)).2 := by
    change Fin.snoc (α := fun _ => Definition73LocalPhaseTimeOutput d) history.2 output =
      Fin.snoc (α := fun _ => Definition73LocalPhaseTimeOutput d) history'.2 output
    rw [same]
  rw [tails]

/-- **The restoration of a selected LAST C node copies the empty ends.** -/
theorem normalCBottomRestore_of_emptyPairB (epsilon : ℝ)
    {g : Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData source wf (Finset.univ.erase site) true).incidence →
      Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData source wf (Finset.univ.erase site) true).incidence}
    {h : Definition73AllEdgeRealAssociatedVariables d source.incidence →
      Definition73AllEdgeRealAssociatedVariables d source.incidence}
    (pair : EmptyPairB source wf (Finset.univ.erase site) g h)
    (s : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source wf (Finset.univ.erase site) true).incidence)
    (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) :
    ActualNormalCFreeRawAngular.restore source wf site full kind shape schedule last presentations
        epsilon (g s) time omega velocity =
      h (ActualNormalCFreeRawAngular.restore source wf site full kind shape schedule last
        presentations epsilon s time omega velocity) := by
  let phaseOf : PhasePoint d → PhasePoint d := fun anchor =>
    (anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d), velocity)
  let outputOf : PhasePoint d → Definition73LocalPhaseTimeOutput d := fun anchor =>
    (definition73SerialOutput .C epsilon (time, (anchor, phaseOf anchor)), time)
  let H := fun u : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source wf (Finset.univ.erase site) true).incidence =>
    ActualNormalCFreeRawAngular.freeHistoryOfRaw source wf site schedule presentations u
  have unfoldY : ∀ u, ActualNormalCFreeRawAngular.restore source wf site full kind shape schedule
      last presentations epsilon u time omega velocity =
      ActualNormalCBottomAngular.rawStepDecode source wf site full kind shape schedule last
        presentations (phaseOf (ActualNormalCFreeRawAngular.rawAnchor source wf site full kind shape u))
        (H u) (outputOf (ActualNormalCFreeRawAngular.rawAnchor source wf site full kind shape u)) := by
    intro u
    rw [← ActualNormalCFreeRawAngular.freeAnchor_historyOfRaw source wf site full kind shape
      schedule presentations u]
    rfl
  rw [unfoldY, unfoldY, freeRawAnchor_of_emptyPairB source wf site full kind shape pair s]
  set a := ActualNormalCFreeRawAngular.rawAnchor source wf site full kind shape s
  let chartF := definition73AtomOutputHistoryMeasurableEquiv
    (generalCutOutputData_wellFormed source wf (Finset.univ.erase site) true).linePathWellFormed
    (ActualNormalCSourceReadback.freePresentations source wf site presentations) (d := d)
  have chartOut : (chartF (g s)).2 = (chartF s).2 := by
    funext atom
    exact kernelOutputCoordinates_of_onlyEmptyB
      (generalCutOutputData_wellFormed source wf (Finset.univ.erase site) true).linePathWellFormed
      _ pair.left s
  have histOut : (H (g s)).2 = (H s).2 := by
    change ((ActualNormalCSourceReadback.freeSchedule source wf site
        schedule).definition73GrowingHistoryTerminalMeasurableEquiv (chartF (g s))).2 =
      ((ActualNormalCSourceReadback.freeSchedule source wf site
        schedule).definition73GrowingHistoryTerminalMeasurableEquiv (chartF s)).2
    have step : ((ActualNormalCSourceReadback.freeSchedule source wf site
        schedule).definition73GrowingHistoryTerminalMeasurableEquiv (chartF (g s))).2 =
        ((ActualNormalCSourceReadback.freeSchedule source wf site
          schedule).definition73GrowingHistoryTerminalMeasurableEquiv
            ((chartF s).1, (chartF (g s)).2)).2 := rfl
    rw [step, chartOut]
  have copy : ∀ (u : Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData source wf (Finset.univ.erase site) true).incidence)
      (e : source.incidence.Edge) (empty : source.incidence.edgeForm e = .emptyEnd),
      (ActualNormalCBottomAngular.rawStepDecode source wf site full kind shape schedule last
        presentations (phaseOf a) (H u) (outputOf a)).1 e =
        u.1 (freeEmptyImageB source wf (Finset.univ.erase site) e empty) := by
    intro u e empty
    have read := rawStepDecode_retainedB source wf site full kind shape schedule last presentations
      (phaseOf a) (H u) (outputOf a) ⟨e, source.incidence.isBottomEnd_of_emptyEnd empty⟩
      ((generalCutOutputData source wf (Finset.univ.erase site) true).incidence.lineOfEdge
        (freeEmptyImageB source wf (Finset.univ.erase site) e empty))
      (outputOldLine_freeEmptyImageB source wf (Finset.univ.erase site) e empty)
    refine read.trans ?_
    change u.1 ((generalCutOutputData_wellFormed source wf (Finset.univ.erase site)
      true).linePathWellFormed.lineEnds.bottomEndOf
        ((generalCutOutputData source wf (Finset.univ.erase site) true).incidence.lineOfEdge
          (freeEmptyImageB source wf (Finset.univ.erase site) e empty))).1 = _
    rw [bottomEndOf_lineOfEdge_freeEmptyImageB]
  apply (definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed presentations
    (d := d)).injective
  refine Prod.ext (funext fun b => ?_) ?_
  · change (ActualNormalCBottomAngular.rawStepDecode source wf site full kind shape schedule last
        presentations (phaseOf a) (H (g s)) (outputOf a)).1 b.1 =
      (h (ActualNormalCBottomAngular.rawStepDecode source wf site full kind shape schedule last
        presentations (phaseOf a) (H s) (outputOf a))).1 b.1
    rcases line_casesB source wf site full kind shape (source.incidence.lineOfEdge b.1) with
      ⟨line, hline⟩ | missing
    · rw [rawStepDecode_retainedB source wf site full kind shape schedule last presentations
        (phaseOf a) (H (g s)) (outputOf a) b line hline]
      by_cases empty : source.incidence.edgeForm b.1 = .emptyEnd
      · have lineEq : line = (generalCutOutputData source wf (Finset.univ.erase site)
            true).incidence.lineOfEdge (freeEmptyImageB source wf (Finset.univ.erase site) b.1 empty) :=
          (ActualNormalCSourceReadback.freeLineEmbedding source wf site full kind shape).injective
            (hline.trans (outputOldLine_freeEmptyImageB source wf (Finset.univ.erase site) b.1
              empty).symm)
        rw [pair.matched s _ (copy s) b.1 empty]
        change (g s).1 ((generalCutOutputData_wellFormed source wf (Finset.univ.erase site)
          true).linePathWellFormed.lineEnds.bottomEndOf line).1 = _
        rw [lineEq, bottomEndOf_lineOfEdge_freeEmptyImageB]
      · rw [(pair.right _).1 _ empty, rawStepDecode_retainedB source wf site full kind shape
          schedule last presentations (phaseOf a) (H s) (outputOf a) b line hline]
        exact (pair.left s).1 _
          (free_bottom_nonempty_of_lineB source wf (Finset.univ.erase site) b.1 empty line hline)
    · have nonempty : source.incidence.edgeForm b.1 ≠ .emptyEnd := by
        intro empty
        exact missingLine_not_mem_rangeB source wf site full kind shape
          ⟨_, (outputOldLine_freeEmptyImageB source wf (Finset.univ.erase site) b.1 empty).trans
            missing⟩
      rw [(pair.right _).1 _ nonempty,
        rawStepDecode_missingB source wf site full kind shape schedule last presentations
          (phaseOf a) (H (g s)) (outputOf a) b missing,
        rawStepDecode_missingB source wf site full kind shape schedule last presentations
          (phaseOf a) (H s) (outputOf a) b missing]
  · funext atom
    change (presentations atom).kernelOutputCoordinates
        (ActualNormalCBottomAngular.rawStepDecode source wf site full kind shape schedule last
          presentations (phaseOf a) (H (g s)) (outputOf a)) =
      (presentations atom).kernelOutputCoordinates
        (h (ActualNormalCBottomAngular.rawStepDecode source wf site full kind shape schedule last
          presentations (phaseOf a) (H s) (outputOf a)))
    rw [kernelOutputCoordinates_of_onlyEmptyB wf.linePathWellFormed _ pair.right]
    exact congrFun (rawStepDecode_outputs_congrB source wf site full kind shape schedule last
      presentations (phaseOf a) (outputOf a) (H (g s)) (H s) histOut) atom

end BottomC

section TopC

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)
  (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
  (shape : (generalCutOutputData source wf (Finset.univ.erase site) false).incidence.PieceIsThree
    Finset.univ Finset.univ) {d : ℕ}
  (schedule : source.incidence.Definition73AtomLinearization)
  (first : (schedule.indexOf site).val = 0)
  (presentations : source.incidence.Definition73AtomBranchPresentationFamily)

/-- Every original bottom of the first-C earlier history. -/
theorem firstHistory_bottomB
    (bottom : Definition73BottomEndPhaseConfiguration d
      (generalCutOutputData source wf (Finset.univ.erase site) true).incidence)
    (phase : PhasePoint d) (output : ℝ × (PhasePoint d × PhasePoint d))
    (b : source.incidence.BottomEnd) :
    (ActualTopCChosenPair.firstHistory source wf site full kind shape bottom phase output).1 b =
      Function.update (Function.update
        (ActualNormalCPhaseSplit.assembleLive source wf site full kind shape
          (definition73BottomEndToLinePhaseMeasurableEquiv
            (generalCutOutputData_wellFormed source wf (Finset.univ.erase site)
              true).linePathWellFormed.lineEnds d bottom) phase)
        (source.incidence.lineOfEdge (source.incidence.portEdge
          (ActualNormalCPhaseSplit.sitePresentation source wf site full kind shape).bottomFirst))
        output.2.1)
        (source.incidence.lineOfEdge (source.incidence.portEdge
          (ActualNormalCPhaseSplit.sitePresentation source wf site full kind shape).bottomSecond))
        output.2.2 (source.incidence.lineOfEdge b.1) :=
  bottomToLine_symm_applyB wf.linePathWellFormed.lineEnds _ b

theorem firstLine_ne_secondLineB :
    source.incidence.lineOfEdge (source.incidence.portEdge
        (ActualNormalCPhaseSplit.sitePresentation source wf site full kind shape).bottomFirst) ≠
      source.incidence.lineOfEdge (source.incidence.portEdge
        (ActualNormalCPhaseSplit.sitePresentation source wf site full kind shape).bottomSecond) := by
  intro same
  apply missingLine_not_mem_rangeB source wf site full kind shape
  refine ⟨ActualNormalCIncomingReaders.firstFreeLine source wf site full kind shape, ?_⟩
  rw [ActualNormalCIncomingReaders.firstFreeLine_read, same,
    ActualNormalCPhaseSplit.missingLine_eq_bottomSecond]

/-- A bottom on a retained free line other than the connecting one reads the
free bottom of that line. -/
theorem firstHistory_bottom_retainedB
    (bottom : Definition73BottomEndPhaseConfiguration d
      (generalCutOutputData source wf (Finset.univ.erase site) true).incidence)
    (phase : PhasePoint d) (output : ℝ × (PhasePoint d × PhasePoint d))
    (b : source.incidence.BottomEnd)
    (line : (generalCutOutputData source wf (Finset.univ.erase site) true).incidence.Line)
    (hline : ActualNormalCSourceReadback.freeLineEmbedding source wf site full kind shape line =
      source.incidence.lineOfEdge b.1)
    (notFirst : source.incidence.lineOfEdge b.1 ≠ source.incidence.lineOfEdge
      (source.incidence.portEdge
        (ActualNormalCPhaseSplit.sitePresentation source wf site full kind shape).bottomFirst)) :
    (ActualTopCChosenPair.firstHistory source wf site full kind shape bottom phase output).1 b =
      bottom ((generalCutOutputData_wellFormed source wf (Finset.univ.erase site)
        true).linePathWellFormed.lineEnds.bottomEndOf line) := by
  have notSecond : source.incidence.lineOfEdge b.1 ≠ source.incidence.lineOfEdge
      (source.incidence.portEdge
        (ActualNormalCPhaseSplit.sitePresentation source wf site full kind shape).bottomSecond) := by
    intro same
    apply missingLine_not_mem_rangeB source wf site full kind shape
    refine ⟨line, ?_⟩
    rw [hline, same, ActualNormalCPhaseSplit.missingLine_eq_bottomSecond]
  rw [firstHistory_bottomB, Function.update_of_ne notSecond, Function.update_of_ne notFirst,
    ← hline]
  exact (congrFun (ActualNormalCPhaseSplit.lineRestrict_assembleLive source wf site full kind shape
    _ phase) line).trans (bottomToLine_applyB _ _ _)

/-- An empty original bottom is on a retained free line other than the
connecting one. -/
theorem empty_not_firstLineB (e : source.incidence.Edge)
    (empty : source.incidence.edgeForm e = .emptyEnd) :
    source.incidence.lineOfEdge e ≠ source.incidence.lineOfEdge (source.incidence.portEdge
      (ActualNormalCPhaseSplit.sitePresentation source wf site full kind shape).bottomFirst) := by
  intro same
  apply firstFreeLine_bottom_ne_emptyEndB source wf site full kind shape
  have lineEq : ActualNormalCIncomingReaders.firstFreeLine source wf site full kind shape =
      (generalCutOutputData source wf (Finset.univ.erase site) true).incidence.lineOfEdge
        (freeEmptyImageB source wf (Finset.univ.erase site) e empty) :=
    (ActualNormalCSourceReadback.freeLineEmbedding source wf site full kind shape).injective
      ((ActualNormalCIncomingReaders.firstFreeLine_read source wf site full kind shape).trans
        (same.symm.trans (outputOldLine_freeEmptyImageB source wf (Finset.univ.erase site) e
          empty).symm))
  rw [lineEq, bottomEndOf_lineOfEdge_freeEmptyImageB]
  exact freeEmptyImageB_emptyEnd source wf (Finset.univ.erase site) e empty

/-- The first-C earlier history reads its stored output only through the
anchor. -/
theorem firstHistory_snd_congrB
    (bottom bottom' : Definition73BottomEndPhaseConfiguration d
      (generalCutOutputData source wf (Finset.univ.erase site) true).incidence)
    (phase : PhasePoint d) (output : ℝ × (PhasePoint d × PhasePoint d))
    (same : ActualTopCChosenPair.bottomAnchor source wf site full kind shape bottom' =
      ActualTopCChosenPair.bottomAnchor source wf site full kind shape bottom) :
    (ActualTopCChosenPair.firstHistory source wf site full kind shape bottom' phase output).2 =
      (ActualTopCChosenPair.firstHistory source wf site full kind shape bottom phase output).2 := by
  change Fin.snoc (α := fun _ => Definition73LocalPhaseTimeOutput d)
      (fun index : Fin 0 => Fin.elim0 index)
      ((ActualTopCChosenPair.bottomAnchor source wf site full kind shape bottom', phase), output.1) =
    Fin.snoc (α := fun _ => Definition73LocalPhaseTimeOutput d)
      (fun index : Fin 0 => Fin.elim0 index)
      ((ActualTopCChosenPair.bottomAnchor source wf site full kind shape bottom, phase), output.1)
  rw [same]

/-- The site output of the first-C restoration is the stored first output. -/
theorem restoreRaw_site_outputB (earlier : Definition73GrowingHistoryPrefix d source.incidence 1)
    (raw : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source wf (Finset.univ.erase site) true).incidence) :
    (presentations site).kernelOutputCoordinates
        (ActualTopCFreeRawSource.restoreRaw source wf site schedule first presentations earlier raw) =
      earlier.2 0 := by
  have read := congrArg (fun history : Definition73GrowingHistoryPrefix d source.incidence 1 =>
      history.2 0)
    (ActualTopCPostFirstLive.restoreRaw_firstPrefix source wf site schedule first presentations
      earlier raw)
  change (presentations (schedule.atomAt
      (ActualTopCChosenPair.firstIndex source site schedule))).kernelOutputCoordinates
        (ActualTopCFreeRawSource.restoreRaw source wf site schedule first presentations earlier raw) =
    earlier.2 0 at read
  rw [ActualTopCChosenPair.firstIndex_atom source site schedule first] at read
  exact read

/-- **The restoration of a selected FIRST C node copies the empty ends.** -/
theorem normalCTopRestore_of_emptyPairB (epsilon : ℝ)
    {g : Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData source wf (Finset.univ.erase site) true).incidence →
      Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData source wf (Finset.univ.erase site) true).incidence}
    {h : Definition73AllEdgeRealAssociatedVariables d source.incidence →
      Definition73AllEdgeRealAssociatedVariables d source.incidence}
    (pair : EmptyPairB source wf (Finset.univ.erase site) g h)
    (s : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source wf (Finset.univ.erase site) true).incidence)
    (theta : ActualNormalThreeAngularChart.AngularVariables d) :
    ActualTopCSourceAngular.restore source wf site full kind shape schedule first presentations
        epsilon (g s) theta =
      h (ActualTopCSourceAngular.restore source wf site full kind shape schedule first presentations
        epsilon s theta) := by
  let earlierOf : Definition73BottomEndPhaseConfiguration d
      (generalCutOutputData source wf (Finset.univ.erase site) true).incidence →
      PhasePoint d → Definition73GrowingHistoryPrefix d source.incidence 1 := fun bottom anchor =>
    ActualTopCChosenPair.firstHistory source wf site full kind shape bottom
      (ActualTopCAngularVariables.partner epsilon anchor theta)
      (theta.1, definition73SerialOutput .C epsilon
        (theta.1, (anchor, ActualTopCAngularVariables.partner epsilon anchor theta)))
  have unfoldY : ∀ u, ActualTopCSourceAngular.restore source wf site full kind shape schedule first
      presentations epsilon u theta =
      ActualTopCFreeRawSource.restoreRaw source wf site schedule first presentations
        (earlierOf (definition73BottomEndPhaseRestriction u.1)
          (ActualTopCSourceAngular.rawAnchor source wf site full kind shape u)) u := fun _ => rfl
  have anchorSame := topRawAnchor_of_emptyPairB source wf site full kind shape pair s
  rw [unfoldY, unfoldY, anchorSame]
  set a := ActualTopCSourceAngular.rawAnchor source wf site full kind shape s
  have bottomRead : ∀ (earlier : Definition73GrowingHistoryPrefix d source.incidence 1)
      (raw : Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData source wf (Finset.univ.erase site) true).incidence)
      (b : source.incidence.BottomEnd),
      (ActualTopCFreeRawSource.restoreRaw source wf site schedule first presentations earlier
        raw).1 b.1 = earlier.1 b := fun earlier raw b =>
    congrFun (ActualTopCFreeHistoryReadback.restoreRaw_bottom source wf site schedule first
      presentations earlier raw) b
  have copy : ∀ (e : source.incidence.Edge) (empty : source.incidence.edgeForm e = .emptyEnd),
      (ActualTopCFreeRawSource.restoreRaw source wf site schedule first presentations
        (earlierOf (definition73BottomEndPhaseRestriction s.1) a) s).1 e =
        s.1 (freeEmptyImageB source wf (Finset.univ.erase site) e empty) := by
    intro e empty
    refine (bottomRead _ s ⟨e, source.incidence.isBottomEnd_of_emptyEnd empty⟩).trans ?_
    refine (firstHistory_bottom_retainedB source wf site full kind shape _ _ _
      ⟨e, source.incidence.isBottomEnd_of_emptyEnd empty⟩
      ((generalCutOutputData source wf (Finset.univ.erase site) true).incidence.lineOfEdge
        (freeEmptyImageB source wf (Finset.univ.erase site) e empty))
      (outputOldLine_freeEmptyImageB source wf (Finset.univ.erase site) e empty)
      (empty_not_firstLineB source wf site full kind shape e empty)).trans ?_
    change s.1 ((generalCutOutputData_wellFormed source wf (Finset.univ.erase site)
      true).linePathWellFormed.lineEnds.bottomEndOf
        ((generalCutOutputData source wf (Finset.univ.erase site) true).incidence.lineOfEdge
          (freeEmptyImageB source wf (Finset.univ.erase site) e empty))).1 = _
    rw [bottomEndOf_lineOfEdge_freeEmptyImageB]
  apply (definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed presentations
    (d := d)).injective
  refine Prod.ext (funext fun b => ?_) ?_
  · change (ActualTopCFreeRawSource.restoreRaw source wf site schedule first presentations
        (earlierOf (definition73BottomEndPhaseRestriction (g s).1) a) (g s)).1 b.1 =
      (h (ActualTopCFreeRawSource.restoreRaw source wf site schedule first presentations
        (earlierOf (definition73BottomEndPhaseRestriction s.1) a) s)).1 b.1
    rw [bottomRead]
    by_cases empty : source.incidence.edgeForm b.1 = .emptyEnd
    · rw [pair.matched s _ copy b.1 empty]
      refine (firstHistory_bottom_retainedB source wf site full kind shape _ _ _ b
        ((generalCutOutputData source wf (Finset.univ.erase site) true).incidence.lineOfEdge
          (freeEmptyImageB source wf (Finset.univ.erase site) b.1 empty))
        (outputOldLine_freeEmptyImageB source wf (Finset.univ.erase site) b.1 empty)
        (empty_not_firstLineB source wf site full kind shape b.1 empty)).trans ?_
      change (g s).1 ((generalCutOutputData_wellFormed source wf (Finset.univ.erase site)
        true).linePathWellFormed.lineEnds.bottomEndOf
          ((generalCutOutputData source wf (Finset.univ.erase site) true).incidence.lineOfEdge
            (freeEmptyImageB source wf (Finset.univ.erase site) b.1 empty))).1 = _
      rw [bottomEndOf_lineOfEdge_freeEmptyImageB]
    · rw [(pair.right _).1 _ empty, bottomRead]
      by_cases onFirst : source.incidence.lineOfEdge b.1 = source.incidence.lineOfEdge
          (source.incidence.portEdge
            (ActualNormalCPhaseSplit.sitePresentation source wf site full kind shape).bottomFirst)
      · rw [firstHistory_bottomB, firstHistory_bottomB, onFirst,
          Function.update_of_ne (firstLine_ne_secondLineB source wf site full kind shape),
          Function.update_self, Function.update_of_ne
            (firstLine_ne_secondLineB source wf site full kind shape), Function.update_self]
      · rcases line_casesB source wf site full kind shape (source.incidence.lineOfEdge b.1) with
          ⟨line, hline⟩ | missing
        · rw [firstHistory_bottom_retainedB source wf site full kind shape _ _ _ b line hline onFirst,
            firstHistory_bottom_retainedB source wf site full kind shape _ _ _ b line hline onFirst]
          exact (pair.left s).1 _
            (free_bottom_nonempty_of_lineB source wf (Finset.univ.erase site) b.1 empty line hline)
        · rw [ActualNormalCPhaseSplit.missingLine_eq_bottomSecond] at missing
          rw [firstHistory_bottomB, firstHistory_bottomB, missing, Function.update_self,
            Function.update_self]
  · funext atom
    change (presentations atom).kernelOutputCoordinates
        (ActualTopCFreeRawSource.restoreRaw source wf site schedule first presentations
          (earlierOf (definition73BottomEndPhaseRestriction (g s).1) a) (g s)) =
      (presentations atom).kernelOutputCoordinates
        (h (ActualTopCFreeRawSource.restoreRaw source wf site schedule first presentations
          (earlierOf (definition73BottomEndPhaseRestriction s.1) a) s))
    rw [kernelOutputCoordinates_of_onlyEmptyB wf.linePathWellFormed _ pair.right]
    by_cases atSite : atom = site
    · rw [atSite, restoreRaw_site_outputB source wf site schedule first presentations,
        restoreRaw_site_outputB source wf site schedule first presentations]
      exact congrFun (firstHistory_snd_congrB source wf site full kind shape _ _ _ _ anchorSame) 0
    · have member : decide (atom ∈ Finset.univ.erase site) = true :=
        decide_eq_true (Finset.mem_erase.mpr ⟨atSite, Finset.mem_univ _⟩)
      have atomEq : (generalCutOutputAtomEquiv source wf (Finset.univ.erase site) true
          ((generalCutOutputAtomEquiv source wf (Finset.univ.erase site) true).symm
            ⟨atom, member⟩)).val = atom := by
        rw [Equiv.apply_symm_apply]
      rw [← atomEq, ActualTopCFreeHistoryReadback.restoreRaw_retainedOutput,
        ActualTopCFreeHistoryReadback.restoreRaw_retainedOutput]
      exact kernelOutputCoordinates_of_onlyEmptyB
        (generalCutOutputData_wellFormed source wf (Finset.univ.erase site) true).linePathWellFormed
        _ pair.left s

end TopC

section CStepRestore

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)
  (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
  (shape : (generalCutOutputData source wf (Finset.univ.erase site) false).incidence.PieceIsThree
    Finset.univ Finset.univ) {d : ℕ}

/-- **The restoration of a selected normal C node copies the empty ends**,
both geometries. No anchor hypothesis is needed: the connecting free line is
proved not to be an empty line. -/
theorem normalCStepRestore_of_emptyPairB (geometry : ActualMixedNormalAngularPrefix.CGeometry source site)
    (epsilon : ℝ)
    {g : Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData source wf (Finset.univ.erase site) true).incidence →
      Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData source wf (Finset.univ.erase site) true).incidence}
    {h : Definition73AllEdgeRealAssociatedVariables d source.incidence →
      Definition73AllEdgeRealAssociatedVariables d source.incidence}
    (pair : EmptyPairB source wf (Finset.univ.erase site) g h)
    (s : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source wf (Finset.univ.erase site) true).incidence)
    (theta : ActualNormalThreeAngularChart.AngularVariables d) :
    ActualNormalCStepAngular.restore source wf site full kind shape geometry epsilon (g s) theta =
      h (ActualNormalCStepAngular.restore source wf site full kind shape geometry epsilon s theta) := by
  cases geometry with
  | inl first =>
      exact normalCTopRestore_of_emptyPairB source wf site full kind shape first.val first.property
        _ epsilon pair s theta
  | inr last =>
      exact normalCBottomRestore_of_emptyPairB source wf site full kind shape last.val last.property
        _ epsilon pair s theta.1 theta.2.1 theta.2.2

end CStepRestore

end

end Boltzmann.Estimates.Section92ActualEmptyEndStepEquivarianceB

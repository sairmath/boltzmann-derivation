module

public import Boltzmann.Molecule.Section14OriginalTreeActiveInputs
public import Boltzmann.Molecule.Section14OriginalTreeFreeAngular

/-!
# Section 14: finite-product split of the actual active free-top integral

The ordinary finite free-input volume is separated at the last actual
schedule index. The inner law remains the existing backwardPrefixKernel
at each supplied full live tuple, with the same complete joint test.
No independence, probability mass, time restriction or source law is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

open Classical MeasureTheory ProbabilityTheory BackwardPrefixJoint
open scoped ENNReal

noncomputable section

private theorem lintegral_fin_snoc {X : Type*} [MeasureSpace X]
    [SigmaFinite (volume : Measure X)] (count : ℕ)
    (F : (Fin (count + 1) → X) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ values, F values) = ∫⁻ earlier : Fin count → X, ∫⁻ phase : X, F (Fin.snoc earlier phase) := by
  let chart := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (count + 1) => X) (Fin.last count)
  have preserving := (volume_preserving_piFinSuccAbove
    (fun _ : Fin (count + 1) => X) (Fin.last count)).symm
  have packed : Measurable (fun pair : X × (Fin count → X) => F (chart.symm pair)) :=
    hF.comp chart.symm.measurable
  calc
    _ = ∫⁻ pair : X × (Fin count → X), F (chart.symm pair) := (preserving.lintegral_comp hF).symm
    _ = ∫⁻ earlier : Fin count → X, ∫⁻ phase : X, F (chart.symm (phase, earlier)) :=
      lintegral_prod_symm _ packed.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro earlier
      apply lintegral_congr
      intro phase
      congr 1
      change @Fin.insertNth count (fun _ => X) (Fin.last count) phase earlier =
        (Fin.snoc earlier phase : Fin (count + 1) → X)
      exact Fin.insertNth_last' phase earlier

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)
  (allDescendants : M.data.incidence.descendantsOf
    (M.section14RootAtom uniqueRoot connected hasAtom) = Finset.univ)
  (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
  (schedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)

/-- Exact finite-product separation of the final active free phase, with
the actual full backward prefix law and every history coordinate retained. -/
theorem section14_lintegral_originalTree_active_succ {d : ℕ}
    (presentations : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (index : Fin M.data.incidence.atomCount)
    (base : Definition73LinePhaseConfiguration d M.data.incidence)
    {Q : Definition73LinePhaseConfiguration d (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence ×
      Definition73GrowingHistoryPrefix d (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence (index.val + 1) → ℝ≥0∞}
    (hQ : Measurable Q) :
    let B := M.section14RootBoundary uniqueRoot connected hasAtom
    let law := backwardPrefixKernel schedule B.wellFormed.linePathWellFormed presentations epsilon (index.val + 1)
      (Nat.succ_le_of_lt index.isLt)
    (∫⁻ values : Fin (index.val + 1) → PhasePoint d,
      let top := M.section14OriginalTreeActiveTop uniqueRoot connected hasAtom allDescendants rhoZero schedule
        (index.val + 1) (Nat.succ_le_of_lt index.isLt) base values
      ∫⁻ history, Q (top, history) ∂law top) =
      ∫⁻ earlier : Fin index.val → PhasePoint d, ∫⁻ phase : PhasePoint d,
        let top := Function.update
          (M.section14OriginalTreeActiveTop uniqueRoot connected hasAtom allDescendants rhoZero schedule
            index.val (Nat.le_of_lt index.isLt) base earlier)
          (M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule index) phase
        ∫⁻ history, Q (top, history) ∂law top := by
  let B := M.section14RootBoundary uniqueRoot connected hasAtom
  let law := backwardPrefixKernel (d := d) schedule B.wellFormed.linePathWellFormed presentations epsilon
    (index.val + 1) (Nat.succ_le_of_lt index.isLt)
  letI : IsSFiniteKernel law := isSFiniteKernel_backwardPrefixKernel schedule B.wellFormed.linePathWellFormed
    presentations epsilon (index.val + 1) (Nat.succ_le_of_lt index.isLt)
  let H : Definition73LinePhaseConfiguration d B.data.incidence → ℝ≥0∞ :=
    fun top => ∫⁻ history, Q (top, history) ∂law top
  have hH : Measurable H := hQ.lintegral_kernel_prod_right' (κ := law)
  let top := M.section14OriginalTreeActiveTop uniqueRoot connected hasAtom allDescendants rhoZero schedule
    (index.val + 1) (Nat.succ_le_of_lt index.isLt) base
  have htop : Measurable top :=
    (M.measurable_section14OriginalTreeActiveTop uniqueRoot connected hasAtom allDescendants rhoZero schedule
      (index.val + 1) (Nat.succ_le_of_lt index.isLt)).comp (measurable_const.prodMk measurable_id)
  have split := lintegral_fin_snoc index.val (H ∘ top) (hH.comp htop)
  refine split.trans ?_
  apply lintegral_congr
  intro earlier
  apply lintegral_congr
  intro phase
  have successor := M.section14OriginalTreeActiveTop_succ uniqueRoot connected hasAtom allDescendants rhoZero schedule
    index.val (Nat.succ_le_of_lt index.isLt) base (Fin.snoc earlier phase)
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at successor
  exact congrArg H successor

end

end Boltzmann.Molecule.LabeledMolecule

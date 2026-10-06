module

public import Boltzmann.Estimates.ActualEndDyadicSupremum
public import Boltzmann.Molecule.ActualTerminalEmptyBudget
public import Boltzmann.Molecule.ActualODeletionPrefix
public import Boltzmann.Molecule.MixedFixedRootCompositionReorderStatement
public import Boltzmann.HardSphere.ExactDefinition320RawCarrierBounds

/-!
# Pay the original end Gaussian on the actual prefix and co-spine

The original nonempty ends inject into their original ports. Original empty
ends survive the supplied O-deletion prefix injectively, and the existing
actual terminal theorem assigns them to unselected terminals of the SAME
co-spine. Thus original ends are at most four original atoms plus these
unselected terminals, including the atom-free case.

The dyadic sum and the radius polynomial retain the SAME original end
indices and continuation J. Fixed positive gamma leaves gamma/32 Gaussian;
its finite constants cost C^m |log epsilon|^z, with a threshold chosen before
all sources, prefixes, trees, counts and physical times. This is the end
payment in (9.80)--(9.81), not a proof of the remaining canonical J estimate,
the actual joint logarithmic budget, or the full-word integral rate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92OriginalEndGaussianPayment

open Classical MeasureTheory Boltzmann.Molecule
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualEndDyadicSupremum MixedFixedRootComposition
open scoped ENNReal BigOperators

noncomputable section

/-- Nonempty ORIGINAL ends use distinct original ports; empty ends are kept. -/
theorem original_endEdges_card_le_four_atoms_add_empty
    (data : MoleculeData) (wf : data.WellFormed) :
    data.incidence.endEdges.card ≤
      4 * data.incidence.atomCount + data.incidence.emptyEndEdges.card := by
  let M := data.incidence
  have ports (edge : M.Edge) (member : edge ∈ M.nonemptyEndEdges) :
      (M.portsOfEdge edge).Nonempty := by
    rcases (M.mem_nonemptyEndEdges edge).mp member with free | fixed
    · apply Finset.card_pos.mp
      rw [wf.linePathWellFormed.nonemptyEndArity edge .free free]
      exact Nat.one_pos
    · apply Finset.card_pos.mp
      rw [wf.linePathWellFormed.nonemptyEndArity edge .fixed fixed]
      exact Nat.one_pos
  have included : M.nonemptyEndEdges ⊆ M.portFinset.image M.portEdge := by
    intro edge member
    obtain ⟨port, inside⟩ := ports edge member
    exact Finset.mem_image.mpr ⟨port, Finset.mem_univ _,
      (M.mem_portsOfEdge edge port).mp inside⟩
  have nonemptyCount : M.nonemptyEndEdges.card ≤ M.portCount := by
    exact (Finset.card_le_card included).trans
      ((Finset.card_image_le).trans_eq (M.card_portFinset))
  have portCount := M.portCount_eq_four_mul_atomCount
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts
  calc
    M.endEdges.card ≤ M.nonemptyEndEdges.card + M.emptyEndEdges.card :=
      Finset.card_union_le _ _
    _ ≤ 4 * M.atomCount + M.emptyEndEdges.card := by
      rw [← portCount]
      exact Nat.add_le_add_right nonemptyCount _

private theorem empty_not_removed {source target : MoleculeData}
    (deletion : ODeletion source target) (edge : source.incidence.Edge)
    (empty : source.incidence.edgeForm edge = .emptyEnd) :
    edge ∉ deletion.site.removedEdges := by
  intro removed
  rcases (deletion.site.mem_removedEdges_iff edge).mp removed with
    firstLower | firstUpper | secondLower | secondUpper
  · exact deletion.firstReplacementForm.first_ne_emptyEnd (firstLower ▸ empty)
  · exact deletion.firstReplacementForm.second_ne_emptyEnd (firstUpper ▸ empty)
  · exact deletion.secondReplacementForm.first_ne_emptyEnd (secondLower ▸ empty)
  · exact deletion.secondReplacementForm.second_ne_emptyEnd (secondUpper ▸ empty)

private theorem one_step_empty_card_le {source target : MoleculeData}
    (deletion : ODeletion source target) :
    source.incidence.emptyEndEdges.card ≤ target.incidence.emptyEndEdges.card := by
  apply Finset.card_le_card_of_injOn deletion.edgeMap
  · intro edge member
    have empty := (source.incidence.mem_emptyEndEdges edge).mp member
    exact (target.incidence.mem_emptyEndEdges _).mpr
      ((deletion.survivingEdgeForm_map ⟨edge, empty_not_removed deletion edge empty⟩).trans empty)
  · intro first firstMember second secondMember same
    let firstRetained : RetainedODeletionEdge deletion.site :=
      ⟨first, empty_not_removed deletion first
        ((source.incidence.mem_emptyEndEdges first).mp firstMember)⟩
    let secondRetained : RetainedODeletionEdge deletion.site :=
      ⟨second, empty_not_removed deletion second
        ((source.incidence.mem_emptyEndEdges second).mp secondMember)⟩
    have sameSurviving : deletion.survivingEdgeEquiv firstRetained =
        deletion.survivingEdgeEquiv secondRetained := by
      apply Subtype.ext
      rw [deletion.survivingEdgeEquiv_coe, deletion.survivingEdgeEquiv_coe]
      exact same
    exact congrArg Subtype.val (deletion.survivingEdgeEquiv.injective sameSurviving)

/-- The supplied actual deletion prefix preserves every original empty end
injectively. Deletion can create additional empty ends, so only ≤ is asserted. -/
theorem prefix_original_empty_card_le_target {source target : MoleculeData}
    (trace : ODeletionPrefix source target) :
    source.incidence.emptyEndEdges.card ≤ target.incidence.emptyEndEdges.card := by
  induction trace with
  | done _ _ => exact le_refl _
  | step first rest ih => exact (one_step_empty_card_le first).trans ih

/-- Original empty ends are counted by the literal unselected terminals of
the supplied actual co-spine, through the SAME deletion prefix and tree. -/
theorem original_empty_card_le_unselected {source target : MoleculeData}
    (trace : ODeletionPrefix source target)
    (tree : CutTree target trace.target_wellFormed) (spine : CoSpine tree) :
    source.incidence.emptyEndEdges.card ≤
      ((Finset.univ : Finset (TerminalComponent tree)) \
        Reorder.selectedTerminalComponents spine).card := by
  apply (prefix_original_empty_card_le_target trace).trans
  apply ActualTerminalEmptyBudget.original_emptyEndEdges_card_le_unselected_terminals tree
    (Reorder.selectedTerminalComponents spine)
  intro terminal member
  obtain ⟨atom, _whole, _degree⟩ :=
    Reorder.selectedTerminalComponents_pieceIsThree spine terminal member
  have positive : 0 < (terminalData tree terminal).incidence.atomFinset.card :=
    Finset.card_pos.mpr ⟨atom, Finset.mem_univ _⟩
  rwa [(terminalData tree terminal).incidence.card_atomFinset] at positive

private def radiusMoment (gamma : ℝ) (d : ℕ) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(gamma / 32) * ((2 : ℝ) ^ n) ^ 2)) *
    ENNReal.ofReal (((2 : ℝ) ^ n) ^ d)

private theorem radiusMoment_ne_top {gamma : ℝ} (positive : 0 < gamma) (d : ℕ) :
    radiusMoment gamma d ≠ ⊤ := by
  simpa only [radiusMoment, one_mul, add_zero] using
    Boltzmann.Kinetic.tsum_dyadicGaussian_mul_affine_pow_ne_top
      (theta := gamma / 32) (a := 1) (b := 0) (by positivity) (by norm_num) (by norm_num) d

private theorem product_radius_payment (M : RawIncidence) (gamma : ℝ) (d : ℕ)
    (indices : ↥M.endEdges → ℕ) :
    (∏ edge : ↥M.endEdges, ENNReal.ofReal
      (Real.exp (-(gamma / 16) * ((2 : ℝ) ^ indices edge) ^ 2))) *
        (∏ edge : ↥M.endEdges, ENNReal.ofReal (((2 : ℝ) ^ indices edge) ^ d)) ≤
    radiusMoment gamma d ^ M.endEdges.card *
      (∏ edge : ↥M.endEdges, ENNReal.ofReal
        (Real.exp (-(gamma / 32) * ((2 : ℝ) ^ indices edge) ^ 2))) := by
  rw [← Finset.prod_mul_distrib]
  have paid (edge : ↥M.endEdges) :
      ENNReal.ofReal (Real.exp (-(gamma / 16) * ((2 : ℝ) ^ indices edge) ^ 2)) *
        ENNReal.ofReal (((2 : ℝ) ^ indices edge) ^ d) ≤
      radiusMoment gamma d * ENNReal.ofReal
        (Real.exp (-(gamma / 32) * ((2 : ℝ) ^ indices edge) ^ 2)) := by
    have split : -(gamma / 16) * ((2 : ℝ) ^ indices edge) ^ 2 =
        -(gamma / 32) * ((2 : ℝ) ^ indices edge) ^ 2 +
          -(gamma / 32) * ((2 : ℝ) ^ indices edge) ^ 2 := by ring
    rw [split, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    have term := ENNReal.le_tsum (f := fun n : ℕ =>
      ENNReal.ofReal (Real.exp (-(gamma / 32) * ((2 : ℝ) ^ n) ^ 2)) *
        ENNReal.ofReal (((2 : ℝ) ^ n) ^ d)) (indices edge)
    change _ ≤ radiusMoment gamma d at term
    calc
      _ = (ENNReal.ofReal (Real.exp (-(gamma / 32) * ((2 : ℝ) ^ indices edge) ^ 2)) *
        ENNReal.ofReal (((2 : ℝ) ^ indices edge) ^ d)) *
          ENNReal.ofReal (Real.exp (-(gamma / 32) * ((2 : ℝ) ^ indices edge) ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_left term _
  have combined := Finset.prod_le_prod' (s := Finset.univ) (fun edge _ => paid edge)
  simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_coe] using combined

/-- One fixed end constant pays the SAME all-end dyadic sum and radius
polynomial, retaining gamma/32 Gaussian with the SAME complete continuation.
The threshold is uniform in all actual sources, traces, co-spines and times. -/
theorem exists_original_end_gaussian_payment (d : ℕ) (gamma : ℝ) (positive : 0 < gamma) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 < 1 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon0 →
      ∀ {source target : MoleculeData} (trace : ODeletionPrefix source target)
        (tree : CutTree target trace.target_wellFormed) (spine : CoSpine tree),
      ∀ J : (↥source.incidence.endEdges → ℕ) → ℝ≥0∞,
        (∑' indices : ↥source.incidence.endEdges → ℕ,
          (∏ edge : ↥source.incidence.endEdges, ENNReal.ofReal
            (Real.exp (-(gamma / 8) * ((2 : ℝ) ^ indices edge) ^ 2))) *
          (∏ edge : ↥source.incidence.endEdges, ENNReal.ofReal
            (((2 : ℝ) ^ indices edge) ^ d)) * J indices) ≤
        ENNReal.ofReal (C ^ source.incidence.atomCount * |Real.log epsilon| ^
          ((Finset.univ : Finset (TerminalComponent tree)) \
            Reorder.selectedTerminalComponents spine).card) *
        ⨆ indices : ↥source.incidence.endEdges → ℕ,
          (∏ edge : ↥source.incidence.endEdges, ENNReal.ofReal
            (Real.exp (-(gamma / 32) * ((2 : ℝ) ^ indices edge) ^ 2))) * J indices := by
  let G0 := max 1 (dyadicGaussianConstant gamma).toReal
  let G1 := max 1 (radiusMoment gamma d).toReal
  let G := G0 * G1
  have one0 : 1 ≤ G0 := le_max_left _ _
  have one1 : 1 ≤ G1 := le_max_left _ _
  have oneG : 1 ≤ G := by dsimp only [G]; nlinarith
  have Gnonnegative : 0 ≤ G := zero_le_one.trans oneG
  have zero0 := dyadicGaussianConstant_ne_top positive
  have zero1 := radiusMoment_ne_top positive d
  have constant0 : dyadicGaussianConstant gamma ≤ ENNReal.ofReal G0 := by
    rw [← ENNReal.ofReal_toReal zero0]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have constant1 : radiusMoment gamma d ≤ ENNReal.ofReal G1 := by
    rw [← ENNReal.ofReal_toReal zero1]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  refine ⟨G ^ 4, one_le_pow₀ oneG, Real.exp (-max 2 G), Real.exp_pos _, ?_, ?_⟩
  · apply Real.exp_lt_one_iff.mpr
    have lower : (2 : ℝ) ≤ max 2 G := le_max_left _ _
    linarith
  intro epsilon epsilonPositive small source target trace tree spine J
  let M := source.incidence
  let z := ((Finset.univ : Finset (TerminalComponent tree)) \
    Reorder.selectedTerminalComponents spine).card
  let half16 := fun indices : ↥M.endEdges → ℕ =>
    ∏ edge : ↥M.endEdges, ENNReal.ofReal
      (Real.exp (-(gamma / 16) * ((2 : ℝ) ^ indices edge) ^ 2))
  let half32 := fun indices : ↥M.endEdges → ℕ =>
    ∏ edge : ↥M.endEdges, ENNReal.ofReal
      (Real.exp (-(gamma / 32) * ((2 : ℝ) ^ indices edge) ^ 2))
  let polynomial := fun indices : ↥M.endEdges → ℕ =>
    ∏ edge : ↥M.endEdges, ENNReal.ofReal (((2 : ℝ) ^ indices edge) ^ d)
  have dyadic := allEnd_tsum_product_gaussian_mul_le_pow_mul_iSup M gamma
    (fun indices => polynomial indices * J indices)
  have inside : (⨆ indices, half16 indices * (polynomial indices * J indices)) ≤
      ENNReal.ofReal G1 ^ M.endEdges.card * ⨆ indices, half32 indices * J indices := by
    apply iSup_le
    intro indices
    calc
      _ = (half16 indices * polynomial indices) * J indices := by ring
      _ ≤ (radiusMoment gamma d ^ M.endEdges.card * half32 indices) * J indices :=
        mul_le_mul_left (product_radius_payment M gamma d indices) _
      _ ≤ (ENNReal.ofReal G1 ^ M.endEdges.card * half32 indices) * J indices :=
        mul_le_mul_left (mul_le_mul_left (pow_le_pow_left' constant1 _) _) _
      _ = ENNReal.ofReal G1 ^ M.endEdges.card * (half32 indices * J indices) := by ring
      _ ≤ _ := mul_le_mul_right (le_iSup (fun indices => half32 indices * J indices) indices) _
  have logSmall := Real.log_le_log epsilonPositive small
  rw [Real.log_exp] at logSmall
  have Glog : G ≤ |Real.log epsilon| := by
    have lower : G ≤ max 2 G := le_max_right _ _
    exact (show G ≤ -Real.log epsilon by linarith).trans (neg_le_abs _)
  have emptyCount := original_empty_card_le_unselected trace tree spine
  have endCount := original_endEdges_card_le_four_atoms_add_empty source trace.source_wellFormed
  have numeric : G ^ M.endEdges.card ≤
      (G ^ 4) ^ M.atomCount * |Real.log epsilon| ^ z := by
    calc
      _ ≤ G ^ (4 * M.atomCount + M.emptyEndEdges.card) :=
        pow_le_pow_right₀ oneG endCount
      _ = (G ^ 4) ^ M.atomCount * G ^ M.emptyEndEdges.card := by
        rw [pow_add, pow_mul]
      _ ≤ (G ^ 4) ^ M.atomCount * |Real.log epsilon| ^ M.emptyEndEdges.card :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Gnonnegative Glog _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (oneG.trans Glog) emptyCount) (by positivity)
  calc
    _ = ∑' indices : ↥M.endEdges → ℕ,
        (∏ edge : ↥M.endEdges, ENNReal.ofReal
          (Real.exp (-(gamma / 8) * ((2 : ℝ) ^ indices edge) ^ 2))) *
            (polynomial indices * J indices) := by
      apply tsum_congr
      intro indices
      exact mul_assoc _ _ _
    _ ≤ dyadicGaussianConstant gamma ^ M.endEdges.card *
        ⨆ indices, half16 indices * (polynomial indices * J indices) := dyadic
    _ ≤ ENNReal.ofReal G0 ^ M.endEdges.card *
        (ENNReal.ofReal G1 ^ M.endEdges.card * ⨆ indices, half32 indices * J indices) :=
      mul_le_mul' (pow_le_pow_left' constant0 _) inside
    _ = ENNReal.ofReal (G ^ M.endEdges.card) *
        ⨆ indices, half32 indices * J indices := by
      rw [← mul_assoc, ← mul_pow, ← ENNReal.ofReal_mul (zero_le_one.trans one0),
        ENNReal.ofReal_pow Gnonnegative]
    _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal numeric) _

end

end Boltzmann.Estimates.Section92OriginalEndGaussianPayment

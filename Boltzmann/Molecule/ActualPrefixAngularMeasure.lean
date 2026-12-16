module

public import Boltzmann.Molecule.ActualAttachedPrefixSuccessor
public import Boltzmann.Molecule.ActualPrefixFreshness

/-!
# The actual successor angular tuple is the old tuple times one new tuple

This is the scalar-one measure reindexing required by the finite native
integral successor. Only the actual take-m angular variables and its next
tuple are integrated. No unused angular mass and no outside normal choice
is introduced. The base radius remains plain volume; all Jacobians belong
to the actual reconstruction weight.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualPrefixAngularMeasure

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualOrderedComplementZero
open ActualFinitePrefixIntegral ActualAttachedPrefixSuccessor ActualPrefixFreshness
open scoped ENNReal

noncomputable section

attribute [local instance] Classical.propDecidable

variable {data : MoleculeData} {wf : data.WellFormed}

/-- The actual next index, together with the previous attached indices,
exhausts the new attached carrier exactly once. -/
def prefixOptionEquiv (tree : CutTree data wf)
    (active : Finset (TerminalComponent tree)) (m : ℕ)
    (hasNext : m < (selectedExecutionOrder tree active).length) :
    Option (PrefixIndex tree active m) ≃ PrefixIndex tree active (m + 1) where
  toFun value := match value with
    | none => nextPrefixIndex tree active m hasNext
    | some i => prefixIndexInclusion tree active m i
  invFun i := if previous : i.val ∈ (selectedExecutionOrder tree active).take m
    then some ⟨i.val, previous⟩ else none
  left_inv value := by
    cases value with
    | none =>
        have fresh : (selectedExecutionOrder tree active)[m]'hasNext ∉
            (selectedExecutionOrder tree active).take m := by
          intro member
          exact (actualPrefix_next_fresh_and_earlier tree active m hasNext).1
            (List.mem_toFinset.mpr member)
        simp only [nextPrefixIndex, dite_eq_right fresh]
    | some i => simp only [prefixIndexInclusion, dite_eq_left i.property]
  right_inv i := by
    dsimp only
    split_ifs with previous
    · rfl
    · apply Subtype.ext
      have member : i.val ∈ (selectedExecutionOrder tree active).take m ++
          [(selectedExecutionOrder tree active)[m]'hasNext] :=
        Eq.mp (congrArg (fun indices : List ↥active => i.val ∈ indices)
          (List.take_succ_eq_append_getElem hasNext)) i.property
      have equal : i.val = (selectedExecutionOrder tree active)[m]'hasNext :=
        List.mem_singleton.mp ((List.mem_append.mp member).resolve_left previous)
      exact equal.symm

/-- A literal measurable parameter equivalence, with old angular tuple
first and the one new angular tuple second. -/
def prefixAngularEquiv (tree : CutTree data wf)
    (active : Finset (TerminalComponent tree)) (m : ℕ)
    (hasNext : m < (selectedExecutionOrder tree active).length) (d : ℕ) :
    ((PrefixIndex tree active m → Angular d) × Angular d) ≃ᵐ
      (PrefixIndex tree active (m + 1) → Angular d) :=
  (MeasurableEquiv.piOptionEquivProd
    (fun _ : Option (PrefixIndex tree active m) => Angular d)).symm.trans
      (MeasurableEquiv.piCongrLeft
        (fun _ : PrefixIndex tree active (m + 1) => Angular d)
        (prefixOptionEquiv tree active m hasNext))

theorem prefixAngularEquiv_previous (tree : CutTree data wf)
    (active : Finset (TerminalComponent tree)) (m : ℕ)
    (hasNext : m < (selectedExecutionOrder tree active).length) (d : ℕ)
    (theta : PrefixIndex tree active m → Angular d) (next : Angular d)
    (i : PrefixIndex tree active m) :
    prefixAngularEquiv tree active m hasNext d (theta, next)
      (prefixIndexInclusion tree active m i) = theta i := by
  change (MeasurableEquiv.piCongrLeft
    (fun _ : PrefixIndex tree active (m + 1) => Angular d)
    (prefixOptionEquiv tree active m hasNext)
    ((MeasurableEquiv.piOptionEquivProd
      (fun _ : Option (PrefixIndex tree active m) => Angular d)).symm (theta, next)))
      (prefixOptionEquiv tree active m hasNext (some i)) = _
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rfl

theorem prefixAngularEquiv_next (tree : CutTree data wf)
    (active : Finset (TerminalComponent tree)) (m : ℕ)
    (hasNext : m < (selectedExecutionOrder tree active).length) (d : ℕ)
    (theta : PrefixIndex tree active m → Angular d) (next : Angular d) :
    prefixAngularEquiv tree active m hasNext d (theta, next)
      (nextPrefixIndex tree active m hasNext) = next := by
  change (MeasurableEquiv.piCongrLeft
    (fun _ : PrefixIndex tree active (m + 1) => Angular d)
    (prefixOptionEquiv tree active m hasNext)
    ((MeasurableEquiv.piOptionEquivProd
      (fun _ : Option (PrefixIndex tree active m) => Angular d)).symm (theta, next)))
      (prefixOptionEquiv tree active m hasNext none) = _
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rfl

/-- The actual successor product has scalar one, including an empty
old prefix; no normalization or nonempty angular-space premise is used. -/
theorem measurePreserving_prefixAngularEquiv (tree : CutTree data wf)
    (active : Finset (TerminalComponent tree)) (m : ℕ)
    (hasNext : m < (selectedExecutionOrder tree active).length) (d : ℕ) :
    MeasurePreserving (prefixAngularEquiv tree active m hasNext d)
      ((Measure.pi (fun _ : PrefixIndex tree active m => angularBaseMeasure d)).prod
        (angularBaseMeasure d))
      (Measure.pi (fun _ : PrefixIndex tree active (m + 1) => angularBaseMeasure d)) := by
  have optionPreserving : MeasurePreserving
      (MeasurableEquiv.piOptionEquivProd
        (fun _ : Option (PrefixIndex tree active m) => Angular d)).symm
      ((Measure.pi (fun _ : PrefixIndex tree active m => angularBaseMeasure d)).prod
        (angularBaseMeasure d))
      (Measure.pi (fun _ : Option (PrefixIndex tree active m) => angularBaseMeasure d)) :=
    ⟨MeasurableEquiv.measurable _,
      Measure.pi_map_piOptionEquivProd
        (fun _ : Option (PrefixIndex tree active m) => angularBaseMeasure d)⟩
  exact (measurePreserving_piCongrLeft
    (fun _ : PrefixIndex tree active (m + 1) => angularBaseMeasure d)
    (prefixOptionEquiv tree active m hasNext)).comp optionPreserving

/-- The joint integral splits into the actual old angular tuple and its
next tuple. This is the parameter assembly for the C2079 polar consumer. -/
theorem lintegral_prefixAngularEquiv (tree : CutTree data wf)
    (active : Finset (TerminalComponent tree)) (m : ℕ)
    (hasNext : m < (selectedExecutionOrder tree active).length) (d : ℕ)
    (F : (PrefixIndex tree active (m + 1) → Angular d) → ℝ≥0∞)
    (hF : Measurable F) :
    (∫⁻ theta, F theta
      ∂Measure.pi (fun _ : PrefixIndex tree active (m + 1) => angularBaseMeasure d)) =
    ∫⁻ previous, (∫⁻ next,
      F (prefixAngularEquiv tree active m hasNext d (previous, next))
      ∂angularBaseMeasure d)
      ∂Measure.pi (fun _ : PrefixIndex tree active m => angularBaseMeasure d) := by
  rw [(measurePreserving_prefixAngularEquiv tree active m hasNext d).lintegral_map_equiv F]
  exact lintegral_prod _ (hF.comp (prefixAngularEquiv tree active m hasNext d).measurable).aemeasurable

end

end Boltzmann.Molecule.ActualPrefixAngularMeasure

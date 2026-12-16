module

public import Boltzmann.Molecule.Definition73GrowingHistoryRecursion
public import Boltzmann.Molecule.Definition814ConsumedMaskScheduleGrouping

/-!
# Independent reduced prefixes with selected overlap clocks deferred

The carrier is the EXISTING growing history: all original bottom phases
and every visited ordered output pair with its signed clock. At a selected
schedule index the actual causal incoming pair is appended with reference
clock zero. Every unselected step is the EXISTING genuine full step kernel.
No future output is filled, and no original bottom coordinate is replaced.

This independently defined auxiliary law is NOT asserted to be a marginal
of the original source. The selected radial/flux laws have not yet been
restored; in particular their zero mass is not silently normalized. A later
joint clock-block comparison is required before identifying this law with
the original source. Empty selection recovers the actual prefix exactly.

The actual consumed-branch mask supplies a finite SET of schedule indices,
not a multiset of branches. Membership derives original O-kind. Thus an atom
with two consumed branches contributes one deferred clock, not two. All real
radii, natural dimensions and bounded prefix lengths, including zero, remain.
No physical restriction, classwise composition or fixed-end Delta is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ReducedOverlapPrefix

open Classical MeasureTheory ProbabilityTheory ConsumedMaskScheduleGrouping
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily)

/-- The SAME original causal ordered incoming pair, with only its new
clock replaced by a reference zero. No prior history entry is modified. -/
def referenceOutput (index : Fin M.atomCount)
    (earlier : Definition73GrowingHistoryPrefix d M index.val) :
    Definition73LocalPhaseTimeOutput d :=
  (schedule.definition73CausalHistoryIncomingPhasePair hpath presentations index
    (definition73GrowingHistoryPhaseProjection index.val earlier), 0)

theorem measurable_referenceOutput (index : Fin M.atomCount) :
    Measurable (referenceOutput (d := d) schedule hpath presentations index) :=
  ((schedule.measurable_definition73CausalHistoryIncomingPhasePair
    hpath presentations index).comp
      (measurable_definition73GrowingHistoryPhaseProjection index.val)).prodMk measurable_const

private theorem measurable_referenceAppend (index : Fin M.atomCount) :
    Measurable (fun earlier : Definition73GrowingHistoryPrefix d M index.val =>
      definition73GrowingHistoryAppend index.val
        (earlier, referenceOutput schedule hpath presentations index earlier)) :=
  (measurable_definition73GrowingHistoryAppend index.val).comp
    (measurable_id.prodMk (measurable_referenceOutput schedule hpath presentations index))

/-- A measurable local-output kernel on the full current history. Selected
indices defer their clock law; all other local laws are unchanged. -/
def reducedLocalKernel (selected : Finset (Fin M.atomCount))
    (index : Fin M.atomCount) (epsilon : ℝ) :
    Kernel (Definition73GrowingHistoryPrefix d M index.val)
      (Definition73LocalPhaseTimeOutput d) :=
  if index ∈ selected then
    Kernel.deterministic (referenceOutput schedule hpath presentations index)
      (measurable_referenceOutput schedule hpath presentations index)
  else schedule.definition73GrowingHistoryLocalKernel hpath presentations index epsilon

theorem reducedLocalKernel_of_mem (selected : Finset (Fin M.atomCount))
    (index : Fin M.atomCount) (epsilon : ℝ) (member : index ∈ selected) :
    reducedLocalKernel (d := d) schedule hpath presentations selected index epsilon =
      Kernel.deterministic (referenceOutput schedule hpath presentations index)
        (measurable_referenceOutput schedule hpath presentations index) := by
  simp only [reducedLocalKernel, ite_eq_left member]

theorem reducedLocalKernel_of_not_mem (selected : Finset (Fin M.atomCount))
    (index : Fin M.atomCount) (epsilon : ℝ) (absent : index ∉ selected) :
    reducedLocalKernel (d := d) schedule hpath presentations selected index epsilon =
      schedule.definition73GrowingHistoryLocalKernel hpath presentations index epsilon := by
  simp only [reducedLocalKernel, ite_eq_right absent]

theorem isSFiniteKernel_reducedLocalKernel (selected : Finset (Fin M.atomCount))
    (index : Fin M.atomCount) (epsilon : ℝ) :
    IsSFiniteKernel (reducedLocalKernel (d := d)
      schedule hpath presentations selected index epsilon) := by
  unfold reducedLocalKernel
  split_ifs
  · infer_instance
  · exact schedule.isSFiniteKernel_definition73GrowingHistoryLocalKernel
      hpath presentations index epsilon

/-- A selected step literally appends its reference output; an unselected
step is the existing actual step, including its genuine killing mass. -/
def reducedStepKernel (selected : Finset (Fin M.atomCount))
    (index : Fin M.atomCount) (epsilon : ℝ) :
    Kernel (Definition73GrowingHistoryPrefix d M index.val)
      (Definition73GrowingHistoryPrefix d M (index.val + 1)) :=
  if index ∈ selected then
    Kernel.deterministic
      (fun earlier => definition73GrowingHistoryAppend index.val
        (earlier, referenceOutput schedule hpath presentations index earlier))
      (measurable_referenceAppend schedule hpath presentations index)
  else schedule.definition73GrowingHistoryStepKernel hpath presentations index epsilon

theorem reducedStepKernel_of_mem (selected : Finset (Fin M.atomCount))
    (index : Fin M.atomCount) (epsilon : ℝ) (member : index ∈ selected) :
    reducedStepKernel (d := d) schedule hpath presentations selected index epsilon =
      Kernel.deterministic
        (fun earlier => definition73GrowingHistoryAppend index.val
          (earlier, referenceOutput schedule hpath presentations index earlier))
        (measurable_referenceAppend schedule hpath presentations index) := by
  simp only [reducedStepKernel, ite_eq_left member]

theorem reducedStepKernel_of_not_mem (selected : Finset (Fin M.atomCount))
    (index : Fin M.atomCount) (epsilon : ℝ) (absent : index ∉ selected) :
    reducedStepKernel (d := d) schedule hpath presentations selected index epsilon =
      schedule.definition73GrowingHistoryStepKernel hpath presentations index epsilon := by
  simp only [reducedStepKernel, ite_eq_right absent]

theorem isSFiniteKernel_reducedStepKernel (selected : Finset (Fin M.atomCount))
    (index : Fin M.atomCount) (epsilon : ℝ) :
    IsSFiniteKernel (reducedStepKernel (d := d)
      schedule hpath presentations selected index epsilon) := by
  unfold reducedStepKernel
  split_ifs
  · infer_instance
  · exact schedule.isSFiniteKernel_definition73GrowingHistoryStepKernel
      hpath presentations index epsilon

/-- The two independently specified cases use the SAME local output and
literal append. This supplies their exact common fiber formula. -/
theorem reducedStepKernel_apply (selected : Finset (Fin M.atomCount))
    (index : Fin M.atomCount) (epsilon : ℝ)
    (earlier : Definition73GrowingHistoryPrefix d M index.val) :
    reducedStepKernel schedule hpath presentations selected index epsilon earlier =
      (reducedLocalKernel schedule hpath presentations selected index epsilon earlier).map
        (fun output => definition73GrowingHistoryAppend index.val (earlier, output)) := by
  have happend : Measurable (fun output : Definition73LocalPhaseTimeOutput d =>
      definition73GrowingHistoryAppend index.val (earlier, output)) :=
    (measurable_definition73GrowingHistoryAppend index.val).comp
      (measurable_const.prodMk measurable_id)
  by_cases member : index ∈ selected
  · rw [reducedStepKernel_of_mem schedule hpath presentations selected index epsilon member,
      reducedLocalKernel_of_mem schedule hpath presentations selected index epsilon member,
      Kernel.deterministic_apply, Kernel.deterministic_apply, Measure.map_dirac' happend]
  · rw [reducedStepKernel_of_not_mem schedule hpath presentations selected index epsilon member,
      reducedLocalKernel_of_not_mem schedule hpath presentations selected index epsilon member]
    exact schedule.definition73GrowingHistoryStepKernel_apply
      hpath presentations index epsilon earlier

/-- Independent bounded recursion, starting with every actual bottom phase
and an empty visited history. No completed-source projection is used. -/
def reducedPrefixKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (selected : Finset (Fin M.atomCount)) (epsilon : ℝ) :
    (count : ℕ) → count ≤ M.atomCount →
      Kernel (Definition73BottomEndPhaseConfiguration d M)
        (Definition73GrowingHistoryPrefix d M count)
  | 0, _ => Kernel.deterministic
      (fun bottom => (bottom, fun index : Fin 0 => Fin.elim0 index))
      (measurable_id.prodMk measurable_const)
  | count + 1, bound =>
      reducedStepKernel schedule hpath presentations selected
        ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) bound⟩ epsilon ∘ₖ
          reducedPrefixKernel schedule hpath presentations selected epsilon count
            (Nat.le_trans (Nat.le_succ count) bound)

theorem reducedPrefixKernel_zero (selected : Finset (Fin M.atomCount))
    (epsilon : ℝ) (bound : 0 ≤ M.atomCount) :
    reducedPrefixKernel (d := d) schedule hpath presentations selected epsilon 0 bound =
      Kernel.deterministic
        (fun bottom => (bottom, fun index : Fin 0 => Fin.elim0 index))
        (measurable_id.prodMk measurable_const) := rfl

theorem reducedPrefixKernel_succ (selected : Finset (Fin M.atomCount))
    (epsilon : ℝ) (count : ℕ) (bound : count + 1 ≤ M.atomCount) :
    reducedPrefixKernel (d := d) schedule hpath presentations selected epsilon (count + 1) bound =
      reducedStepKernel schedule hpath presentations selected
        ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) bound⟩ epsilon ∘ₖ
          reducedPrefixKernel schedule hpath presentations selected epsilon count
            (Nat.le_trans (Nat.le_succ count) bound) := rfl

/-- Genuine s-finiteness of the reduced recursion; no Markov property of
the unselected local laws or of this full auxiliary source is asserted. -/
theorem isSFiniteKernel_reducedPrefixKernel (selected : Finset (Fin M.atomCount))
    (epsilon : ℝ) (count : ℕ) (bound : count ≤ M.atomCount) :
    IsSFiniteKernel (reducedPrefixKernel (d := d)
      schedule hpath presentations selected epsilon count bound) := by
  revert bound
  induction count with
  | zero =>
      intro bound
      rw [reducedPrefixKernel_zero]
      infer_instance
  | succ count ih =>
      intro bound
      rw [reducedPrefixKernel_succ]
      letI := ih (Nat.le_trans (Nat.le_succ count) bound)
      letI := isSFiniteKernel_reducedStepKernel (d := d) schedule hpath presentations selected
        ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) bound⟩ epsilon
      infer_instance

/-- With no deferred index the entire constructed prefix is the EXISTING
actual prefix, at every original bottom input and every bounded count. -/
theorem reducedPrefixKernel_empty (epsilon : ℝ)
    (count : ℕ) (bound : count ≤ M.atomCount) :
    reducedPrefixKernel (d := d) schedule hpath presentations ∅ epsilon count bound =
      schedule.definition73GrowingHistoryPrefixKernel hpath presentations epsilon count bound := by
  revert bound
  induction count with
  | zero => intro bound; rfl
  | succ count ih =>
      intro bound
      rw [reducedPrefixKernel_succ, reducedStepKernel_of_not_mem
        schedule hpath presentations ∅ _ epsilon (by simp), ih,
        schedule.definition73GrowingHistoryPrefixKernel_succ]

/-- One original schedule index for every nonempty actual consumed-branch
group. Filtering indices, rather than listing branches, retains one clock
even when both branches of the same original O atom are consumed. -/
def actualSelectedOverlapIndices (selection : Finset M.Atom) : Finset (Fin M.atomCount) :=
  Finset.univ.filter (fun index =>
    (branchesAtIndex schedule hpath presentations selection index).Nonempty)

theorem mem_actualSelectedOverlapIndices (selection : Finset M.Atom)
    (index : Fin M.atomCount) :
    index ∈ actualSelectedOverlapIndices schedule hpath presentations selection ↔
      (branchesAtIndex schedule hpath presentations selection index).Nonempty := by
  simp [actualSelectedOverlapIndices]

/-- Actual O-kind is derived from a consumed original serial branch; it
is not a new condition imposed on the original cut selection. -/
theorem kind_of_mem_actualSelectedOverlapIndices (selection : Finset M.Atom)
    (index : Fin M.atomCount)
    (member : index ∈ actualSelectedOverlapIndices schedule hpath presentations selection) :
    M.atomKind (schedule.atomAt index) = .O := by
  obtain ⟨branch, consumed⟩ :=
    (mem_actualSelectedOverlapIndices schedule hpath presentations selection index).mp member
  exact kind_of_mem_branchesAtIndex schedule hpath presentations selection index branch consumed

/-- The selected index count is exactly the count of DISTINCT original
selected atoms. There is no clock multiplicity coming from branch counts. -/
theorem card_actualSelectedOverlapAtoms (selection : Finset M.Atom) :
    ((actualSelectedOverlapIndices schedule hpath presentations selection).image
      schedule.atomAt).card =
        (actualSelectedOverlapIndices schedule hpath presentations selection).card :=
  Finset.card_image_of_injective _ schedule.atomAt.injective

end

end Boltzmann.Molecule.ReducedOverlapPrefix

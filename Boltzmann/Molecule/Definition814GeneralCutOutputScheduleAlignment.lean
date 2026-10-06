module

public import Boltzmann.Molecule.Definition814GeneralCutOutputKernelComposition
public import Boltzmann.Molecule.ComponentRestrictionPrecedes
public import Boltzmann.Molecule.Definition75AllScheduleTimePartition
public import Mathlib.Data.List.Sort

/-!
# Literal schedule restriction to the two actual general-cut outputs

An existing lawful WHOLE-cut schedule induces lawful schedules on its two
actual complete-component restrictions. The construction reuses the existing
increasing finite enumeration on the injective real encoding of each atom's
WHOLE schedule index. This is an auxiliary combinatorial rank key, not a
replacement or perturbation of any physical atom time.

The actual component decoder preserves `Precedes`, so the constructed
enumeration is a genuine `Definition73AtomLinearization`. Its entire atom
word is proved EQUAL, not merely equinumerous or permuted, to C597's literal
free/fixed filtered word. Thus the actual joint word-kernel theorem uses
lawful output schedules and exactly the existing restricted branch families.
Empty output carriers require no additional case or inhabitance premise.

No schedule-independence theorem, tie nullity, bottom-measure product law,
fixed-end parameter disintegration, or Proposition 8.14 is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.GeneralCutOutputScheduleAlignment

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open GeneralCutOutputKernelComposition
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem sumLeft_decode_eq_some_iff {Left Right Source : Type*}
    (equiv : Left ⊕ Right ≃ Source) (source : Source) (target : Left) :
    (equiv.symm source).getLeft? = some target ↔ source = equiv (Sum.inl target) := by
  constructor
  · intro same
    have decoded : equiv.symm source = Sum.inl target := by
      cases h : equiv.symm source with
      | inl value => simpa [h] using same
      | inr value => simp [h] at same
    exact (equiv.apply_symm_apply source).symm.trans (congrArg equiv decoded)
  · rintro rfl
    simp

private theorem sumRight_decode_eq_some_iff {Left Right Source : Type*}
    (equiv : Left ⊕ Right ≃ Source) (source : Source) (target : Right) :
    (equiv.symm source).getRight? = some target ↔ source = equiv (Sum.inr target) := by
  constructor
  · intro same
    have decoded : equiv.symm source = Sum.inr target := by
      cases h : equiv.symm source with
      | inl value => simp [h] at same
      | inr value => simpa [h] using same
    exact (equiv.apply_symm_apply source).symm.trans (congrArg equiv decoded)
  · rintro rfl
    simp

private theorem orderedEnumeration_eq_literalFilter
    {Source Target : Type*} {sourceCount targetCount : ℕ}
    (sourceEnumeration : Fin sourceCount ≃ Source)
    (targetEnumeration : Fin targetCount ≃ Target)
    (encode : Target → Source) (decode : Source → Option Target)
    (rank : Target → ℝ) (rank_injective : Function.Injective rank)
    (rank_eq : ∀ target, rank target =
      ((sourceEnumeration.symm (encode target)).val : ℝ))
    (decode_eq : ∀ source target, decode source = some target ↔ source = encode target)
    (increasing : StrictMono (fun index => rank (targetEnumeration index))) :
    List.ofFn targetEnumeration = (List.ofFn sourceEnumeration).filterMap decode := by
  letI : LinearOrder Target := LinearOrder.lift' rank rank_injective
  have targetOrdered : (List.ofFn targetEnumeration).Pairwise (· < ·) := by
    apply List.pairwise_ofFn.mpr
    intro first second before
    exact increasing before
  have sourceOrdered : (List.ofFn sourceEnumeration).Pairwise
      (fun first second => ((sourceEnumeration.symm first).val : ℝ) <
        ((sourceEnumeration.symm second).val : ℝ)) := by
    apply List.pairwise_ofFn.mpr
    intro first second before
    simp only [Equiv.symm_apply_apply]
    change first.val < second.val at before
    exact_mod_cast before
  have filteredOrdered : ((List.ofFn sourceEnumeration).filterMap decode).Pairwise
      (· < ·) := by
    apply List.Pairwise.filterMap decode _ sourceOrdered
    intro first second before target targetDecode target' targetDecode'
    change rank target < rank target'
    rw [rank_eq, rank_eq]
    simpa only [(decode_eq first target).mp targetDecode,
      (decode_eq second target').mp targetDecode'] using before
  apply targetOrdered.eq_of_mem_iff filteredOrdered
  intro target
  have inTarget : target ∈ List.ofFn targetEnumeration :=
    List.mem_ofFn.mpr ⟨targetEnumeration.symm target,
      targetEnumeration.apply_symm_apply target⟩
  have inFiltered : target ∈ (List.ofFn sourceEnumeration).filterMap decode :=
    List.mem_filterMap.mpr ⟨encode target,
      List.mem_ofFn.mpr ⟨sourceEnumeration.symm (encode target),
        sourceEnumeration.apply_symm_apply (encode target)⟩,
      (decode_eq (encode target) target).mpr rfl⟩
  exact ⟨fun _ => inFiltered, fun _ => inTarget⟩

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "Whole" => MoleculeData.incidence (generalCutData data wellFormed selection)
local notation "Out" side => MoleculeData.incidence (generalCutOutputData data wellFormed selection side)

/-- The auxiliary ordering key is the REAL encoding of the original
schedule index of the SAME decoded atom. It is not a physical time. -/
def generalCutOutputScheduleRank (side : Bool)
    (schedule : (Whole).Definition73AtomLinearization) (atom : (Out side).Atom) : ℝ :=
  ((schedule.indexOf (generalCutOutputAtomEquiv data wellFormed selection side atom).val).val : ℝ)

/-- Literal atom decoding and the whole schedule equivalence make the
auxiliary rank injective, including on an empty component. -/
theorem generalCutOutputScheduleRank_injective (side : Bool)
    (schedule : (Whole).Definition73AtomLinearization) :
    Function.Injective (generalCutOutputScheduleRank data wellFormed selection side schedule) := by
  intro first second same
  apply (generalCutOutputAtomEquiv data wellFormed selection side).injective
  apply Subtype.ext
  apply schedule.indexOf_injective
  apply Fin.ext
  dsimp only [generalCutOutputScheduleRank] at same
  exact_mod_cast same

/-- Every genuine output parent path decodes to a whole-cut parent path,
and hence its auxiliary ranks increase in the required direction. -/
theorem generalCutOutputScheduleRank_precedes (side : Bool)
    (schedule : (Whole).Definition73AtomLinearization)
    (child parent : (Out side).Atom) (precedes : (Out side).Precedes child parent) :
    generalCutOutputScheduleRank data wellFormed selection side schedule child <
      generalCutOutputScheduleRank data wellFormed selection side schedule parent := by
  have sourcePrecedes :=
    ((generalCutOutputRealization data wellFormed selection side).precedes_iff_source child parent).mp precedes
  change (Whole).Precedes
    (generalCutOutputAtomEquiv data wellFormed selection side child).val
    (generalCutOutputAtomEquiv data wellFormed selection side parent).val at sourcePrecedes
  have indices := schedule.indexOf_lt_of_precedes sourcePrecedes
  change (schedule.indexOf
      (generalCutOutputAtomEquiv data wellFormed selection side child).val).val <
    (schedule.indexOf
      (generalCutOutputAtomEquiv data wellFormed selection side parent).val).val at indices
  dsimp only [generalCutOutputScheduleRank]
  exact_mod_cast indices

/-- Reuse the existing lawful increasing enumeration on the actual
component carrier; no chosen unrelated linear extension is substituted. -/
def generalCutOutputSchedule (side : Bool)
    (schedule : (Whole).Definition73AtomLinearization) :
    (Out side).Definition73AtomLinearization :=
  RawIncidence.definition75TimeInducedAtomLinearization
    (generalCutOutputScheduleRank data wellFormed selection side schedule)
    (generalCutOutputScheduleRank_injective data wellFormed selection side schedule)
    (generalCutOutputScheduleRank_precedes data wellFormed selection side schedule)

/-- The actual decoder ranks are strictly increasing in the constructed
output schedule, so even unrelated atoms retain their original order. -/
theorem generalCutOutputSchedule_rank_strictMono (side : Bool)
    (schedule : (Whole).Definition73AtomLinearization) :
    StrictMono (fun index =>
      generalCutOutputScheduleRank data wellFormed selection side schedule
        ((generalCutOutputSchedule data wellFormed selection side schedule).atomAt index)) :=
  RawIncidence.definition75TimeInducedAtomLinearization_strictMono
    (generalCutOutputScheduleRank data wellFormed selection side schedule)
    (generalCutOutputScheduleRank_injective data wellFormed selection side schedule)
    (generalCutOutputScheduleRank_precedes data wellFormed selection side schedule)

/-- The ENTIRE free schedule word is exactly C597's literal filtered word,
not a permutation justified only by its length or atom set. -/
theorem generalCutOutputSchedule_free_word
    (schedule : (Whole).Definition73AtomLinearization) :
    List.ofFn (generalCutOutputSchedule data wellFormed selection true schedule).atomAt =
      generalCutFreeAtomWord data wellFormed selection (List.ofFn schedule.atomAt) := by
  have exactWord := orderedEnumeration_eq_literalFilter schedule.atomAt
    (generalCutOutputSchedule data wellFormed selection true schedule).atomAt
    (fun atom => (generalCutOutputAtomEquiv data wellFormed selection true atom).val)
    (fun atom => ((generalCutOutputAtomSumEquiv data wellFormed selection).symm atom).getLeft?)
    (generalCutOutputScheduleRank data wellFormed selection true schedule)
    (generalCutOutputScheduleRank_injective data wellFormed selection true schedule)
    (fun _ => rfl)
    (fun source target => sumLeft_decode_eq_some_iff
      (generalCutOutputAtomSumEquiv data wellFormed selection) source target)
    (generalCutOutputSchedule_rank_strictMono data wellFormed selection true schedule)
  exact exactWord.trans (List.filterMap_map
    (f := fun atom : (Whole).Atom =>
      (generalCutOutputAtomSumEquiv data wellFormed selection).symm atom)
    (g := Sum.getLeft?) (l := List.ofFn schedule.atomAt)).symm

/-- The complete fixed-output schedule word is likewise the literal
complementary filtered word, including an empty fixed output. -/
theorem generalCutOutputSchedule_fixed_word
    (schedule : (Whole).Definition73AtomLinearization) :
    List.ofFn (generalCutOutputSchedule data wellFormed selection false schedule).atomAt =
      generalCutFixedAtomWord data wellFormed selection (List.ofFn schedule.atomAt) := by
  have exactWord := orderedEnumeration_eq_literalFilter schedule.atomAt
    (generalCutOutputSchedule data wellFormed selection false schedule).atomAt
    (fun atom => (generalCutOutputAtomEquiv data wellFormed selection false atom).val)
    (fun atom => ((generalCutOutputAtomSumEquiv data wellFormed selection).symm atom).getRight?)
    (generalCutOutputScheduleRank data wellFormed selection false schedule)
    (generalCutOutputScheduleRank_injective data wellFormed selection false schedule)
    (fun _ => rfl)
    (fun source target => sumRight_decode_eq_some_iff
      (generalCutOutputAtomSumEquiv data wellFormed selection) source target)
    (generalCutOutputSchedule_rank_strictMono data wellFormed selection false schedule)
  exact exactWord.trans (List.filterMap_map
    (f := fun atom : (Whole).Atom =>
      (generalCutOutputAtomSumEquiv data wellFormed selection).symm atom)
    (g := Sum.getRight?) (l := List.ofFn schedule.atomAt)).symm

/-- The actual whole scheduled joint kernel is the product of the two
constructed LAWFUL output scheduled kernels, at the restrictions of the
same arbitrary initial state and with the same restricted branch families. -/
theorem generalCutWholeScheduleKernel_joint_apply
    {d : ℕ} (schedule : (Whole).Definition73AtomLinearization)
    (original : (Whole).Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d (Whole)) :
    (generalCutWholeWordKernel data wellFormed selection original epsilon
      (List.ofFn schedule.atomAt) state).map
        (generalCutJointOutputState data wellFormed selection) =
      (generalCutOutputWordKernel data wellFormed selection true original epsilon
        (List.ofFn (generalCutOutputSchedule data wellFormed selection true schedule).atomAt)
        (generalCutOutputState data wellFormed selection true state)).prod
      (generalCutOutputWordKernel data wellFormed selection false original epsilon
        (List.ofFn (generalCutOutputSchedule data wellFormed selection false schedule).atomAt)
        (generalCutOutputState data wellFormed selection false state)) := by
  rw [generalCutOutputSchedule_free_word, generalCutOutputSchedule_fixed_word]
  exact generalCutWholeWordKernel_joint_apply data wellFormed selection original epsilon
    (List.ofFn schedule.atomAt) state

end

end Boltzmann.Molecule.GeneralCutOutputScheduleAlignment

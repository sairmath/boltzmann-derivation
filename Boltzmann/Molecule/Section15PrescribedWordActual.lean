module

public import Boltzmann.Molecule.Section15PrescribedWordMatcher
public import Boltzmann.Molecule.Definition73AssembledChronologicalCollisionAtoms

/-!
# The actual assembled collision word computes its original strict past

Source: arXiv:2408.07818v3, Definitions 3.8 and 3.17. The input below is
the EXISTING chronological collision word of the same regular assembly.
The original chronological atom equivalence supplies every physical pair
and time. Readiness is derived from genuine parent order, not provided
as an acceptance hypothesis. The resulting consumed set is exactly the
original atoms strictly before the query, including at incoming endpoints.

This proves the unlayered computation. No legacy zero-layer oracle,
selected governing Boolean, physical indicator or AE specialization is
identified here; Footnote 6's first-band annotation remains separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false

namespace Boltzmann.Molecule.MoleculeData.WellFormed
noncomputable section
open Classical HardSphere
open scoped NNReal

private theorem originalTime_lt_of_precedes {data : MoleculeData}
    (times : data.incidence.Atom → ℝ)
    (ordered : ∀ parent child, data.incidence.Parent parent child → times child < times parent)
    {lower upper : data.incidence.Atom} (before : data.incidence.Precedes lower upper) :
    times lower < times upper := by
  change Relation.TransGen data.incidence.Parent upper lower at before
  induction before using Relation.TransGen.trans_induction_on with
  | single related => exact ordered _ _ related
  | trans _ _ first second => exact lt_trans second first

private theorem index_prefix_succ {n k : ℕ} (bounded : k < n) :
    (Finset.univ.filter (fun index : Fin n => index.val < k + 1)) =
      insert ⟨k, bounded⟩ (Finset.univ.filter (fun index : Fin n => index.val < k)) := by
  ext index
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

variable {data : MoleculeData} {d : ℕ}
  (wf : data.WellFormed) (allC : data.IsCMolecule)
  (labels : NormalizedLineLabeling data.incidence)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  {epsilon : ℝ} (positive : 0 < epsilon)
  (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
  (regularState : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
  (ordered : ∀ parent child, data.incidence.Parent parent child → state.2 child < state.2 parent)
  (injective : Function.Injective state.2) (nonnegative : ∀ atom, 0 ≤ state.2 atom)
  (query : ℝ≥0)

local notation "regular" => wf.linePathWellFormed.regularTrajectoryOn_definition73AssembledTrajectory_of_allRegular
  labels presentations positive state regularState ordered injective query
local notation "word" => (regular).strictPastCollisionOrderedPairs
local notation "atomEquiv" => (finCongr (regular).strictPastCollisionOrderedPairs_length).trans
  (wf.linePathWellFormed.definition73AssembledChronologicalCollisionAtomEquiv
    labels presentations positive state regularState ordered injective query)
local notation "decode" => fun index : Fin (word).length => (atomEquiv index).1.1
local notation "past" => fun count : ℕ => (Finset.univ.filter
  (fun index : Fin (word).length => index.val < count)).image (decode)
local notation "pairWord" => (word).map (fun pair => distinctParticlePair pair.1.1 pair.1.2 pair.2)

private theorem original_times_ordered : StrictMono (fun index : Fin (word).length => state.2 (decode index)) := by
  intro first second less
  exact wf.linePathWellFormed.strictMono_definition73AssembledChronologicalCollisionAtomTime
    labels presentations positive state regularState ordered injective query
      (show Fin.cast (regular).strictPastCollisionOrderedPairs_length first <
        Fin.cast (regular).strictPastCollisionOrderedPairs_length second from less)

include allC nonnegative in
private theorem decoded_ready (index : Fin (word).length) :
    IsEnabledNextCollisionAtom data (past index.val) (decode index) := by
  refine ⟨(atomEquiv index).1.2, ?_, ?_⟩
  · intro member
    obtain ⟨earlier, earlierMem, same⟩ := Finset.mem_image.mp member
    have equal : earlier = index :=
      (original_times_ordered wf labels presentations positive state regularState ordered injective query).injective
        (congrArg state.2 same)
    have before := (Finset.mem_filter.mp earlierMem).2
    simp only [equal, lt_self_iff_false] at before
  · intro descendant member
    obtain ⟨different, below⟩ := (mem_properDescendantsOf data (decode index) descendant).mp member
    have earlier := originalTime_lt_of_precedes state.2 ordered
      (((data.incidence.isDescendant_iff_eq_or_precedes descendant (decode index)).mp below).resolve_left different)
    let event : {atom : data.incidence.CollisionAtom //
        0 ≤ state.2 atom.1 ∧ state.2 atom.1 < (query : ℝ)} :=
      ⟨⟨descendant, allC descendant⟩, nonnegative descendant, earlier.trans (atomEquiv index).2.2⟩
    let before := (atomEquiv).symm event
    have reader : decode before = descendant := congrArg (fun atom => atom.1.1)
      ((atomEquiv).apply_symm_apply event)
    refine Finset.mem_image.mpr ⟨before, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, reader⟩
    apply (original_times_ordered wf labels presentations positive state regularState ordered injective query).lt_iff_lt.mp
    simpa only [reader] using earlier

private theorem decoded_pair (index : Fin (word).length) :
    NormalizedParticlePairIntersectsAtAtom data labels
      (distinctParticlePair ((word).get index).1.1 ((word).get index).1.2 ((word).get index).2)
      (decode index) := by
  let presentation := presentations (decode index)
  refine ⟨data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomFirst),
    data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomSecond), ?_, ?_, ?_⟩
  · exact wf.linePathWellFormed.definition73AssembledChronologicalCollisionAtomEquiv_orderedPairs_get
      labels presentations positive state regularState ordered injective query index
  · exact ⟨presentation.bottomFirst,
      ((data.incidence.mem_bottomPortsAt _ _).mp presentation.bottomFirst_mem).1, rfl⟩
  · exact ⟨presentation.bottomSecond,
      ((data.incidence.mem_bottomPortsAt _ _).mp presentation.bottomSecond_mem).1, rfl⟩

include allC nonnegative in
private theorem consume_take (count : ℕ) (bounded : count ≤ (word).length) :
    section15PrescribedWordConsume labels ∅ ((pairWord).take count) = some (past count) := by
  induction count with
  | zero => simp only [List.take_zero, section15PrescribedWordConsume_nil,
      Nat.not_lt_zero, Finset.filter_false, Finset.image_empty]
  | succ count ih =>
    have before : count < (word).length := by omega
    have pairBound : count < (pairWord).length := by simpa only [List.length_map] using before
    rw [List.take_succ_eq_append_getElem pairBound,
      section15PrescribedWordConsume_append, ih (by omega)]
    change section15PrescribedWordConsume labels (past count) [(pairWord)[count]] = _
    have step := section15PrescribedWordConsume_cons_enabled labels wf (past count)
      (distinctParticlePair ((word).get ⟨count, before⟩).1.1
        ((word).get ⟨count, before⟩).1.2 ((word).get ⟨count, before⟩).2) []
      (decode ⟨count, before⟩)
      (decoded_ready wf allC labels presentations positive state regularState ordered injective nonnegative query ⟨count, before⟩)
      (decoded_pair wf labels presentations positive state regularState ordered injective query ⟨count, before⟩)
    simp only [List.getElem_map, List.get_eq_getElem] at step ⊢
    rw [step, section15PrescribedWordConsume_nil, index_prefix_succ before, Finset.image_insert]

include allC nonnegative in
/-- The actual physical word, not an assumed trace, is accepted and
computes exactly all original atoms strictly before the same query. -/
theorem section15PrescribedWordState_actual_assembly :
    section15PrescribedWordState labels (pairWord) =
      some (Finset.univ.filter (fun atom => state.2 atom < (query : ℝ))) := by
  have consumed := consume_take wf allC labels presentations positive state regularState ordered
    injective nonnegative query (word).length le_rfl
  have lengthEq : (pairWord).length = (word).length := List.length_map _
  have takeWhole : (pairWord).take (word).length = pairWord := by
    rw [← lengthEq, List.take_length]
  rw [takeWhole] at consumed
  rw [section15PrescribedWordState, consumed]
  congr 1
  ext atom
  constructor
  · intro member
    obtain ⟨index, _, rfl⟩ := Finset.mem_image.mp member
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (atomEquiv index).2.2⟩
  · intro member
    let event : {atom : data.incidence.CollisionAtom //
        0 ≤ state.2 atom.1 ∧ state.2 atom.1 < (query : ℝ)} :=
      ⟨⟨atom, allC atom⟩, nonnegative atom, (Finset.mem_filter.mp member).2⟩
    refine Finset.mem_image.mpr ⟨(atomEquiv).symm event,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((atomEquiv).symm event).isLt⟩, ?_⟩
    exact congrArg (fun atom => atom.1.1) ((atomEquiv).apply_symm_apply event)

end
end Boltzmann.Molecule.MoleculeData.WellFormed

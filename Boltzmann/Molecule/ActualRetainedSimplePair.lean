module

public import Boltzmann.Molecule.ActualTerminalFreeBirth
public import Boltzmann.Molecule.Definition818ActualTerminalRetainedFixed
public import Boltzmann.Molecule.Definition83GeneralCutOutputRegular
public import Boltzmann.Molecule.Definition814ActualCutStarVectorSplit

/-!
# A retained free/fixed O simple pair stays together at an actual cut

The two original nonempty ends are untouched, with their complete original
port fibers. Their common atom decides one actual output side for both.
The constructed standalone output retains the SAME free and fixed labels,
its O atom, its serial simple pair and its maximal O-class. Exact original
STAR and inherited fixed decoders are included, for the subsequent induction
on terminalRetainedFree and terminalRetainedFixed.

This is the complete one-cut induction step, not yet the full tree theorem.
It assumes the actual input pair, not output preservation, an alignment map,
fullness, regularity of every other atom or a source/measure identity.
Draft released to root without compilation; root owns the sole compiler.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualRetainedSimplePair

open Classical
open RawIncidence.OvSegment GeneralCutInheritedEnds GeneralCutRaw GeneralCutLinePath
open GeneralCutRegular GeneralCutStarData GeneralCutFixedData OriginalVectorChart
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOrderedCoordinates
open ActualCutStarVectorSplit GeneralCutOutputRegular

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "M" => data.incidence
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wf selection)
local notation "Out" side => MoleculeData.incidence (generalCutOutputData data wf selection side)

private theorem retained_serial_of_serialAt
    (atom : (M).Atom) (first second : ↥(data.incidence.endEdges))
    (serial : (M).SerialAt atom first.val second.val) :
    (Whole).SerialPairAt atom
      (generalCutRetainedEnd hp ha selection first)
      (generalCutRetainedEnd hp ha selection second) := by
  obtain ⟨p, pa, ps, pe⟩ := ((M).edgeAtAtomOnSide_iff atom .bottom first.val).mp serial.1
  obtain ⟨q, qa, qs, qe⟩ := ((M).edgeAtAtomOnSide_iff atom .top second.val).mp serial.2.1
  have portPair : (M).SerialPortsAt p q := by
    refine ⟨pa.trans qa.symm, ?_, ?_⟩
    · simp only [ps, qs, ne_eq, reduceCtorEq, not_false_eq_true]
    · rw [pe, qe]
      exact serial.2.2
  have cutPair := generalCutIncidence_serialPair_of_original_ports hp ha selection p q portPair
  have firstRead := (generalCutRetainedEnd_portEdge_iff hp ha selection first p).mpr pe
  have secondRead := (generalCutRetainedEnd_portEdge_iff hp ha selection second q).mpr qe
  rw [pa, firstRead, secondRead] at cutPair
  exact cutPair

/-- Literal inherited end seriality survives relining; no output pairing
or preserved-line equation is passed in by the caller. -/
theorem retained_serialPair
    (atom : (M).Atom) (first second : ↥(data.incidence.endEdges))
    (serial : (M).SerialPairAt atom first.val second.val) :
    (Whole).SerialPairAt atom
      (generalCutRetainedEnd hp ha selection first)
      (generalCutRetainedEnd hp ha selection second) := by
  rcases serial with forward | backward
  · exact retained_serial_of_serialAt data wf selection atom first second forward
  · exact RawIncidence.serialPairAt_symm
      (retained_serial_of_serialAt data wf selection atom second first backward)

private theorem allocation_of_serialPair
    (atom : (M).Atom) (first second : (Whole).Edge)
    (serial : (Whole).SerialPairAt atom first second) :
    decide (GeneralCutEdgeFree data wf selection first) = decide (atom ∈ selection) := by
  have incident : ∃ side, (Whole).EdgeAtAtomOnSide atom side first := by
    rcases serial with forward | backward
    · exact ⟨.bottom, forward.1⟩
    · exact ⟨.top, backward.2.1⟩
  obtain ⟨side, atSide⟩ := incident
  obtain ⟨port, atAtom, _portSide, atEdge⟩ :=
    ((Whole).edgeAtAtomOnSide_iff atom side first).mp atSide
  have allocated := generalCutEdgeFree_iff_of_port data wf selection first port atEdge
  change (M).portAtom port = atom at atAtom
  rw [atAtom] at allocated
  exact decide_eq_decide.mpr allocated

private theorem outputOriginalStar_eq_of_whole
    (side : Bool) (edge : Definition73StarEdge (Out side))
    (whole : Definition73StarEdge Whole)
    (decoded : (generalCutOutputEdgeEquiv data wf selection side edge.val).val = whole.val) :
    outputOriginalStar data wf selection side edge = generalCutStarEdgeEquiv hp ha selection whole := by
  cases side with
  | false =>
      change generalCutStarEdgeEquiv hp ha selection
        (generalCutOutputStarSumEquiv data wf selection (Sum.inr edge)) = _
      apply congrArg (generalCutStarEdgeEquiv hp ha selection)
      apply Subtype.ext
      exact decoded
  | true =>
      change generalCutStarEdgeEquiv hp ha selection
        (generalCutOutputStarSumEquiv data wf selection (Sum.inl edge)) = _
      apply congrArg (generalCutStarEdgeEquiv hp ha selection)
      apply Subtype.ext
      exact decoded

private theorem retained_free_readback
    (side : Bool)
    (free : {edge : (M).Edge // (M).edgeForm edge = .nonemptyEnd .free})
    (child : Definition73StarEdge (Out side))
    (decoded : (generalCutOutputEdgeEquiv data wf selection side child.val).val =
      generalCutRetainedEnd hp ha selection
        ⟨free.val, ((M).mem_endEdges _).mpr (Or.inl free.property)⟩) :
    outputOriginalStar data wf selection side child =
      ⟨free.val, ((M).mem_starEdges _).mpr (Or.inr (Or.inl free.property))⟩ := by
  let freeEnd : ↥(data.incidence.endEdges) :=
    ⟨free.val, ((M).mem_endEdges _).mpr (Or.inl free.property)⟩
  let untouched : OriginalUntouchedStar hp selection :=
    ⟨generalCutEndUntouched hp selection freeEnd, by
      change (M).edgeForm free.val ≠ .nonemptyEnd .fixed
      rw [free.property]
      intro impossible
      cases impossible⟩
  let wholeStar := generalCutStarNamedEquiv hp ha selection
    ⟨Sum.inl untouched.val, untouched.property⟩
  have wholeRead : (generalCutOutputEdgeEquiv data wf selection side child.val).val =
      wholeStar.val := decoded
  rw [outputOriginalStar_eq_of_whole data wf selection side child wholeStar wholeRead]
  apply Subtype.ext
  exact generalCutStarEdgeEquiv_untouched hp ha selection untouched.val untouched.property

/-- Construct the same-side retained O simple pair on the exact standalone
output. The original STAR and original fixed-edge decoder equations are the
literal routing identities needed by the two existing retained tree paths. -/
theorem retained_simple_pair_output
    (atom : (M).Atom) (overlap : (M).atomKind atom = .O)
    (free : {edge : (M).Edge // (M).edgeForm edge = .nonemptyEnd .free})
    (fixed : Definition73FixedEdge M)
    (pair : (M).SimplePairAt atom fixed.val free.val) :
    ∃ (side : Bool) (childAtom : (Out side).Atom)
      (childFree : {edge : (Out side).Edge //
        (Out side).edgeForm edge = .nonemptyEnd .free})
      (childFixed : Definition73FixedEdge (Out side)),
      side = decide (atom ∈ selection) ∧
      (generalCutOutputAtomEquiv data wf selection side childAtom).val = atom ∧
      (Out side).atomKind childAtom = .O ∧
      (Out side).SimplePairAt childAtom childFixed.val childFree.val ∧
      (Out side).SameMaximalOvSegment childFixed.val childFree.val ∧
      outputOriginalStar data wf selection side
        ⟨childFree.val, ((Out side).mem_starEdges _).mpr (Or.inr (Or.inl childFree.property))⟩ =
        ⟨free.val, ((M).mem_starEdges _).mpr (Or.inr (Or.inl free.property))⟩ ∧
      generalCutFixedEdgeEquiv hp ha selection
        (generalCutOutputFixedEdge data wf selection side childFixed) = Sum.inl fixed := by
  let freeEnd : ↥(data.incidence.endEdges) :=
    ⟨free.val, ((M).mem_endEdges _).mpr (Or.inl free.property)⟩
  let fixedEnd : ↥(data.incidence.endEdges) :=
    ⟨fixed.val, ((M).mem_endEdges _).mpr (Or.inr (Or.inl pair.1))⟩
  let freeWhole := generalCutRetainedEnd hp ha selection freeEnd
  let fixedWhole := generalCutRetainedEnd hp ha selection fixedEnd
  let side := decide (atom ∈ selection)
  let r := generalCutOutputRealization data wf selection side
  have wholePair : (Whole).SerialPairAt atom fixedWhole freeWhole :=
    retained_serialPair data wf selection atom fixedEnd freeEnd pair.2.2
  have freeAllocation : decide (GeneralCutEdgeFree data wf selection freeWhole) = side :=
    allocation_of_serialPair data wf selection atom freeWhole fixedWhole
      (RawIncidence.serialPairAt_symm wholePair)
  have fixedAllocation : decide (GeneralCutEdgeFree data wf selection fixedWhole) = side :=
    allocation_of_serialPair data wf selection atom fixedWhole freeWhole wholePair
  let retainedAtom : ComponentRestrictionAtom (generalCutData data wf selection)
      (generalCutOutputComponents data wf selection side) :=
    ⟨atom, (generalCutOutput_atom_mem_iff data wf selection side atom).mpr rfl⟩
  let retainedFree : ComponentRestrictionEdge (generalCutData data wf selection)
      (generalCutOutputComponents data wf selection side) :=
    ⟨freeWhole, (generalCutOutput_edge_mem_iff data wf selection side freeWhole).mpr freeAllocation⟩
  let retainedFixed : ComponentRestrictionEdge (generalCutData data wf selection)
      (generalCutOutputComponents data wf selection side) :=
    ⟨fixedWhole, (generalCutOutput_edge_mem_iff data wf selection side fixedWhole).mpr fixedAllocation⟩
  let childAtom := r.atomEquiv retainedAtom
  have freeForm : (Out side).edgeForm (r.edgeEquiv retainedFree) = .nonemptyEnd .free := by
    rw [r.edgeForm_map]
    exact (generalCutRetainedEnd_form hp ha selection freeEnd).trans free.property
  have fixedForm : (Out side).edgeForm (r.edgeEquiv retainedFixed) = .nonemptyEnd .fixed := by
    rw [r.edgeForm_map]
    exact (generalCutRetainedEnd_form hp ha selection fixedEnd).trans pair.1
  let childFree : {edge : (Out side).Edge // (Out side).edgeForm edge = .nonemptyEnd .free} :=
    ⟨r.edgeEquiv retainedFree, freeForm⟩
  let childFixed : Definition73FixedEdge (Out side) :=
    ⟨r.edgeEquiv retainedFixed, ((Out side).mem_fixedEndEdges _).mpr fixedForm⟩
  have childKind : (Out side).atomKind childAtom = .O :=
    (r.atomKind_map retainedAtom).trans overlap
  have childPair : (Out side).SerialPairAt childAtom childFixed.val childFree.val :=
    (componentRestriction_serialPairAt_iff r retainedAtom retainedFixed retainedFree).mpr wholePair
  have sameClass : (Out side).SameMaximalOvSegment childFixed.val childFree.val := by
    rcases childPair with forward | backward
    · exact (Out side).sameMaximalOvSegment_of_serialAt_oAtom childKind forward
    · exact (Out side).sameMaximalOvSegment_symm
        ((Out side).sameMaximalOvSegment_of_serialAt_oAtom childKind backward)
  refine ⟨side, childAtom, childFree, childFixed, rfl, ?_, childKind,
    ⟨fixedForm, freeForm, childPair⟩, sameClass, ?_, ?_⟩
  · change ((generalCutOutputAtomEquiv data wf selection side)
      (r.atomEquiv retainedAtom)).val = atom
    change (r.atomEquiv.symm (r.atomEquiv retainedAtom)).val = atom
    rw [Equiv.symm_apply_apply]
  · apply retained_free_readback data wf selection side free
    rw [generalCutOutputEdgeEquiv_val]
    change (r.edgeEquiv.symm (r.edgeEquiv retainedFree)).val = freeWhole
    rw [Equiv.symm_apply_apply]
  · have wholeFixed : generalCutOutputFixedEdge data wf selection side childFixed =
        (generalCutFixedEdgeEquiv hp ha selection).symm (Sum.inl fixed) := by
      apply Subtype.ext
      change (generalCutOutputEdgeEquiv data wf selection side childFixed.val).val = _
      rw [generalCutOutputEdgeEquiv_val]
      change (r.edgeEquiv.symm (r.edgeEquiv retainedFixed)).val = _
      rw [Equiv.symm_apply_apply, generalCutFixedEdgeEquiv_symm_original_val]
      rfl
    rw [wholeFixed, Equiv.apply_symm_apply]

end

end Boltzmann.Molecule.ActualRetainedSimplePair

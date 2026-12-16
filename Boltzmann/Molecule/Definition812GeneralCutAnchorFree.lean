module

public import Boltzmann.Molecule.Definition812GeneralCutAnchors
public import Boltzmann.Molecule.Definition812GeneralCutPhaseReader
public import Boltzmann.Molecule.Definition812GeneralCutOutputVolume

/-!
# Actual free-output dependence of the constructed original-bond anchors

Definition 8.12 and Remark 8.17, printed pages 71--74, require new fixed
parameters to depend on the free output integrated outside the fixed
remainder. Here this dependence is DERIVED for the existing endpoint-complete
original-bond anchor. Its selected downward port, or selected top port in
the singleton-lowest case, lies on the actual constructed anchor edge.
The proved complete-component allocation therefore puts that edge in the
actual standalone free output. Its original phase label is the same
original anchor bond, not an independently chosen edge with the same count.

The resulting fixed-phase reader keeps inherited supplied parameters and
reads each new copy from this actual free-output coordinate. It is measurable
and agrees with the existing whole-cut phase reader under the original
star-coordinate split, without any diagonal premise.

The singleton-lowest-C anchor remains the actual incoming bond/top-free
output. No equality with the printed external bottom edge, singular-measure
identity, or full associated-operator identity is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.GeneralCutAnchorFree

open Classical MeasureTheory
open RawIncidence.OvSegment
open Definition812OrderedCut
open AffectedSegmentPorts OriginalPortBridge OriginalCutIncidence
open GeneralCutRaw GeneralCutLinePath GeneralCutStarData GeneralCutFixedData
open GeneralCutAnchors GeneralCutPhaseReader
open GeneralCutData GeneralCutComponents GeneralCutOutputCarriers GeneralCutOutputVolume

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
variable (selection : Finset data.incidence.Atom)

local notation "M" => data.incidence
local notation "hp" => wellFormed.linePathWellFormed
local notation "ha" => wellFormed.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wellFormed selection)
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wellFormed selection true)

/-- The chosen local output has an actual selected ordered port. The two
branches are respectively the selected atom's bottom and top source port. -/
private theorem anchor_selected_ordered_port
    (edgeClass : AffectedOriginalClass hp selection) :
    ∃ port : Incidence.OrderedPort
        (bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length,
      port.val.1 = affectedHighestSelected hp ha selection edgeClass ∧
      Incidence.portEdge (affectedSelectedIndices hp ha selection edgeClass)
        (affectedSelectedIndices_nonempty hp ha selection edgeClass) port =
          Sum.inl (affectedAnchorOutput hp ha selection edgeClass) := by
  classical
  by_cases down : (affectedHighestSelected hp ha selection edgeClass).val <
      (bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length
  · refine ⟨Incidence.bottomPort (affectedHighestSelected hp ha selection edgeClass) down,
      rfl, ?_⟩
    rw [Incidence.portEdge_selected_bottom _ _ _
      (affectedHighestSelected_mem hp ha selection edgeClass)]
    simp only [affectedAnchorOutput, dite_eq_left down]
  · have positive : 0 < (affectedHighestSelected hp ha selection edgeClass).val := by
      have bondsPositive := affectedOriginalBondCount_positive hp ha selection edgeClass
      omega
    refine ⟨Incidence.topPort (affectedHighestSelected hp ha selection edgeClass) positive,
      rfl, ?_⟩
    change Incidence.portEdge _ _
      (Incidence.topPort (anchor _ _) positive) = _
    rw [Incidence.portEdge_anchor_top]
    simp only [affectedAnchorOutput, dite_eq_right down]

/-- Every constructed anchor edge has an actual incident original port
whose literal original atom is selected. No output-membership premise is used. -/
theorem generalCutAnchor_selected_port
    (edgeClass : AffectedOriginalClass hp selection) :
    ∃ port : data.incidence.Port,
      (generalCutData data wellFormed selection).incidence.portEdge port = generalCutEdgeNaming hp ha selection
        (Sum.inr ⟨edgeClass, Sum.inl (affectedAnchorOutput hp ha selection edgeClass)⟩) ∧
      data.incidence.portAtom port ∈ selection := by
  obtain ⟨ordered, atomEq, incident⟩ :=
    anchor_selected_ordered_port data wellFormed selection edgeClass
  let original := orderedOriginalBondPortEquiv hp
    (canonicalOriginalSegment hp edgeClass.val) ordered
  refine ⟨original.val, ?_, ?_⟩
  · change (generalCutRaw hp ha selection).portEdge original.val = _
    rw [generalCutRaw_portEdge_affected hp ha selection ⟨edgeClass, original⟩]
    apply congrArg (generalCutEdgeNaming hp ha selection)
    apply congrArg Sum.inr
    apply congrArg (fun edge => Sigma.mk edgeClass edge)
    change originalBondCutPortEdge hp ha
      (canonicalOriginalSegment hp edgeClass.val)
      (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp selection edgeClass)
      selection (affectedClass_selected_nonempty hp selection edgeClass)
      (orderedOriginalBondPortEquiv hp (canonicalOriginalSegment hp edgeClass.val) ordered) = _
    rw [originalBondCutPortEdge_apply_ordered]
    exact incident
  · change data.incidence.portAtom (orderedOriginalBondPortEquiv hp
      (canonicalOriginalSegment hp edgeClass.val) ordered).val ∈ selection
    rw [orderedOriginalBondPortEquiv_atom hp ha _
      (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp selection edgeClass), atomEq]
    exact (mem_originalSelectedIndices hp ha
      (canonicalOriginalSegment hp edgeClass.val)
      (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp selection edgeClass) selection _).mp
        (affectedHighestSelected_mem hp ha selection edgeClass)

/-- The actual whole-cut anchor is an integrated edge, with its exact
affected-class identity and independently constructed output identity. -/
def generalCutAnchorWholeStar (edgeClass : AffectedOriginalClass hp selection) :
    Definition73StarEdge Whole :=
  generalCutStarNamedEquiv hp ha selection
    ⟨Sum.inr ⟨edgeClass, Sum.inl (affectedAnchorOutput hp ha selection edgeClass)⟩,
      orderedOutput_not_fixed _ _ (affectedAnchorOutput hp ha selection edgeClass)⟩

theorem generalCutAnchorWholeStar_val (edgeClass : AffectedOriginalClass hp selection) :
    (generalCutAnchorWholeStar data wellFormed selection edgeClass).val =
      generalCutEdgeNaming hp ha selection
        (Sum.inr ⟨edgeClass, Sum.inl (affectedAnchorOutput hp ha selection edgeClass)⟩) := rfl

/-- Actual free allocation follows from the selected incident port and
the proved complete-component allocation rule, including the endpoint branch. -/
theorem generalCutAnchorWholeStar_free (edgeClass : AffectedOriginalClass hp selection) :
    GeneralCutEdgeFree data wellFormed selection
      (generalCutAnchorWholeStar data wellFormed selection edgeClass).val := by
  obtain ⟨port, incident, selected⟩ :=
    generalCutAnchor_selected_port data wellFormed selection edgeClass
  exact (generalCutEdgeFree_iff_of_port data wellFormed selection _ port incident).mpr selected

/-- The actual whole-cut label reads precisely the original anchor bond. -/
theorem generalCutAnchorWholeStar_original_label
    (edgeClass : AffectedOriginalClass hp selection) :
    (generalCutStarEdgeEquiv hp ha selection
      (generalCutAnchorWholeStar data wellFormed selection edgeClass)).val =
        (affectedAnchorBond hp ha selection edgeClass).val.val := by
  have label := generalCutStarEdgeEquiv_affected hp ha selection edgeClass
    ⟨Sum.inl (affectedAnchorOutput hp ha selection edgeClass),
      orderedOutput_not_fixed _ _ (affectedAnchorOutput hp ha selection edgeClass)⟩
  change (generalCutStarEdgeEquiv hp ha selection
    (generalCutAnchorWholeStar data wellFormed selection edgeClass)).val =
      ((originalBondOutputEquiv hp ha
        (canonicalOriginalSegment hp edgeClass.val)
        (canonicalOriginalSegment_isMaximal hp edgeClass.val)
        (affectedClass_atoms_nonempty hp selection edgeClass)
        selection (affectedClass_selected_nonempty hp selection edgeClass)).symm
          (affectedAnchorOutput hp ha selection edgeClass)).val.val at label
  rw [← originalBondOutputEquiv_affectedAnchorBond hp ha selection edgeClass,
    Equiv.symm_apply_apply] at label
  exact label

/-- The corresponding E-star edge of the actual standalone FREE output.
This is an inverse actual carrier reader, not a cardinality construction. -/
def generalCutAnchorFreeStar (edgeClass : AffectedOriginalClass hp selection) :
    Definition73StarEdge Free := by
  let edge := (generalCutOutputEdgeEquiv data wellFormed selection true).symm
    ⟨(generalCutAnchorWholeStar data wellFormed selection edgeClass).val,
      decide_eq_true (generalCutAnchorWholeStar_free data wellFormed selection edgeClass)⟩
  refine ⟨edge, (generalCutOutputEdgeEquiv_star_iff
    data wellFormed selection true edge).mpr ?_⟩
  change ((generalCutOutputEdgeEquiv data wellFormed selection true)
    ((generalCutOutputEdgeEquiv data wellFormed selection true).symm _)).val ∈ _
  rw [Equiv.apply_symm_apply]
  exact (generalCutAnchorWholeStar data wellFormed selection edgeClass).property

/-- Decode the free-output anchor to the very same actual whole-cut edge. -/
theorem generalCutAnchorFreeStar_whole
    (edgeClass : AffectedOriginalClass hp selection) :
    generalCutOutputStarSumEquiv data wellFormed selection
      (Sum.inl (generalCutAnchorFreeStar data wellFormed selection edgeClass)) =
        generalCutAnchorWholeStar data wellFormed selection edgeClass := by
  apply Subtype.ext
  rw [generalCutOutputStarSumEquiv_inl_val]
  change ((generalCutOutputEdgeEquiv data wellFormed selection true)
    ((generalCutOutputEdgeEquiv data wellFormed selection true).symm _)).val = _
  rw [Equiv.apply_symm_apply]

/-- Exact original phase label of the constructed FREE E-star anchor. -/
theorem generalCutAnchorFreeStar_original_label
    (edgeClass : AffectedOriginalClass hp selection) :
    (generalCutOutputOriginalStarSumEquiv data wellFormed selection
      (Sum.inl (generalCutAnchorFreeStar data wellFormed selection edgeClass))).val =
        (affectedAnchorBond hp ha selection edgeClass).val.val := by
  change (generalCutStarEdgeEquiv hp ha selection
    (generalCutOutputStarSumEquiv data wellFormed selection
      (Sum.inl (generalCutAnchorFreeStar data wellFormed selection edgeClass)))).val = _
  rw [generalCutAnchorFreeStar_whole, generalCutAnchorWholeStar_original_label]

/-- Reading this actual free coordinate after the exact original-coordinate
split gives the original anchor phase, for arbitrary source assignments. -/
theorem generalCutAnchorFreeStar_phase (d : ℕ)
    (source : Definition73AllEdgePhaseConfiguration d M)
    (edgeClass : AffectedOriginalClass hp selection) :
    (generalCutOutputPhaseMeasurableEquiv data wellFormed selection d
      (definition73RestrictStarPhase d M source)).1
        (generalCutAnchorFreeStar data wellFormed selection edgeClass) =
      source (affectedAnchorBond hp ha selection edgeClass).val.val := by
  let equiv := generalCutOutputOriginalStarSumEquiv data wellFormed selection
  let index : Definition73StarEdge Free ⊕
      Definition73StarEdge (generalCutOutputData data wellFormed selection false).incidence :=
    Sum.inl (generalCutAnchorFreeStar data wellFormed selection edgeClass)
  have evaluate := MeasurableEquiv.piCongrLeft_apply_apply equiv.symm
    (β := fun _ => PhasePoint d) (definition73RestrictStarPhase d M source) (equiv index)
  simp only [Equiv.symm_apply_apply] at evaluate
  change MeasurableEquiv.piCongrLeft
    (fun _ : Definition73StarEdge Free ⊕
      Definition73StarEdge (generalCutOutputData data wellFormed selection false).incidence =>
        PhasePoint d) equiv.symm (definition73RestrictStarPhase d M source) index = _
  rw [evaluate]
  change source (equiv index).val = _
  rw [generalCutAnchorFreeStar_original_label]

/-- The new whole-cut fixed variables depend only on the actual free
integrated phases. Inherited fixed inputs remain independently supplied. -/
def generalCutFixedPhaseFromFree (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d M)
    (freePhase : Definition73StarPhaseConfiguration d Free) :
    Definition73FixedPhaseConfiguration d Whole := fun edge =>
  match generalCutFixedEdgeEquiv hp ha selection edge with
  | Sum.inl original => originalFixed original
  | Sum.inr block => freePhase (generalCutAnchorFreeStar data wellFormed selection block.1)

/-- Supplied inherited fixed parameters are kept verbatim. -/
theorem generalCutFixedPhaseFromFree_original (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d M)
    (freePhase : Definition73StarPhaseConfiguration d Free)
    (edge : Definition73FixedEdge M) :
    generalCutFixedPhaseFromFree data wellFormed selection d originalFixed freePhase
      ((generalCutFixedEdgeEquiv hp ha selection).symm (Sum.inl edge)) = originalFixed edge := by
  simp only [generalCutFixedPhaseFromFree, Equiv.apply_symm_apply]

/-- Every new copy reads the actual same-class free anchor coordinate. -/
theorem generalCutFixedPhaseFromFree_new (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d M)
    (freePhase : Definition73StarPhaseConfiguration d Free)
    (edgeClass : AffectedOriginalClass hp selection)
    (copy : AffectedFixedCopy hp ha selection edgeClass) :
    generalCutFixedPhaseFromFree data wellFormed selection d originalFixed freePhase
      ((generalCutFixedEdgeEquiv hp ha selection).symm (Sum.inr ⟨edgeClass, copy⟩)) =
        freePhase (generalCutAnchorFreeStar data wellFormed selection edgeClass) := by
  simp only [generalCutFixedPhaseFromFree, Equiv.apply_symm_apply]

/-- Dependence on free phases is measurable because each actual coordinate
is either a supplied constant or one evaluation at a fixed actual free edge. -/
theorem measurable_generalCutFixedPhaseFromFree (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d M) :
    Measurable (generalCutFixedPhaseFromFree data wellFormed selection d originalFixed) := by
  apply Measurable.of_eval
  intro edge
  change Measurable (fun freePhase : Definition73StarPhaseConfiguration d Free =>
    match generalCutFixedEdgeEquiv hp ha selection edge with
    | Sum.inl original => originalFixed original
    | Sum.inr block => freePhase (generalCutAnchorFreeStar data wellFormed selection block.1))
  cases generalCutFixedEdgeEquiv hp ha selection edge with
  | inl original => exact measurable_const
  | inr block => exact measurable_pi_apply _

/-- Exact compatibility with the existing whole-cut fixed-phase reader.
The original source assignment is arbitrary: no diagonal or contact premise
is needed to identify the two parameter constructions. -/
theorem generalCutFixedPhaseFromFree_eq (d : ℕ)
    (source : Definition73AllEdgePhaseConfiguration d M) :
    generalCutFixedPhaseFromFree data wellFormed selection d
      (definition73RestrictFixedPhase d M source)
      (generalCutOutputPhaseMeasurableEquiv data wellFormed selection d
        (definition73RestrictStarPhase d M source)).1 =
      generalCutFixedPhase hp ha selection d source := by
  funext edge
  unfold generalCutFixedPhaseFromFree generalCutFixedPhase
  cases generalCutFixedEdgeEquiv hp ha selection edge with
  | inl original => rfl
  | inr block =>
      exact generalCutAnchorFreeStar_phase data wellFormed selection d source block.1

/-- The literal actual fixed-edge coordinates of the whole phase reader
therefore have no dependence on the fixed remainder's integrated variables. -/
theorem generalCutFixedPhaseFromFree_phaseReader (d : ℕ)
    (source : Definition73AllEdgePhaseConfiguration d M)
    (edge : Definition73FixedEdge Whole) :
    generalCutFixedPhaseFromFree data wellFormed selection d
      (definition73RestrictFixedPhase d M source)
      (generalCutOutputPhaseMeasurableEquiv data wellFormed selection d
        (definition73RestrictStarPhase d M source)).1 edge =
      generalCutPhaseReader hp ha selection d source edge.val := by
  rw [generalCutFixedPhaseFromFree_eq, generalCutPhaseReader_fixed]
  rfl

end
end Boltzmann.Molecule.MoleculeData.GeneralCutAnchorFree

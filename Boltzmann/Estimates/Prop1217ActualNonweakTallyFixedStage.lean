module

public import Boltzmann.Estimates.Prop1217ActualOutputStateMeasurability
public import Boltzmann.Molecule.Cutting.Prop1217
public import Boltzmann.Molecule.Cutting.Prop1218ActualOutputNoTwo
public import Boltzmann.Molecule.Cutting.Prop1218StageFourSecondFreePorts
public import Boltzmann.Molecule.Definition83GeneralCutOutputRegular
public import Boltzmann.Molecule.ActualCutClassReflection

/-!
# The actual historical fixed stage of one original tally

Calculate the false spine of the given chronological record. Each selected
piece is pulled back through the current literal atom decoder before the
actual cut is performed. Atom and port decoders, every physical coordinate
selector, signed clocks and splitting metadata are composed along that
same spine. No successful cut, embedding, source equality or independence
certificate is supplied to the tally producer.

The initial stage is the original data, including every original EMPTY.
Actual false cuts allocate their EMPTY components to the corresponding
exterior free output. This construction does not identify the whole
historical stage with a single direct false cut. The later B comparison
must restrict both outputs to their genuine atom-bearing components.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open MoleculeData.GeneralCutData

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Calculated data carried by the literal historical false spine.
The tally entry point below constructs every field; this structure is
never an additional source-law or successful-output input. -/
structure q164ActualFixedStageData (original : MoleculeData) (d : ℕ) where
  data : MoleculeData
  wf : data.WellFormed
  live : Finset original.incidence.Atom
  atomMap : data.incidence.Atom ↪ original.incidence.Atom
  portMap : data.incidence.Port ↪ original.incidence.Port
  atom_image : (Finset.univ.image atomMap : Finset original.incidence.Atom) = live
  port_range : ∀ p : original.incidence.Port,
    (∃ q : data.incidence.Port, portMap q = p) ↔ original.incidence.portAtom p ∈ live
  portAtom_map : ∀ p : data.incidence.Port,
    original.incidence.portAtom (portMap p) = atomMap (data.incidence.portAtom p)
  atomKind_map : ∀ a : data.incidence.Atom,
    data.incidence.atomKind a = original.incidence.atomKind (atomMap a)
  portSide_map : ∀ p : data.incidence.Port,
    data.incidence.portSide p = original.incidence.portSide (portMap p)
  serial_iff : ∀ p q : data.incidence.Port,
    data.incidence.SerialPortsAt p q ↔ original.incidence.SerialPortsAt (portMap p) (portMap q)
  bounds_eq : data.layers.bounds = original.layers.bounds
  atomLayer_value : ∀ a : data.incidence.Atom,
    (data.layers.atomLayer a).val = (original.layers.atomLayer (atomMap a)).val
  edgeRead : data.incidence.Edge → original.incidence.Edge
  edgeRead_sameMaximal : ∀ e f : data.incidence.Edge,
    data.incidence.SameMaximalOvSegment e f →
      original.incidence.SameMaximalOvSegment (edgeRead e) (edgeRead f)
  edgeRead_port : ∀ p : data.incidence.Port,
    original.incidence.SameMaximalOvSegment (edgeRead (data.incidence.portEdge p))
      (original.incidence.portEdge (portMap p))
  rawReader : Definition73AllEdgeRealAssociatedVariables d original.incidence →
    Definition73AllEdgeRealAssociatedVariables d data.incidence
  measurable_rawReader : Measurable rawReader
  rawReader_phase : ∀ state : Definition73AllEdgeRealAssociatedVariables d original.incidence,
    ∀ e : data.incidence.Edge, (rawReader state).1 e = state.1 (edgeRead e)
  rawReader_time : ∀ state : Definition73AllEdgeRealAssociatedVariables d original.incidence,
    ∀ a : data.incidence.Atom, (rawReader state).2 a = state.2 (atomMap a)
  splittingReader : original.incidence.SplittingData d → data.incidence.SplittingData d
  epsilon_read : ∀ D : original.incidence.SplittingData d, (splittingReader D).eps = D.eps
  state_self : ∀ D : original.incidence.SplittingData d,
    rawReader ((fun e => (D.x e, D.v e)), D.t) =
      ((fun e => ((splittingReader D).x e, (splittingReader D).v e)), (splittingReader D).t)
  physical_state_data : ∀ D : original.incidence.SplittingData d,
    ∀ state : Definition73AllEdgeRealAssociatedVariables d original.incidence,
      splittingReader (q1217PhysicalStateData D state) =
        q1217PhysicalStateData (splittingReader D) (rawReader state)

private def actual_output_original_edge (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool)
    (edge : (generalCutOutputData data wf selection side).incidence.Edge) : data.incidence.Edge :=
  ActualCutClassReflection.originalEdge wf.linePathWellFormed wf.parentAcyclic selection
    ((generalCutOutputRealization data wf selection side).edgeEquiv.symm edge).val

private theorem actual_output_original_edge_phase (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool) (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (edge : (generalCutOutputData data wf selection side).incidence.Edge) :
    (q1217ActualOutputState data wf selection side d state).1 edge =
      state.1 (actual_output_original_edge data wf selection side edge) := by
  exact ActualCutClassReflection.phaseReader_eq_original wf.linePathWellFormed
    wf.parentAcyclic selection
    ((generalCutOutputRealization data wf selection side).edgeEquiv.symm edge).val d state.1

private theorem actual_output_original_edge_sameMaximal
    (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool)
    (e f : (generalCutOutputData data wf selection side).incidence.Edge)
    (same : (generalCutOutputData data wf selection side).incidence.SameMaximalOvSegment e f) :
    data.incidence.SameMaximalOvSegment
      (actual_output_original_edge data wf selection side e)
      (actual_output_original_edge data wf selection side f) := by
  exact ActualCutClassReflection.originalEdge_sameClass wf.linePathWellFormed
    wf.parentAcyclic selection
    ((generalCutOutputRealization data wf selection side).sameMaximalOvSegment_reflect same)

private theorem actual_output_original_edge_port
    (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool)
    (p : (generalCutOutputData data wf selection side).incidence.Port) :
    data.incidence.SameMaximalOvSegment
      (actual_output_original_edge data wf selection side
        ((generalCutOutputData data wf selection side).incidence.portEdge p))
      (data.incidence.portEdge (generalCutOutputPortEquiv data wf selection side p).val) := by
  let R := generalCutOutputRealization data wf selection side
  let ports := generalCutOutputPortEquiv data wf selection side
  have incident : (R.edgeEquiv.symm
      ((generalCutOutputData data wf selection side).incidence.portEdge p)).val =
      (generalCutData data wf selection).incidence.portEdge (ports p).val := by
    have mapped := R.portEdge_map (R.portEquiv.symm p)
    rw [Equiv.apply_symm_apply] at mapped
    rw [mapped, Equiv.symm_apply_apply]
    rfl
  have classes := ActualCutClassReflection.originalEdge_class wf.linePathWellFormed
    wf.parentAcyclic selection
    (R.edgeEquiv.symm ((generalCutOutputData data wf selection side).incidence.portEdge p)).val
  have portClass : ActualCutClassReflection.originalClass wf.linePathWellFormed
      wf.parentAcyclic selection
      (R.edgeEquiv.symm ((generalCutOutputData data wf selection side).incidence.portEdge p)).val =
      data.incidence.maximalOvSegmentOf (data.incidence.portEdge (ports p).val) := by
    rw [incident]
    exact ActualCutClassReflection.originalClass_port
      wf.linePathWellFormed wf.parentAcyclic selection (ports p).val
  have complete := classes.trans portClass
  apply (data.incidence.maximalOvSegmentEdges_eq_iff _ _).mp
  exact congrArg Subtype.val complete

private theorem actual_output_atom_layer_value
    (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool)
    (a : (generalCutOutputData data wf selection side).incidence.Atom) :
    ((generalCutOutputData data wf selection side).layers.atomLayer a).val =
      (data.layers.atomLayer (generalCutOutputAtomEquiv data wf selection side a).val).val := by
  let R := generalCutOutputRealization data wf selection side
  have mapped := R.atomLayer_map (R.atomEquiv.symm a)
  rw [Equiv.apply_symm_apply] at mapped
  have value := congrArg (fun layer => layer.val) mapped
  have decoder : (R.atomEquiv.symm a).val =
      (generalCutOutputAtomEquiv data wf selection side a).val := rfl
  simpa only [AtomLayer.val_cast, generalCutData_atomLayer, decoder] using value

namespace q164ActualFixedStageData

/-- Start the historical calculation on the original data itself. -/
def initial (original : MoleculeData) (wf : original.WellFormed) (d : ℕ) :
    q164ActualFixedStageData original d where
  data := original
  wf := wf
  live := Finset.univ
  atomMap := Function.Embedding.refl _
  portMap := Function.Embedding.refl _
  atom_image := by
    change Finset.univ.image (id : original.incidence.Atom → original.incidence.Atom) = Finset.univ
    exact Finset.image_id
  port_range := by intro p; simp
  portAtom_map := by intro p; rfl
  atomKind_map := by intro a; rfl
  portSide_map := by intro p; rfl
  serial_iff := by intro p q; rfl
  bounds_eq := rfl
  atomLayer_value := by intro a; rfl
  edgeRead := id
  edgeRead_sameMaximal := by intro e f same; exact same
  edgeRead_port := by intro p; exact original.incidence.sameMaximalOvSegment_refl _
  rawReader := id
  measurable_rawReader := measurable_id
  rawReader_phase := by intro state e; rfl
  rawReader_time := by intro state a; rfl
  splittingReader := id
  epsilon_read := by intro D; rfl
  state_self := by intro D; rfl
  physical_state_data := by intro D state; rfl

/-- Perform one actual false cut, after pulling its original piece back
through the current literal atom injection. All fields are derived. -/
def next {original : MoleculeData} {d : ℕ}
    (stage : q164ActualFixedStageData original d) (A : Finset original.incidence.Atom) :
    q164ActualFixedStageData original d := by
  let selection : Finset stage.data.incidence.Atom :=
    Finset.univ.filter (fun a => stage.atomMap a ∈ A)
  let F := generalCutOutputData stage.data stage.wf selection false
  let wfF := generalCutOutputData_wellFormed stage.data stage.wf selection false
  let atoms := generalCutOutputAtomEquiv stage.data stage.wf selection false
  let ports := generalCutOutputPortEquiv stage.data stage.wf selection false
  let atomMap : F.incidence.Atom ↪ original.incidence.Atom :=
    { toFun := fun a => stage.atomMap (atoms a).val
      inj' := fun _ _ same => atoms.injective (Subtype.ext (stage.atomMap.injective same)) }
  let portMap : F.incidence.Port ↪ original.incidence.Port :=
    { toFun := fun p => stage.portMap (ports p).val
      inj' := fun _ _ same => ports.injective (Subtype.ext (stage.portMap.injective same)) }
  have literal := p1218_actual_output_literal_decoders stage.data stage.wf selection false
  let kinds := literal.1
  let owners := literal.2.1
  let sides := literal.2.2.2.1
  let serial := literal.2.2.2.2
  have image : (Finset.univ.image atomMap : Finset original.incidence.Atom) = stage.live \ A := by
    ext a
    constructor
    · intro member
      obtain ⟨b, _all, rfl⟩ := Finset.mem_image.mp member
      have live : atomMap b ∈ stage.live := by
        rw [← stage.atom_image]
        exact Finset.mem_image.mpr ⟨(atoms b).val, Finset.mem_univ _, rfl⟩
      have outside : atomMap b ∉ A := by
        have fixed : (atoms b).val ∉ selection := by simpa using (atoms b).property
        intro selected
        exact fixed (Finset.mem_filter.mpr ⟨Finset.mem_univ _, selected⟩)
      exact Finset.mem_sdiff.mpr ⟨live, outside⟩
    · intro member
      obtain ⟨live, outside⟩ := Finset.mem_sdiff.mp member
      rw [← stage.atom_image] at live
      obtain ⟨b, _all, same⟩ := Finset.mem_image.mp live
      have fixed : decide (b ∈ selection) = false := by simp [selection, same, outside]
      let retained := atoms.symm ⟨b, fixed⟩
      refine Finset.mem_image.mpr ⟨retained, Finset.mem_univ _, ?_⟩
      exact (congrArg (fun b => stage.atomMap b.val) (atoms.apply_symm_apply ⟨b, fixed⟩)).trans same
  have portRange (p : original.incidence.Port) :
      (∃ q : F.incidence.Port, portMap q = p) ↔ original.incidence.portAtom p ∈ stage.live \ A := by
    constructor
    · rintro ⟨q, rfl⟩
      have live := (stage.port_range (portMap q)).mp ⟨(ports q).val, rfl⟩
      have outside : original.incidence.portAtom (portMap q) ∉ A := by
        have fixed : stage.data.incidence.portAtom (ports q).val ∉ selection :=
          by simpa using (ports q).property
        intro selected
        apply fixed
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← stage.portAtom_map]
        exact selected
      exact Finset.mem_sdiff.mpr ⟨live, outside⟩
    · intro member
      obtain ⟨live, outside⟩ := Finset.mem_sdiff.mp member
      obtain ⟨q, same⟩ := (stage.port_range p).mpr live
      have owner : stage.atomMap (stage.data.incidence.portAtom q) =
          original.incidence.portAtom p :=
        (stage.portAtom_map q).symm.trans (congrArg original.incidence.portAtom same)
      have fixed : decide (stage.data.incidence.portAtom q ∈ selection) = false := by
        simp [selection, owner, outside]
      let retained := ports.symm ⟨q, fixed⟩
      exact ⟨retained,
        (congrArg (fun q => stage.portMap q.val) (ports.apply_symm_apply ⟨q, fixed⟩)).trans same⟩
  exact {
    data := F
    wf := wfF
    live := stage.live \ A
    atomMap := atomMap
    portMap := portMap
    atom_image := image
    port_range := portRange
    portAtom_map := by
      intro p
      exact (stage.portAtom_map (ports p).val).trans (congrArg stage.atomMap (owners p))
    atomKind_map := by
      intro a
      exact (kinds a).trans (stage.atomKind_map (atoms a).val)
    portSide_map := by
      intro p
      exact (sides p).trans (stage.portSide_map (ports p).val)
    serial_iff := by
      intro p q
      exact (serial p q).trans (stage.serial_iff (ports p).val (ports q).val)
    bounds_eq := stage.bounds_eq
    atomLayer_value := by
      intro a
      exact (actual_output_atom_layer_value stage.data stage.wf selection false a).trans
        (stage.atomLayer_value (atoms a).val)
    edgeRead := fun edge => stage.edgeRead (actual_output_original_edge stage.data stage.wf selection false edge)
    edgeRead_sameMaximal := by
      intro e f same
      exact stage.edgeRead_sameMaximal _ _
        (actual_output_original_edge_sameMaximal stage.data stage.wf selection false e f same)
    edgeRead_port := by
      intro p
      exact original.incidence.sameMaximalOvSegment_trans
        (stage.edgeRead_sameMaximal _ _
          (actual_output_original_edge_port stage.data stage.wf selection false p))
        (stage.edgeRead_port (ports p).val)
    rawReader := fun state => q1217ActualOutputState stage.data stage.wf selection false d (stage.rawReader state)
    measurable_rawReader :=
      (q1217_actual_output_state_measurable stage.data stage.wf selection false d).comp stage.measurable_rawReader
    rawReader_phase := by
      intro state edge
      exact (actual_output_original_edge_phase stage.data stage.wf selection false d
        (stage.rawReader state) edge).trans
          (stage.rawReader_phase state (actual_output_original_edge stage.data stage.wf selection false edge))
    rawReader_time := by
      intro state a
      exact stage.rawReader_time state (atoms a).val
    splittingReader := fun D => p1218_actual_output_splittingData stage.data stage.wf selection false
      (stage.splittingReader D)
    epsilon_read := by intro D; exact stage.epsilon_read D
    state_self := by
      intro D
      change q1217ActualOutputState stage.data stage.wf selection false d
        (stage.rawReader ((fun e => (D.x e, D.v e)), D.t)) = _
      rw [stage.state_self]
      exact q1217_actual_output_state_self stage.data stage.wf selection false (stage.splittingReader D)
    physical_state_data := by
      intro D state
      change p1218_actual_output_splittingData stage.data stage.wf selection false
        (stage.splittingReader (q1217PhysicalStateData D state)) = _
      rw [stage.physical_state_data]
      exact q1217_actual_output_physical_state_data stage.data stage.wf selection false
        (stage.splittingReader D) (stage.rawReader state) }

end q164ActualFixedStageData

private def stage_follow {original : MoleculeData} {d : ℕ}
    (stage : q164ActualFixedStageData original d)
    (steps : List (Finset original.incidence.Atom × Finset original.incidence.Atom)) :
    q164ActualFixedStageData original d :=
  steps.foldl (fun current entry => current.next entry.2) stage

private theorem stage_follow_live {original : MoleculeData} {d : ℕ}
    (stage : q164ActualFixedStageData original d)
    (steps : List (Finset original.incidence.Atom × Finset original.incidence.Atom)) :
    (stage_follow stage steps).live = original.incidence.proposition1217Remaining stage.live steps := by
  induction steps generalizing stage with
  | nil => rfl
  | cons entry rest ih => exact ih (stage.next entry.2)

private theorem stage_follow_regular_noTwo {original : MoleculeData} {d : ℕ}
    (stage : q164ActualFixedStageData original d)
    (steps : List (Finset original.incidence.Atom × Finset original.incidence.Atom))
    (regular : stage.data.incidence.IsRegular) (noTwo : stage.data.incidence.NoTwoOvSegments) :
    (stage_follow stage steps).data.incidence.IsRegular ∧
      (stage_follow stage steps).data.incidence.NoTwoOvSegments := by
  induction steps generalizing stage with
  | nil => exact ⟨regular, noTwo⟩
  | cons entry rest ih =>
      exact ih (stage.next entry.2)
        (generalCutOutputData_isRegular stage.data stage.wf
          (Finset.univ.filter (fun a => stage.atomMap a ∈ entry.2)) regular false)
        (p1218_actual_output_noTwoOvSegments stage.data stage.wf noTwo
          (Finset.univ.filter (fun a => stage.atomMap a ∈ entry.2)) false)

private theorem remaining_before_getElem {M : RawIncidence}
    (steps : List (Finset M.Atom × Finset M.Atom)) (start : Finset M.Atom)
    (chain : steps.IsChain (fun a b => b.1 = a.1 \ a.2))
    (head : ∀ sa ∈ steps.head?, sa.1 = start)
    (i : ℕ) (bound : i < steps.length) :
    M.proposition1217Remaining start (steps.take i) = (steps[i]).1 := by
  induction steps generalizing start i with
  | nil => simp only [List.length_nil] at bound; omega
  | cons sa rest ih =>
      obtain ⟨linked, tailChain⟩ := List.isChain_cons.mp chain
      cases i with
      | zero =>
          have first := head sa (by simp)
          simpa only [List.take_zero, proposition1217Remaining, List.foldl_nil,
            List.getElem_cons_zero] using first.symm
      | succ i =>
          have tailHead : ∀ sb ∈ rest.head?, sb.1 = start \ sa.2 := by
            intro sb member
            rw [← head sa (by simp)]
            exact linked sb member
          have tailBound : i < rest.length :=
            by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using bound
          have result := ih (start \ sa.2) tailChain tailHead i tailBound
          simpa only [List.take_succ_cons, proposition1217Remaining, List.foldl_cons,
            List.getElem_cons_succ] using result

/-- Compute the true false-prefix stage from the SAME tally record.
The empty prefix is the original data; count beyond the length simply
uses the complete chronological prefix, through List.take. -/
def q164ActualFixedStageOfTally {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (T : data.incidence.proposition1217Tally) (count : ℕ) : q164ActualFixedStageData data d :=
  stage_follow (q164ActualFixedStageData.initial data wf d) (T.steps.take count)

/-- At the actual recorded index, the calculated native atoms and ALL
their owned ports decode exactly to the original live carrier S. -/
theorem q164_actual_fixed_stage_recorded_carrier {d : ℕ}
    (data : MoleculeData) (wf : data.WellFormed)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (j : Fin T.steps.length) :
    let stage := q164ActualFixedStageOfTally (d := d) data wf T j.val
    stage.live = (T.steps.get j).1 ∧
      (Finset.univ.image stage.atomMap : Finset data.incidence.Atom) = (T.steps.get j).1 ∧
      (∀ p : data.incidence.Port,
        (∃ q : stage.data.incidence.Port, stage.portMap q = p) ↔
          data.incidence.portAtom p ∈ (T.steps.get j).1) := by
  intro stage
  have remaining := remaining_before_getElem T.steps T.start T.chain T.head j.val j.isLt
  have live : stage.live = (T.steps.get j).1 := by
    have actual := stage_follow_live (q164ActualFixedStageData.initial data wf d) (T.steps.take j.val)
    change stage.live = data.incidence.proposition1217Remaining Finset.univ (T.steps.take j.val) at actual
    rw [start] at remaining
    exact actual.trans (by simpa only [List.get_eq_getElem] using remaining)
  refine ⟨live, stage.atom_image.trans live, ?_⟩
  intro p
  exact (stage.port_range p).trans (by rw [live])

/-- The actual piece pulls back to exactly A at this same historical
stage. Containment A⊆S is produced by T.piece_subset, not supplied anew. -/
theorem q164_actual_fixed_stage_recorded_piece_image {d : ℕ}
    (data : MoleculeData) (wf : data.WellFormed)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (j : Fin T.steps.length) :
    let stage := q164ActualFixedStageOfTally (d := d) data wf T j.val
    let A := (T.steps.get j).2
    let selected := Finset.univ.filter (fun a : stage.data.incidence.Atom => stage.atomMap a ∈ A)
    selected.image stage.atomMap = A := by
  intro stage A selected
  have image := (q164_actual_fixed_stage_recorded_carrier (d := d) data wf T start j).2.1
  have contained : A ⊆ (T.steps.get j).1 :=
    T.piece_subset (T.steps.get j) (List.get_mem T.steps j)
  ext a
  constructor
  · intro member
    obtain ⟨b, selected, rfl⟩ := Finset.mem_image.mp member
    exact (Finset.mem_filter.mp selected).2
  · intro member
    have live : a ∈ Finset.univ.image stage.atomMap := by rw [image]; exact contained member
    obtain ⟨b, _all, same⟩ := Finset.mem_image.mp live
    exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, same.symm ▸ member⟩, same⟩

/-- Every calculated historical stage inherits actual regularity and
NoTwo from the original source through its real false cuts. -/
theorem q164_actual_fixed_stage_regular_noTwo {d : ℕ}
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (T : data.incidence.proposition1217Tally) (count : ℕ) :
    let stage := q164ActualFixedStageOfTally (d := d) data wf T count
    stage.data.incidence.IsRegular ∧ stage.data.incidence.NoTwoOvSegments :=
  stage_follow_regular_noTwo (q164ActualFixedStageData.initial data wf d)
    (T.steps.take count) regular noTwo

end
end Boltzmann.HardSphere

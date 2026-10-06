module

public import Boltzmann.Estimates.Prop1217ActualNonweakTallyBAtomicEdges
public import Boltzmann.Estimates.Prop1217ActualNonweakTallyFixedStageContact
public import Boltzmann.Molecule.Definition814GeneralCutRegularContactSupport

/-!
# SAME original contact phase and clock readers on the two actual B atoms

Both readers calculate their true cuts and then pull back to the genuine
atom-bearing canonical component. All original clocks are literal. The
port phase equality uses the actual original all-contact equations; it
is not an arbitrary phase identity, nor an independent native source law.
Since every atomic edge has a real port, the produced atomic edge map
and literal original port decoders identify every phase coordinate.

The final AE statement names only the independently constructed original
ActualNativeFreeSpine.actualSource and obtains its contact from the genuine
scheduled joint source. No canonical target/source map, physical endpoint
layer, internal-link Sym2 identification or integrated-input law follows
from the coordinate chart asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents
open OvSegment.GeneralCutLinePath OvSegment.GeneralCutRegularContactSupport

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private def selected_original_atom_equiv {original : MoleculeData} {d : ℕ}
    (stage : q164ActualFixedStageData original d) (A : Finset original.incidence.Atom)
    (inside : A ⊆ stage.live) :
    let B := Finset.univ.filter (fun a : stage.data.incidence.Atom => stage.atomMap a ∈ A)
    (generalCutOutputData stage.data stage.wf B true).incidence.Atom ≃
      {a : original.incidence.Atom // a ∈ A} := by
  let B := Finset.univ.filter (fun a : stage.data.incidence.Atom => stage.atomMap a ∈ A)
  let free := generalCutOutputData stage.data stage.wf B true
  let atoms := generalCutOutputAtomEquiv stage.data stage.wf B true
  let read : free.incidence.Atom → {a : original.incidence.Atom // a ∈ A} :=
    fun a => ⟨stage.atomMap (atoms a).val,
      (Finset.mem_filter.mp (of_decide_eq_true (atoms a).property)).2⟩
  apply Equiv.ofBijective read
  constructor
  · intro a b same
    apply atoms.injective
    apply Subtype.ext
    exact stage.atomMap.injective (congrArg Subtype.val same)
  · intro a
    have member : a.val ∈ Finset.univ.image stage.atomMap := by
      rw [stage.atom_image]
      exact inside a.property
    obtain ⟨b, _, decoded⟩ := Finset.mem_image.mp member
    have selected : b ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, decoded.symm ▸ a.property⟩
    let lifted := atoms.symm ⟨b, decide_eq_true selected⟩
    refine ⟨lifted, Subtype.ext ?_⟩
    exact (congrArg (fun b => stage.atomMap b.val)
      (atoms.apply_symm_apply ⟨b, decide_eq_true selected⟩)).trans decoded

private def direct_original_atom_equiv
    (data : MoleculeData) (wf : data.WellFormed)
    (S A : Finset data.incidence.Atom) (inside : A ⊆ S) :
    let current := generalCutOutputData data wf Sᶜ false
    let currentWf := generalCutOutputData_wellFormed data wf Sᶜ false
    let currentAtoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let B := Finset.univ.filter (fun a : current.incidence.Atom => (currentAtoms a).val ∈ A)
    (generalCutOutputData current currentWf B true).incidence.Atom ≃
      {a : data.incidence.Atom // a ∈ A} := by
  intro current currentWf currentAtoms B
  let free := generalCutOutputData current currentWf B true
  let freeAtoms := generalCutOutputAtomEquiv current currentWf B true
  let read : free.incidence.Atom → {a : data.incidence.Atom // a ∈ A} :=
    fun a => ⟨(currentAtoms (freeAtoms a).val).val,
      (Finset.mem_filter.mp (of_decide_eq_true (freeAtoms a).property)).2⟩
  apply Equiv.ofBijective read
  constructor
  · intro a b same
    apply freeAtoms.injective
    apply Subtype.ext
    apply currentAtoms.injective
    exact Subtype.ext (congrArg (fun a : {a : data.incidence.Atom // a ∈ A} => a.val) same)
  · intro a
    have held : decide (a.val ∈ Sᶜ) = false := by simpa using inside a.property
    let b := currentAtoms.symm ⟨a.val, held⟩
    have decoded : (currentAtoms b).val = a.val :=
      congrArg Subtype.val (currentAtoms.apply_symm_apply ⟨a.val, held⟩)
    have selected : b ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, decoded.symm ▸ a.property⟩
    let lifted := freeAtoms.symm ⟨b, decide_eq_true selected⟩
    refine ⟨lifted, Subtype.ext ?_⟩
    exact (congrArg (fun b => (currentAtoms b.val).val)
      (freeAtoms.apply_symm_apply ⟨b, decide_eq_true selected⟩)).trans decoded

private theorem actual_raw_port_phase {d : ℕ}
    (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (contact : ∀ atom : data.incidence.Atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (p : (generalCutOutputData data wf selection side).incidence.Port) :
    (q1217ActualOutputState data wf selection side d state).1
        ((generalCutOutputData data wf selection side).incidence.portEdge p) =
      state.1 (data.incidence.portEdge (generalCutOutputPortEquiv data wf selection side p).val) := by
  let F := generalCutOutputData data wf selection side
  let ports := generalCutOutputPortEquiv data wf selection side
  let r := generalCutOutputRealization data wf selection side
  have edgeRead : (generalCutOutputEdgeEquiv data wf selection side (F.incidence.portEdge p)).val =
      (generalCutIncidence wf.linePathWellFormed wf.parentAcyclic selection).portEdge (ports p).val := by
    change (r.edgeEquiv.symm (F.incidence.portEdge p)).val = _
    have mapped := r.portEdge_map (r.portEquiv.symm p)
    rw [Equiv.apply_symm_apply] at mapped
    rw [mapped, Equiv.symm_apply_apply]; rfl
  have sourceRead := congrFun (generalCutPhaseReader_port_function_of_regularContact
    wf.linePathWellFormed selection d wf.parentAcyclic presentations epsilon state contact) (ports p).val
  change OvSegment.GeneralCutPhaseReader.generalCutPhaseReader
    wf.linePathWellFormed wf.parentAcyclic selection d state.1
      (generalCutOutputEdgeEquiv data wf selection side (F.incidence.portEdge p)).val = _
  rw [edgeRead]
  exact sourceRead

namespace q164ActualBAtomicCarrier

variable {source : MoleculeData} {wf : source.WellFormed}

/-- Literal complete-component phase and signed-clock pullback. -/
def read {d : ℕ} (carrier : q164ActualBAtomicCarrier source wf)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    Definition73AllEdgeRealAssociatedVariables d carrier.data.incidence :=
  (ComponentRestrictionConstruction.canonicalComponentRestrictionRealization wf
    {source.incidence.moleculeComponentOfEdge carrier.bond}).pullbackAllEdgeRealAssociatedState state

/-- Actual coordinate projections supply measurability, without a source map premise. -/
theorem measurable_read {d : ℕ} (carrier : q164ActualBAtomicCarrier source wf) :
    Measurable (carrier.read (d := d)) := by
  let r := ComponentRestrictionConstruction.canonicalComponentRestrictionRealization wf
    {source.incidence.moleculeComponentOfEdge carrier.bond}
  apply Measurable.prodMk
  · apply measurable_pi_lambda
    intro edge
    exact (measurable_pi_apply (r.edgeEquiv.symm edge).val).comp measurable_fst
  · apply measurable_pi_lambda
    intro atom
    exact (measurable_pi_apply (r.atomEquiv.symm atom).val).comp measurable_snd

/-- Every incident target phase is the literal retained source-port phase. -/
theorem read_port {d : ℕ} (carrier : q164ActualBAtomicCarrier source wf)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (p : carrier.data.incidence.Port) :
    (carrier.read state).1 (carrier.data.incidence.portEdge p) =
      state.1 (source.incidence.portEdge (carrier.portEquiv p)) := by
  let r := ComponentRestrictionConstruction.canonicalComponentRestrictionRealization wf
    {source.incidence.moleculeComponentOfEdge carrier.bond}
  let old := r.portEquiv.symm p
  have edge := r.portEdge_map old
  rw [Equiv.apply_symm_apply] at edge
  change state.1 (r.edgeEquiv.symm (carrier.data.incidence.portEdge p)).val = _
  dsimp only [data, portEquiv]
  rw [edge, Equiv.symm_apply_apply]
  rfl

end q164ActualBAtomicCarrier

private def historical_atomic_original_atoms {d : ℕ}
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (noTwo : data.incidence.NoTwoOvSegments)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (j : Fin T.steps.length)
    (shape : data.incidence.PieceIsThirtyThreeB (T.steps.get j).1 (T.steps.get j).2) :
    let h := q164ActualHistoricalBAtomicCarrier (d := d) data wf regular noTwo T start j shape
    h.data.incidence.Atom ≃ {a : data.incidence.Atom // a ∈ (T.steps.get j).2} := by
  intro h
  let stage := q164ActualFixedStageOfTally (d := d) data wf T j.val
  have inside : (T.steps.get j).2 ⊆ stage.live := by
    rw [(q164_actual_fixed_stage_recorded_carrier (d := d) data wf T start j).1]
    exact T.piece_subset _ (List.get_mem T.steps j)
  exact h.atomEquiv.trans (selected_original_atom_equiv stage (T.steps.get j).2 inside)

private def direct_atomic_original_atoms
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (noTwo : data.incidence.NoTwoOvSegments)
    (T : data.incidence.proposition1217Tally) (_start : T.start = Finset.univ)
    (j : Fin T.steps.length)
    (shape : data.incidence.PieceIsThirtyThreeB (T.steps.get j).1 (T.steps.get j).2) :
    let f := q164ActualDirectBAtomicCarrier data wf regular noTwo
      (T.steps.get j).1 (T.steps.get j).2 (T.piece_subset _ (List.get_mem T.steps j)) shape
    f.data.incidence.Atom ≃ {a : data.incidence.Atom // a ∈ (T.steps.get j).2} := by
  intro f
  exact f.atomEquiv.trans (direct_original_atom_equiv data wf (T.steps.get j).1 (T.steps.get j).2
    (T.piece_subset _ (List.get_mem T.steps j)))

/-- SAME original atom decoder, from the historical atomic target to the
direct atomic target. No phase or source-law premise is used. -/
def q164ActualHistoricalDirectBAtomicAtomEquiv {d : ℕ}
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (noTwo : data.incidence.NoTwoOvSegments)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (j : Fin T.steps.length)
    (shape : data.incidence.PieceIsThirtyThreeB (T.steps.get j).1 (T.steps.get j).2) :
    let h := q164ActualHistoricalBAtomicCarrier (d := d) data wf regular noTwo T start j shape
    let f := q164ActualDirectBAtomicCarrier data wf regular noTwo
      (T.steps.get j).1 (T.steps.get j).2 (T.piece_subset _ (List.get_mem T.steps j)) shape
    h.data.incidence.Atom ≃ f.data.incidence.Atom :=
  (historical_atomic_original_atoms (d := d) data wf regular noTwo T start j shape).trans
    (direct_atomic_original_atoms data wf regular noTwo T start j shape).symm

/-- The historical actual fixed spine, actual free B cut and actual
canonical component reader, with every original EMPTY kept outside once. -/
def q164ActualHistoricalBAtomicReader {d : ℕ}
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (noTwo : data.incidence.NoTwoOvSegments)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (j : Fin T.steps.length)
    (shape : data.incidence.PieceIsThirtyThreeB (T.steps.get j).1 (T.steps.get j).2) :
    let h := q164ActualHistoricalBAtomicCarrier (d := d) data wf regular noTwo T start j shape
    Definition73AllEdgeRealAssociatedVariables d data.incidence →
      Definition73AllEdgeRealAssociatedVariables d h.data.incidence := by
  intro h
  let stage := q164ActualFixedStageOfTally (d := d) data wf T j.val
  let B := Finset.univ.filter (fun a : stage.data.incidence.Atom => stage.atomMap a ∈ (T.steps.get j).2)
  exact h.read ∘ q1217ActualOutputState stage.data stage.wf B true d ∘ stage.rawReader

/-- The literal direct false-complement/free cut, then its true atomic restriction. -/
def q164ActualDirectBAtomicReader {d : ℕ}
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (noTwo : data.incidence.NoTwoOvSegments)
    (T : data.incidence.proposition1217Tally) (_start : T.start = Finset.univ)
    (j : Fin T.steps.length)
    (shape : data.incidence.PieceIsThirtyThreeB (T.steps.get j).1 (T.steps.get j).2) :
    let f := q164ActualDirectBAtomicCarrier data wf regular noTwo
      (T.steps.get j).1 (T.steps.get j).2 (T.piece_subset _ (List.get_mem T.steps j)) shape
    Definition73AllEdgeRealAssociatedVariables d data.incidence →
      Definition73AllEdgeRealAssociatedVariables d f.data.incidence := by
  intro f
  let S := (T.steps.get j).1
  let A := (T.steps.get j).2
  let current := generalCutOutputData data wf Sᶜ false
  let currentWf := generalCutOutputData_wellFormed data wf Sᶜ false
  let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
  let B := Finset.univ.filter (fun a : current.incidence.Atom => (atoms a).val ∈ A)
  exact f.read ∘ q1217ActualOutputState current currentWf B true d ∘
    q1217ActualOutputState data wf Sᶜ false d

/-- Measurability of both actual atomic readers comes from their real finite
coordinate projections and the already produced historical stage reader. -/
theorem q164_actual_B_atomic_readers_measurable {d : ℕ}
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (noTwo : data.incidence.NoTwoOvSegments)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (j : Fin T.steps.length)
    (shape : data.incidence.PieceIsThirtyThreeB (T.steps.get j).1 (T.steps.get j).2) :
    Measurable (q164ActualHistoricalBAtomicReader (d := d) data wf regular noTwo T start j shape) ∧
      Measurable (q164ActualDirectBAtomicReader (d := d) data wf regular noTwo T start j shape) := by
  let stage := q164ActualFixedStageOfTally (d := d) data wf T j.val
  let B := Finset.univ.filter (fun a : stage.data.incidence.Atom => stage.atomMap a ∈ (T.steps.get j).2)
  let h := q164ActualHistoricalBAtomicCarrier (d := d) data wf regular noTwo T start j shape
  let S := (T.steps.get j).1
  let A := (T.steps.get j).2
  let current := generalCutOutputData data wf Sᶜ false
  let currentWf := generalCutOutputData_wellFormed data wf Sᶜ false
  let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
  let C := Finset.univ.filter (fun a : current.incidence.Atom => (atoms a).val ∈ A)
  let f := q164ActualDirectBAtomicCarrier data wf regular noTwo S A (T.piece_subset _ (List.get_mem T.steps j)) shape
  exact ⟨(h.measurable_read.comp (q1217_actual_output_state_measurable stage.data stage.wf B true d)).comp
      stage.measurable_rawReader,
    (f.measurable_read.comp (q1217_actual_output_state_measurable current currentWf C true d)).comp
      (q1217_actual_output_state_measurable data wf Sᶜ false d)⟩

/-- ALL signed clocks match at the same original atom, at every state. -/
theorem q164_actual_historical_direct_B_atomic_clock {d : ℕ}
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (noTwo : data.incidence.NoTwoOvSegments)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (j : Fin T.steps.length)
    (shape : data.incidence.PieceIsThirtyThreeB (T.steps.get j).1 (T.steps.get j).2)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    let h := q164ActualHistoricalBAtomicCarrier (d := d) data wf regular noTwo T start j shape
    ∀ a : h.data.incidence.Atom,
      (q164ActualDirectBAtomicReader (d := d) data wf regular noTwo T start j shape state).2
          (q164ActualHistoricalDirectBAtomicAtomEquiv (d := d) data wf regular noTwo T start j shape a) =
        (q164ActualHistoricalBAtomicReader (d := d) data wf regular noTwo T start j shape state).2 a := by
  intro h a
  let hAtoms := historical_atomic_original_atoms (d := d) data wf regular noTwo T start j shape
  let fAtoms := direct_atomic_original_atoms data wf regular noTwo T start j shape
  let atom := q164ActualHistoricalDirectBAtomicAtomEquiv (d := d) data wf regular noTwo T start j shape
  have decoded : (fAtoms (atom a)).val = (hAtoms a).val :=
    congrArg Subtype.val (fAtoms.apply_symm_apply (hAtoms a))
  have direct : (q164ActualDirectBAtomicReader (d := d) data wf regular noTwo T start j shape state).2
      (atom a) = state.2 (fAtoms (atom a)).val := rfl
  let stage := q164ActualFixedStageOfTally (d := d) data wf T j.val
  let B := Finset.univ.filter (fun a : stage.data.incidence.Atom => stage.atomMap a ∈ (T.steps.get j).2)
  let atoms := generalCutOutputAtomEquiv stage.data stage.wf B true
  have historical : (q164ActualHistoricalBAtomicReader (d := d) data wf regular noTwo T start j shape state).2 a =
      state.2 (hAtoms a).val :=
    stage.rawReader_time state (atoms (h.atomEquiv a)).val
  exact direct.trans ((congrArg state.2 decoded).trans historical.symm)

/-- Each genuine original all-contact point reads identical ALL atomic
edge phases under the calculated full atomic edge map. -/
theorem q164_actual_historical_direct_B_atomic_phase_on_contact {d : ℕ}
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (noTwo : data.incidence.NoTwoOvSegments)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (j : Fin T.steps.length)
    (shape : data.incidence.PieceIsThirtyThreeB (T.steps.get j).1 (T.steps.get j).2)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (contact : ∀ a : data.incidence.Atom,
      state ∈ (presentations a).definition73RegularContactStateSet epsilon) :
    let h := q164ActualHistoricalBAtomicCarrier (d := d) data wf regular noTwo T start j shape
    ∀ e : h.data.incidence.Edge,
      (q164ActualDirectBAtomicReader (d := d) data wf regular noTwo T start j shape state).1
          (q164ActualHistoricalDirectBAtomicEdgeEquiv (d := d) data wf regular noTwo T start j shape e) =
        (q164ActualHistoricalBAtomicReader (d := d) data wf regular noTwo T start j shape state).1 e := by
  intro h e
  let f := q164ActualDirectBAtomicCarrier data wf regular noTwo (T.steps.get j).1 (T.steps.get j).2
    (T.piece_subset _ (List.get_mem T.steps j)) shape
  let stage := q164ActualFixedStageOfTally (d := d) data wf T j.val
  let B := Finset.univ.filter (fun a : stage.data.incidence.Atom => stage.atomMap a ∈ (T.steps.get j).2)
  let hPorts := generalCutOutputPortEquiv stage.data stage.wf B true
  let S := (T.steps.get j).1
  let current := generalCutOutputData data wf Sᶜ false
  let currentWf := generalCutOutputData_wellFormed data wf Sᶜ false
  let cAtoms := generalCutOutputAtomEquiv data wf Sᶜ false
  let C := Finset.univ.filter (fun a : current.incidence.Atom => (cAtoms a).val ∈ (T.steps.get j).2)
  let fPorts := generalCutOutputPortEquiv current currentWf C true
  let wholePorts := q164ActualHistoricalDirectRecordedPortEquiv (d := d) data wf T start j
  let atomicPorts := q164ActualHistoricalDirectBAtomicPortEquiv (d := d) data wf regular noTwo T start j shape
  obtain ⟨p, rfl⟩ := (h.data.incidence.edge_ne_emptyEnd_iff_exists_port
    h.wellFormed.linePathWellFormed e).mp (h.atomicNoEmpty e)
  rw [q164_actual_historical_direct_B_atomic_edge_port (d := d) data wf regular noTwo T start j shape p]
  have stageContact := q164_actual_fixed_stage_contact_on_original_contact (d := d) data wf T j.val
    epsilon state presentations contact
  have stagePhase := q164_actual_fixed_stage_port_phase_on_original_contact (d := d) data wf T j.val
    epsilon state presentations contact (hPorts (h.portEquiv p)).val
  have historical := (h.read_port
      (q1217ActualOutputState stage.data stage.wf B true d (stage.rawReader state)) p).trans
    ((actual_raw_port_phase stage.data stage.wf B true epsilon (stage.rawReader state)
      stage.wf.definition73AtomBranchPresentationFamily stageContact (h.portEquiv p)).trans stagePhase)
  have currentContact := Section14CurrentFreeContact.fixedReader_regularContact data wf Sᶜ d epsilon state
    presentations currentWf.definition73AtomBranchPresentationFamily contact
  have direct := (f.read_port
      (q1217ActualOutputState current currentWf C true d
        (q1217ActualOutputState data wf Sᶜ false d state)) (atomicPorts p)).trans
    ((actual_raw_port_phase current currentWf C true epsilon
      (q1217ActualOutputState data wf Sᶜ false d state)
      currentWf.definition73AtomBranchPresentationFamily currentContact (f.portEquiv (atomicPorts p))).trans
      (actual_raw_port_phase data wf Sᶜ false epsilon state presentations contact
        (fPorts (f.portEquiv (atomicPorts p))).val))
  have portRead : f.portEquiv (atomicPorts p) = wholePorts (h.portEquiv p) :=
    f.portEquiv.apply_symm_apply (wholePorts (h.portEquiv p))
  rw [portRead,
    q164_actual_historical_direct_recorded_port_read (d := d) data wf T start j (h.portEquiv p)] at direct
  exact direct.trans historical.symm

/-- One common genuine original-source null set supplies every atomic
phase and clock square. This is not a target canonical-source map equality. -/
theorem q164_actual_historical_direct_B_atomic_source_ae_square {d : ℕ}
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (noTwo : data.incidence.NoTwoOvSegments)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (j : Fin T.steps.length)
    (shape : data.incidence.PieceIsThirtyThreeB (T.steps.get j).1 (T.steps.get j).2)
    (epsilon : ℝ) :
    let h := q164ActualHistoricalBAtomicCarrier (d := d) data wf regular noTwo T start j shape
    ∀ᵐ state ∂ActualNativeFreeSpine.actualSource data wf d epsilon,
      (∀ e : h.data.incidence.Edge,
        (q164ActualDirectBAtomicReader (d := d) data wf regular noTwo T start j shape state).1
            (q164ActualHistoricalDirectBAtomicEdgeEquiv (d := d) data wf regular noTwo T start j shape e) =
          (q164ActualHistoricalBAtomicReader (d := d) data wf regular noTwo T start j shape state).1 e) ∧
      (∀ a : h.data.incidence.Atom,
        (q164ActualDirectBAtomicReader (d := d) data wf regular noTwo T start j shape state).2
            (q164ActualHistoricalDirectBAtomicAtomEquiv (d := d) data wf regular noTwo T start j shape a) =
          (q164ActualHistoricalBAtomicReader (d := d) data wf regular noTwo T start j shape state).2 a) := by
  intro h
  filter_upwards [(ActualNativeFreeSpine.canonicalSchedule wf).ae_definition73ScheduledRegularJointMeasure_contact
    (d := d) wf.linePathWellFormed wf.definition73AtomBranchPresentationFamily epsilon] with state contact
  exact ⟨q164_actual_historical_direct_B_atomic_phase_on_contact (d := d) data wf regular noTwo T start j shape
      epsilon state wf.definition73AtomBranchPresentationFamily contact,
    q164_actual_historical_direct_B_atomic_clock (d := d) data wf regular noTwo T start j shape state⟩

end
end Boltzmann.HardSphere

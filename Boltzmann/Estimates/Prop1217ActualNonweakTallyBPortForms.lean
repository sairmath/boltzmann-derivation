module

public import Boltzmann.Estimates.Prop1217ActualNonweakTallyFixedStageGeometry
public import Boltzmann.Molecule.Cutting.Prop1218ActualFreePieceBond
public import Boltzmann.Molecule.Cutting.Prop1218ActualFreePieceForms
public import Boltzmann.Molecule.Cutting.Prop1218StageFourSecondFreeDegree

/-!
# Literal B-port correspondence for the actual historical and direct cuts

Calculate all selected owned ports from the same recorded S/A. Complete
C-port forms on the historical free output agree with the original raw
piece, using the produced fixed-stage live geometry. The direct twice-cut
output has the same forms through the genuine second-free correspondence;
original B plus NoTwo proves every selected atom is C, so no O exchange is
mistaken for a literal original port map.

These are actual carriers and complete bond/free/fixed forms. Endpoint
layers and inherited internal links, then canonical atomic dataiso/source
readers, still require their own proofs. No whole historical/direct iso or
source identification is asserted by port decoding alone.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem piece_bond_iff
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (S A : Finset M.Atom) (p : M.Port) :
    M.piecePortForm S A p = .bond ↔ M.SegmentIntact S (M.portEdge p) ∧
      ∃ a ∈ A, a ≠ M.portAtom p ∧ M.SeesAtom p a := by
  constructor
  · intro bond
    have intact := M.segmentIntact_of_piecePortForm_eq_bond bond
    refine ⟨intact, ?_⟩
    by_cases selected : M.SegmentIntact A (M.portEdge p)
    · have originalBond := (M.piecePortForm_of_inside intact selected).symm.trans bond
      obtain ⟨q, same, opposite⟩ := M.exists_other_port_of_bond path originalBond
      have onSegment : M.portAtom q ∈ M.segmentAtoms (M.portEdge p) :=
        same ▸ M.portAtom_mem_segmentAtoms q
      exact ⟨M.portAtom q, selected onSegment,
        M.portAtom_ne_of_bond_ports acyclic originalBond same opposite,
        M.seesAtom_of_bond_ports same opposite⟩
    · by_contra absent
      have free := M.piecePortForm_eq_free intact selected absent
      rw [free] at bond
      cases bond
  · rintro ⟨intact, a, member, different, sees⟩
    exact M.piecePortForm_eq_bond_of_seesAtom path intact member different sees

private theorem piece_fixed_iff {M : RawIncidence}
    (path : M.LinePathWellFormed) (regular : M.IsRegular)
    (S B : Finset M.Atom) (p : M.Port) (member : M.portAtom p ∈ B) :
    M.piecePortForm S B p = .nonemptyEnd .fixed ↔
      M.portForm S p = .nonemptyEnd .fixed := by
  have same : p ∈ M.fixedPiecePortsAt S B (M.portAtom p) ↔
      p ∈ M.fixedPortsIn S (M.portAtom p) := by
    rw [M.fixedPiecePortsAt_eq path regular member]
  simpa only [M.mem_fixedPiecePortsAt, M.mem_fixedPortsIn, true_and] using same

private theorem piece_not_empty {M : RawIncidence}
    (path : M.LinePathWellFormed) (S B : Finset M.Atom) (p : M.Port) :
    M.piecePortForm S B p ≠ .emptyEnd := by
  have original : M.edgeForm (M.portEdge p) ≠ .emptyEnd := by
    intro empty
    have zero := path.emptyEndArity _ empty
    have present : p ∈ M.portsOfEdge (M.portEdge p) := by simp [portsOfEdge]
    exact (Finset.card_ne_zero.mpr ⟨p, present⟩) zero
  unfold piecePortForm portForm
  split_ifs <;> simp_all

private theorem edgeForm_eq_of_incident_predicates (first second : EdgeForm)
    (firstNonempty : first ≠ .emptyEnd) (secondNonempty : second ≠ .emptyEnd)
    (bond : first = .bond ↔ second = .bond)
    (fixed : first = .nonemptyEnd .fixed ↔ second = .nonemptyEnd .fixed) : first = second := by
  cases first <;> cases second <;> simp_all
  rename_i s t
  cases s <;> cases t <;> simp_all

private theorem actual_port_form
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom)
    (port : (generalCutOutputData data wf A true).incidence.Port) :
    (generalCutOutputData data wf A true).incidence.edgeForm
        ((generalCutOutputData data wf A true).incidence.portEdge port) =
      data.incidence.piecePortForm Finset.univ A
        (generalCutOutputPortEquiv data wf A true port).val := by
  obtain ⟨_, _, forms, _, _⟩ := p1218_actual_output_literal_decoders data wf A true
  rw [forms]
  have selected := of_decide_eq_true
    (generalCutOutputPortEquiv data wf A true port).property
  exact (p1218_selectedCut_actual_port_form data.incidence wf.linePathWellFormed
    wf.parentAcyclic A selected).trans
      (CutComponent.piece_remainderOf_portForm data.incidence wf.linePathWellFormed
        wf.parentAcyclic regular Finset.univ A selected)

private theorem stage_C_piece_port_form {original : MoleculeData} {d : ℕ}
    (wf : original.WellFormed) (regular : original.incidence.IsRegular)
    (stage : q164ActualFixedStageData original d)
    (geometry : q164ActualFixedStageLiveGeometry stage)
    (B : Finset stage.data.incidence.Atom) (p : stage.data.incidence.Port)
    (member : stage.data.incidence.portAtom p ∈ B)
    (kind : original.incidence.atomKind (original.incidence.portAtom (stage.portMap p)) = .C) :
    stage.data.incidence.piecePortForm Finset.univ B p =
      original.incidence.piecePortForm stage.live (B.image stage.atomMap) (stage.portMap p) := by
  have oldMember : original.incidence.portAtom (stage.portMap p) ∈ B.image stage.atomMap := by
    rw [stage.portAtom_map]
    exact Finset.mem_image.mpr ⟨_, member, rfl⟩
  have bond : stage.data.incidence.piecePortForm Finset.univ B p = .bond ↔
      original.incidence.piecePortForm stage.live (B.image stage.atomMap) (stage.portMap p) = .bond := by
    rw [piece_bond_iff stage.wf.linePathWellFormed stage.wf.parentAcyclic,
      piece_bond_iff wf.linePathWellFormed wf.parentAcyclic]
    constructor
    · rintro ⟨intact, a, aMember, different, sees⟩
      have mapped := (geometry.liveGeometry ∅ p a).mp (by
        simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true] using ⟨intact, sees⟩)
      simp only [Finset.sdiff_empty] at mapped
      refine ⟨mapped.1, stage.atomMap a, Finset.mem_image.mpr ⟨a, aMember, rfl⟩, ?_, mapped.2⟩
      rw [stage.portAtom_map]
      exact fun same => different (stage.atomMap.injective same)
    · rintro ⟨intact, a, aMember, different, sees⟩
      obtain ⟨b, bMember, rfl⟩ := Finset.mem_image.mp aMember
      have mapped := (geometry.liveGeometry ∅ p b).mpr (by
        simpa only [Finset.sdiff_empty] using ⟨intact, sees⟩)
      simp only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true] at mapped
      refine ⟨mapped.1, b, bMember, ?_, mapped.2⟩
      intro same
      exact different ((congrArg stage.atomMap same).trans (stage.portAtom_map p).symm)
  have fixed : stage.data.incidence.piecePortForm Finset.univ B p = .nonemptyEnd .fixed ↔
      original.incidence.piecePortForm stage.live (B.image stage.atomMap) (stage.portMap p) = .nonemptyEnd .fixed := by
    rw [piece_fixed_iff stage.wf.linePathWellFormed geometry.regular _ _ _ member,
      piece_fixed_iff wf.linePathWellFormed regular _ _ _ oldMember]
    have actual := geometry.cFixedLater ∅ p (Finset.notMem_empty _) kind
    simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true, Finset.sdiff_empty] using actual
  exact edgeForm_eq_of_incident_predicates _ _
    (piece_not_empty stage.wf.linePathWellFormed _ _ p)
    (piece_not_empty wf.linePathWellFormed _ _ (stage.portMap p)) bond fixed

private def selectedOriginalPortEquiv {original : MoleculeData} {d : ℕ}
    (stage : q164ActualFixedStageData original d) (A : Finset original.incidence.Atom)
    (inside : A ⊆ stage.live) :
    let B := Finset.univ.filter (fun a : stage.data.incidence.Atom => stage.atomMap a ∈ A)
    (generalCutOutputData stage.data stage.wf B true).incidence.Port ≃
      {p : original.incidence.Port // original.incidence.portAtom p ∈ A} := by
  let B := Finset.univ.filter (fun a : stage.data.incidence.Atom => stage.atomMap a ∈ A)
  let free := generalCutOutputData stage.data stage.wf B true
  let ports := generalCutOutputPortEquiv stage.data stage.wf B true
  let read : free.incidence.Port → {p : original.incidence.Port // original.incidence.portAtom p ∈ A} :=
    fun p => ⟨stage.portMap (ports p).val, by
      rw [stage.portAtom_map]
      exact (Finset.mem_filter.mp (of_decide_eq_true (ports p).property)).2⟩
  apply Equiv.ofBijective read
  constructor
  · intro p q same
    apply ports.injective
    apply Subtype.ext
    apply stage.portMap.injective
    exact congrArg Subtype.val same
  · intro p
    obtain ⟨q, decoded⟩ := (stage.port_range p.val).mpr (inside p.property)
    have selected : stage.data.incidence.portAtom q ∈ B := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← stage.portAtom_map, decoded]
      exact p.property
    let lifted := ports.symm ⟨q, decide_eq_true selected⟩
    refine ⟨lifted, Subtype.ext ?_⟩
    exact (congrArg (fun q => stage.portMap q.val)
      (ports.apply_symm_apply ⟨q, decide_eq_true selected⟩)).trans decoded

/-- ALL actual free ports of the historical recorded piece are the
literal original owned ports of A. No port-fiber or embedding input is needed. -/
def q164ActualHistoricalRecordedPortEquiv {d : ℕ}
    (data : MoleculeData) (wf : data.WellFormed)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (j : Fin T.steps.length) :
    let stage := q164ActualFixedStageOfTally (d := d) data wf T j.val
    let B := Finset.univ.filter (fun a : stage.data.incidence.Atom => stage.atomMap a ∈ (T.steps.get j).2)
    (generalCutOutputData stage.data stage.wf B true).incidence.Port ≃
      {p : data.incidence.Port // data.incidence.portAtom p ∈ (T.steps.get j).2} := by
  let stage := q164ActualFixedStageOfTally (d := d) data wf T j.val
  have inside : (T.steps.get j).2 ⊆ stage.live := by
    rw [(q164_actual_fixed_stage_recorded_carrier (d := d) data wf T start j).1]
    exact T.piece_subset (T.steps.get j) (List.get_mem T.steps j)
  exact selectedOriginalPortEquiv stage (T.steps.get j).2 inside

/-- The forward historical port equivalence reads its literal original port. -/
theorem q164_actual_historical_recorded_port_read {d : ℕ}
    (data : MoleculeData) (wf : data.WellFormed)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (j : Fin T.steps.length) :
    let stage := q164ActualFixedStageOfTally (d := d) data wf T j.val
    let B := Finset.univ.filter (fun a : stage.data.incidence.Atom => stage.atomMap a ∈ (T.steps.get j).2)
    let ports := generalCutOutputPortEquiv stage.data stage.wf B true
    ∀ p : (generalCutOutputData stage.data stage.wf B true).incidence.Port,
      (q164ActualHistoricalRecordedPortEquiv (d := d) data wf T start j p).val =
        stage.portMap (ports p).val := by
  intro stage B ports p
  simp only [q164ActualHistoricalRecordedPortEquiv, selectedOriginalPortEquiv,
    Equiv.ofBijective_apply]
  rfl

/-- The same complete original owned-port carrier for the direct
false-complement then free cut; original EMPTY stay outside this port carrier. -/
def q164ActualDirectRecordedPortEquiv
    (data : MoleculeData) (wf : data.WellFormed)
    (S A : Finset data.incidence.Atom) (inside : A ⊆ S) :
    let current := generalCutOutputData data wf Sᶜ false
    let currentWf := generalCutOutputData_wellFormed data wf Sᶜ false
    let currentAtoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let B := Finset.univ.filter (fun a : current.incidence.Atom => (currentAtoms a).val ∈ A)
    (generalCutOutputData current currentWf B true).incidence.Port ≃
      {p : data.incidence.Port // data.incidence.portAtom p ∈ A} := by
  let current := generalCutOutputData data wf Sᶜ false
  let currentWf := generalCutOutputData_wellFormed data wf Sᶜ false
  let currentAtoms := generalCutOutputAtomEquiv data wf Sᶜ false
  let currentPorts := generalCutOutputPortEquiv data wf Sᶜ false
  let B := Finset.univ.filter (fun a : current.incidence.Atom => (currentAtoms a).val ∈ A)
  let free := generalCutOutputData current currentWf B true
  let freePorts := generalCutOutputPortEquiv current currentWf B true
  have owners := (p1218_actual_output_literal_decoders data wf Sᶜ false).2.1
  let read : free.incidence.Port → {p : data.incidence.Port // data.incidence.portAtom p ∈ A} :=
    fun p => ⟨(currentPorts (freePorts p).val).val, by
      rw [owners]
      exact (Finset.mem_filter.mp (of_decide_eq_true (freePorts p).property)).2⟩
  apply Equiv.ofBijective read
  constructor
  · intro p q same
    apply freePorts.injective
    apply Subtype.ext
    apply currentPorts.injective
    apply Subtype.ext
    exact congrArg (fun r : {p : data.incidence.Port // data.incidence.portAtom p ∈ A} =>
      r.val) same
  · intro p
    have held : decide (data.incidence.portAtom p.val ∈ Sᶜ) = false := by
      simpa only [Finset.mem_compl, decide_eq_false_iff_not, not_not] using inside p.property
    let q := currentPorts.symm ⟨p.val, held⟩
    have qRead : (currentPorts q).val = p.val :=
      congrArg Subtype.val (currentPorts.apply_symm_apply ⟨p.val, held⟩)
    have selected : current.incidence.portAtom q ∈ B := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← owners, qRead]
      exact p.property
    let lifted := freePorts.symm ⟨q, decide_eq_true selected⟩
    refine ⟨lifted, Subtype.ext ?_⟩
    exact (congrArg (fun q => (currentPorts q.val).val)
      (freePorts.apply_symm_apply ⟨q, decide_eq_true selected⟩)).trans qRead

/-- The forward direct port equivalence reads through both actual cuts. -/
theorem q164_actual_direct_recorded_port_read
    (data : MoleculeData) (wf : data.WellFormed)
    (S A : Finset data.incidence.Atom) (inside : A ⊆ S) :
    let current := generalCutOutputData data wf Sᶜ false
    let currentWf := generalCutOutputData_wellFormed data wf Sᶜ false
    let currentAtoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let currentPorts := generalCutOutputPortEquiv data wf Sᶜ false
    let B := Finset.univ.filter (fun a : current.incidence.Atom => (currentAtoms a).val ∈ A)
    let freePorts := generalCutOutputPortEquiv current currentWf B true
    ∀ p : (generalCutOutputData current currentWf B true).incidence.Port,
      (q164ActualDirectRecordedPortEquiv data wf S A inside p).val =
        (currentPorts (freePorts p).val).val := by
  intro current currentWf currentAtoms currentPorts B freePorts p
  simp only [q164ActualDirectRecordedPortEquiv, Equiv.ofBijective_apply]
  rfl

/-- The exact original port decoders give a calculated historical/direct
port bijection for one SAME recorded step. This is not yet a dataiso. -/
def q164ActualHistoricalDirectRecordedPortEquiv {d : ℕ}
    (data : MoleculeData) (wf : data.WellFormed)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (j : Fin T.steps.length) :
    let stage := q164ActualFixedStageOfTally (d := d) data wf T j.val
    let B := Finset.univ.filter (fun a : stage.data.incidence.Atom => stage.atomMap a ∈ (T.steps.get j).2)
    let current := generalCutOutputData data wf (T.steps.get j).1ᶜ false
    let currentWf := generalCutOutputData_wellFormed data wf (T.steps.get j).1ᶜ false
    let currentAtoms := generalCutOutputAtomEquiv data wf (T.steps.get j).1ᶜ false
    let C := Finset.univ.filter (fun a : current.incidence.Atom => (currentAtoms a).val ∈ (T.steps.get j).2)
    (generalCutOutputData stage.data stage.wf B true).incidence.Port ≃
      (generalCutOutputData current currentWf C true).incidence.Port :=
  (q164ActualHistoricalRecordedPortEquiv (d := d) data wf T start j).trans
    (q164ActualDirectRecordedPortEquiv data wf (T.steps.get j).1 (T.steps.get j).2
      (T.piece_subset _ (List.get_mem T.steps j))).symm

/-- The computed port bijection retains its original decoder literally. -/
theorem q164_actual_historical_direct_recorded_port_read {d : ℕ}
    (data : MoleculeData) (wf : data.WellFormed)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (j : Fin T.steps.length) :
    let stage := q164ActualFixedStageOfTally (d := d) data wf T j.val
    let B := Finset.univ.filter (fun a : stage.data.incidence.Atom => stage.atomMap a ∈ (T.steps.get j).2)
    let H := generalCutOutputData stage.data stage.wf B true
    let hPorts := generalCutOutputPortEquiv stage.data stage.wf B true
    let current := generalCutOutputData data wf (T.steps.get j).1ᶜ false
    let currentWf := generalCutOutputData_wellFormed data wf (T.steps.get j).1ᶜ false
    let currentAtoms := generalCutOutputAtomEquiv data wf (T.steps.get j).1ᶜ false
    let currentPorts := generalCutOutputPortEquiv data wf (T.steps.get j).1ᶜ false
    let C := Finset.univ.filter (fun a : current.incidence.Atom => (currentAtoms a).val ∈ (T.steps.get j).2)
    let dPorts := generalCutOutputPortEquiv current currentWf C true
    ∀ p : H.incidence.Port,
      (currentPorts (dPorts (q164ActualHistoricalDirectRecordedPortEquiv (d := d) data wf T start j p)).val).val =
        stage.portMap (hPorts p).val := by
  intro stage B H hPorts current currentWf currentAtoms currentPorts C dPorts p
  let hEquiv := q164ActualHistoricalRecordedPortEquiv (d := d) data wf T start j
  let dEquiv := q164ActualDirectRecordedPortEquiv data wf (T.steps.get j).1 (T.steps.get j).2
    (T.piece_subset _ (List.get_mem T.steps j))
  calc
    _ = (dEquiv (q164ActualHistoricalDirectRecordedPortEquiv (d := d) data wf T start j p)).val :=
      (q164_actual_direct_recorded_port_read data wf (T.steps.get j).1 (T.steps.get j).2
        (T.piece_subset _ (List.get_mem T.steps j)) _).symm
    _ = (hEquiv p).val := by
      change (dEquiv (dEquiv.symm (hEquiv p))).val = (hEquiv p).val
      exact congrArg Subtype.val (dEquiv.apply_symm_apply (hEquiv p))
    _ = stage.portMap (hPorts p).val :=
      q164_actual_historical_recorded_port_read (d := d) data wf T start j p

/-- Complete port forms of the genuine historical free B cut agree with
the SAME raw original S/A, including fixed/free status. -/
theorem q164_actual_historical_B_free_port_form {d : ℕ}
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (noTwo : data.incidence.NoTwoOvSegments)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (j : Fin T.steps.length)
    (shape : data.incidence.PieceIsThirtyThreeB (T.steps.get j).1 (T.steps.get j).2) :
    let stage := q164ActualFixedStageOfTally (d := d) data wf T j.val
    let B := Finset.univ.filter (fun a : stage.data.incidence.Atom => stage.atomMap a ∈ (T.steps.get j).2)
    let free := generalCutOutputData stage.data stage.wf B true
    let ports := generalCutOutputPortEquiv stage.data stage.wf B true
    ∀ p : free.incidence.Port,
      free.incidence.edgeForm (free.incidence.portEdge p) =
        data.incidence.piecePortForm (T.steps.get j).1 (T.steps.get j).2
          (stage.portMap (ports p).val) := by
  intro stage B free ports p
  have member : stage.data.incidence.portAtom (ports p).val ∈ B := of_decide_eq_true (ports p).property
  have originalMember : data.incidence.portAtom (stage.portMap (ports p).val) ∈ (T.steps.get j).2 := by
    rw [stage.portAtom_map]
    exact (Finset.mem_filter.mp member).2
  have kind := p1218_thirtyThreeB_atoms_C wf.linePathWellFormed wf.parentAcyclic regular noTwo
    shape _ originalMember
  have geometry : q164ActualFixedStageLiveGeometry stage :=
    q164_actual_fixed_stage_live_geometry (d := d) data wf regular T j.val
  have form := (actual_port_form stage.data stage.wf geometry.regular B p).trans
    (stage_C_piece_port_form wf regular stage geometry B (ports p).val member kind)
  rw [(q164_actual_fixed_stage_recorded_carrier (d := d) data wf T start j).1,
    q164_actual_fixed_stage_recorded_piece_image (d := d) data wf T start j] at form
  exact form

/-- The direct false-complement then free B cut also reads the exact
literal original port form; B+NoTwo supplies the C qualification internally. -/
theorem q164_actual_direct_B_free_port_form
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (noTwo : data.incidence.NoTwoOvSegments)
    (S A : Finset data.incidence.Atom) (inside : A ⊆ S)
    (shape : data.incidence.PieceIsThirtyThreeB S A) :
    let current := generalCutOutputData data wf Sᶜ false
    let currentWf := generalCutOutputData_wellFormed data wf Sᶜ false
    let currentAtoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let currentPorts := generalCutOutputPortEquiv data wf Sᶜ false
    let B := Finset.univ.filter (fun a : current.incidence.Atom => (currentAtoms a).val ∈ A)
    let free := generalCutOutputData current currentWf B true
    let freePorts := generalCutOutputPortEquiv current currentWf B true
    ∀ p : free.incidence.Port,
      free.incidence.edgeForm (free.incidence.portEdge p) =
        data.incidence.piecePortForm S A (currentPorts (freePorts p).val).val := by
  intro current currentWf currentAtoms currentPorts B free freePorts p
  obtain ⟨atoms, ports, _read, _kinds, _owners, forms, cRead, _intact, _serial⟩ :=
    p1218_stageFour_second_free_port_correspondence data wf regular S A inside
  have member : current.incidence.portAtom (freePorts p).val ∈ B :=
    of_decide_eq_true (freePorts p).property
  obtain ⟨_, owners, _, _, _⟩ := p1218_actual_output_literal_decoders data wf Sᶜ false
  have originalMember : data.incidence.portAtom (currentPorts (freePorts p).val).val ∈ A := by
    rw [owners]
    exact (Finset.mem_filter.mp member).2
  have kind := p1218_thirtyThreeB_atoms_C wf.linePathWellFormed wf.parentAcyclic regular noTwo
    shape _ originalMember
  have literal := (cRead p kind).1
  have form := (forms p).trans (CutComponent.piece_remainderOf_portForm data.incidence
    wf.linePathWellFormed wf.parentAcyclic regular S A (ports p).property)
  rwa [literal] at form

/-- Every bond/free/fixed port form is preserved by the actual calculated
historical/direct B-port bijection of this same T entry. -/
theorem q164_actual_historical_direct_recorded_B_port_forms {d : ℕ}
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (noTwo : data.incidence.NoTwoOvSegments)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (j : Fin T.steps.length)
    (shape : data.incidence.PieceIsThirtyThreeB (T.steps.get j).1 (T.steps.get j).2) :
    let stage := q164ActualFixedStageOfTally (d := d) data wf T j.val
    let B := Finset.univ.filter (fun a : stage.data.incidence.Atom => stage.atomMap a ∈ (T.steps.get j).2)
    let H := generalCutOutputData stage.data stage.wf B true
    let current := generalCutOutputData data wf (T.steps.get j).1ᶜ false
    let currentWf := generalCutOutputData_wellFormed data wf (T.steps.get j).1ᶜ false
    let currentAtoms := generalCutOutputAtomEquiv data wf (T.steps.get j).1ᶜ false
    let C := Finset.univ.filter (fun a : current.incidence.Atom => (currentAtoms a).val ∈ (T.steps.get j).2)
    let F := generalCutOutputData current currentWf C true
    ∀ p : H.incidence.Port,
      F.incidence.edgeForm (F.incidence.portEdge
        (q164ActualHistoricalDirectRecordedPortEquiv (d := d) data wf T start j p)) =
        H.incidence.edgeForm (H.incidence.portEdge p) := by
  intro stage B H current currentWf currentAtoms C F p
  have direct := q164_actual_direct_B_free_port_form data wf regular noTwo (T.steps.get j).1
    (T.steps.get j).2 (T.piece_subset _ (List.get_mem T.steps j)) shape
    (q164ActualHistoricalDirectRecordedPortEquiv (d := d) data wf T start j p)
  have historical := q164_actual_historical_B_free_port_form (d := d) data wf regular noTwo T start j shape p
  rw [q164_actual_historical_direct_recorded_port_read (d := d) data wf T start j p] at direct
  exact direct.trans historical.symm

end
end Boltzmann.HardSphere

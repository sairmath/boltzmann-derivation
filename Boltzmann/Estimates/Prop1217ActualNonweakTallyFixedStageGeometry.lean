module

public import Boltzmann.Estimates.Prop1217ActualNonweakTallyFixedStage
public import Boltzmann.Estimates.Prop1217ActualFixedBondShapes
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedLaterGeometry
public import Boltzmann.Molecule.Cutting.Prop1218LowerGoodThirtyThreeB

/-!
# Later live geometry on one actual historical fixed spine

Each false cut transports intact visibility, later degrees and the literal
C-port fixed predicate. Compose those genuine laws along the SAME tally
record, with original deletion masks pulled back through the calculated
atom map. These are geometric conclusions, without a successful current
shape or source-law premise. The later mask is needed for the erased-atom
test distinguishing ThirtyThreeA and ThirtyThreeB.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- True geometric outputs of the chronological fixed-stage producer.
This record is produced below, and is not a requested source success input. -/
structure q164ActualFixedStageLiveGeometry {original : MoleculeData} {d : ℕ}
    (stage : q164ActualFixedStageData original d) : Prop where
  regular : stage.data.incidence.IsRegular
  degreeLater : ∀ (D : Finset original.incidence.Atom) (a : stage.data.incidence.Atom),
    stage.atomMap a ∉ D →
      stage.data.incidence.degreeIn
          (Finset.univ.filter (fun b => stage.atomMap b ∉ D)) a =
        original.incidence.degreeIn (stage.live \ D) (stage.atomMap a)
  liveGeometry : ∀ (D : Finset original.incidence.Atom)
    (p : stage.data.incidence.Port) (a : stage.data.incidence.Atom),
    (stage.data.incidence.SegmentIntact
        (Finset.univ.filter (fun b => stage.atomMap b ∉ D)) (stage.data.incidence.portEdge p) ∧
      stage.data.incidence.SeesAtom p a) ↔
      (original.incidence.SegmentIntact (stage.live \ D)
          (original.incidence.portEdge (stage.portMap p)) ∧
        original.incidence.SeesAtom (stage.portMap p) (stage.atomMap a))
  cFixedLater : ∀ (D : Finset original.incidence.Atom) (p : stage.data.incidence.Port),
    original.incidence.portAtom (stage.portMap p) ∉ D →
    original.incidence.atomKind (original.incidence.portAtom (stage.portMap p)) = .C →
      (stage.data.incidence.portForm
          (Finset.univ.filter (fun b => stage.atomMap b ∉ D)) p = .nonemptyEnd .fixed ↔
        original.incidence.portForm (stage.live \ D) (stage.portMap p) = .nonemptyEnd .fixed)

private theorem initial_live_geometry (data : MoleculeData) (wf : data.WellFormed)
    (d : ℕ) (regular : data.incidence.IsRegular) :
    q164ActualFixedStageLiveGeometry (q164ActualFixedStageData.initial data wf d) := by
  have state (D : Finset data.incidence.Atom) :
      (Finset.univ.filter (fun a : data.incidence.Atom => a ∉ D)) = Finset.univ \ D := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  refine ⟨regular, ?_, ?_, ?_⟩
  · intro D a _outside
    change data.incidence.degreeIn (Finset.univ.filter (fun b => b ∉ D)) a =
      data.incidence.degreeIn (Finset.univ \ D) a
    rw [state]
  · intro D p a
    dsimp only [q164ActualFixedStageData.initial] at p a ⊢
    change (data.incidence.SegmentIntact (Finset.univ.filter (fun b => b ∉ D))
      (data.incidence.portEdge p) ∧ data.incidence.SeesAtom p a) ↔
        (data.incidence.SegmentIntact (Finset.univ \ D) (data.incidence.portEdge p) ∧
          data.incidence.SeesAtom p a)
    exact (congrArg (fun V : Finset data.incidence.Atom =>
      data.incidence.SegmentIntact V (data.incidence.portEdge p) ∧
        data.incidence.SeesAtom p a) (state D)).to_iff
  · intro D p _outside _kind
    change (data.incidence.portForm (Finset.univ.filter (fun b => b ∉ D)) p =
      .nonemptyEnd .fixed ↔ data.incidence.portForm (Finset.univ \ D) p = .nonemptyEnd .fixed)
    rw [state]

private theorem next_live_geometry {original : MoleculeData} {d : ℕ}
    (stage : q164ActualFixedStageData original d) (A : Finset original.incidence.Atom)
    (geometry : q164ActualFixedStageLiveGeometry stage) :
    q164ActualFixedStageLiveGeometry (stage.next A) := by
  let selection : Finset stage.data.incidence.Atom :=
    Finset.univ.filter (fun a => stage.atomMap a ∈ A)
  let F := generalCutOutputData stage.data stage.wf selection false
  let atoms := generalCutOutputAtomEquiv stage.data stage.wf selection false
  let ports := generalCutOutputPortEquiv stage.data stage.wf selection false
  have originalState (D : Finset original.incidence.Atom) :
      stage.live \ (A ∪ D) = (stage.live \ A) \ D := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  have sourceState (D : Finset original.incidence.Atom) :
      selectionᶜ \ (Finset.univ.filter (fun a => stage.atomMap a ∈ D)) =
        Finset.univ.filter (fun a => stage.atomMap a ∉ A ∪ D) := by
    ext a
    simp only [selection, Finset.mem_sdiff, Finset.mem_compl, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_union]
    tauto
  have childState (D : Finset original.incidence.Atom) :
      (Finset.univ.filter (fun a : F.incidence.Atom =>
        (atoms a).val ∉ Finset.univ.filter (fun b => stage.atomMap b ∈ D))) =
      Finset.univ.filter (fun a : F.incidence.Atom => stage.atomMap (atoms a).val ∉ D) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨generalCutOutputData_isRegular stage.data stage.wf selection geometry.regular false,
    ?_, ?_, ?_⟩
  · intro D a outside
    let law (cut : Finset stage.data.incidence.Atom) : Prop :=
      let child := generalCutOutputData stage.data stage.wf cut false
      let decode := generalCutOutputAtomEquiv stage.data stage.wf cut false
      ∀ b : child.incidence.Atom,
        (decode b).val ∉ Finset.univ.filter (fun c => stage.atomMap c ∈ D) →
        child.incidence.degreeIn
            (Finset.univ.filter (fun c =>
              (decode c).val ∉ Finset.univ.filter (fun e => stage.atomMap e ∈ D))) b =
          stage.data.incidence.degreeIn
            (selectionᶜ \ (Finset.univ.filter (fun c => stage.atomMap c ∈ D))) (decode b).val
    have raw : law selectionᶜᶜ :=
      p1218_actual_fixed_degree_sdiff stage.data stage.wf geometry.regular
      selectionᶜ (Finset.univ.filter (fun b => stage.atomMap b ∈ D))
    have actual : law selection := Eq.mp (congrArg law (compl_compl selection)) raw
    change stage.atomMap (atoms a).val ∉ D at outside
    have survives : (atoms a).val ∉ Finset.univ.filter (fun b => stage.atomMap b ∈ D) := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using outside
    have mapped := actual a survives
    rw [sourceState, childState] at mapped
    have notSelected : stage.atomMap (atoms a).val ∉ A := by
      have fixed : (atoms a).val ∉ selection := by simpa using (atoms a).property
      simpa only [selection, Finset.mem_filter, Finset.mem_univ, true_and] using fixed
    have later := geometry.degreeLater (A ∪ D) (atoms a).val
      (by simp only [Finset.mem_union, not_or]; exact ⟨notSelected, outside⟩)
    rw [originalState] at later
    exact mapped.trans later
  · intro D p a
    let law (cut : Finset stage.data.incidence.Atom) : Prop :=
      let child := generalCutOutputData stage.data stage.wf cut false
      let decodeAtom := generalCutOutputAtomEquiv stage.data stage.wf cut false
      let decodePort := generalCutOutputPortEquiv stage.data stage.wf cut false
      let V := Finset.univ.filter (fun b : child.incidence.Atom =>
        (decodeAtom b).val ∉ Finset.univ.filter (fun c => stage.atomMap c ∈ D))
      ∀ (q : child.incidence.Port) (b : child.incidence.Atom),
        (child.incidence.SegmentIntact V (child.incidence.portEdge q) ∧
          child.incidence.SeesAtom q b) ↔
        (stage.data.incidence.SegmentIntact
            (selectionᶜ \ (Finset.univ.filter (fun c => stage.atomMap c ∈ D)))
            (stage.data.incidence.portEdge (decodePort q).val) ∧
          stage.data.incidence.SeesAtom (decodePort q).val (decodeAtom b).val)
    have raw : law selectionᶜᶜ :=
      q1217_actual_fixed_live_geometry stage.data stage.wf geometry.regular
      selectionᶜ (Finset.univ.filter (fun b => stage.atomMap b ∈ D))
    have actual : law selection := Eq.mp (congrArg law (compl_compl selection)) raw
    have mapped := actual p a
    rw [sourceState, childState] at mapped
    have later := geometry.liveGeometry (A ∪ D) (ports p).val (atoms a).val
    rw [originalState] at later
    exact mapped.trans later
  · intro D p outside kind
    let law (cut : Finset stage.data.incidence.Atom) : Prop :=
      let child := generalCutOutputData stage.data stage.wf cut false
      let decodeAtom := generalCutOutputAtomEquiv stage.data stage.wf cut false
      let decodePort := generalCutOutputPortEquiv stage.data stage.wf cut false
      ∀ q : child.incidence.Port,
        stage.data.incidence.portAtom (decodePort q).val ∉
          Finset.univ.filter (fun c => stage.atomMap c ∈ D) →
        stage.data.incidence.atomKind (stage.data.incidence.portAtom (decodePort q).val) = .C →
        (child.incidence.portForm
            (Finset.univ.filter (fun b : child.incidence.Atom =>
              (decodeAtom b).val ∉ Finset.univ.filter (fun c => stage.atomMap c ∈ D))) q =
            .nonemptyEnd .fixed ↔
          stage.data.incidence.portForm
            (selectionᶜ \ (Finset.univ.filter (fun c => stage.atomMap c ∈ D)))
            (decodePort q).val = .nonemptyEnd .fixed)
    have raw : law selectionᶜᶜ :=
      p1218_actual_fixed_cPort_fixed_sdiff_iff stage.data stage.wf
      selectionᶜ (Finset.univ.filter (fun b => stage.atomMap b ∈ D))
    have actual : law selection := Eq.mp (congrArg law (compl_compl selection)) raw
    have owner := stage.portAtom_map (ports p).val
    have survives : stage.data.incidence.portAtom (ports p).val ∉
        Finset.univ.filter (fun b => stage.atomMap b ∈ D) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [← owner]
    have nativeKind : stage.data.incidence.atomKind (stage.data.incidence.portAtom (ports p).val) = .C := by
      rw [stage.atomKind_map, ← owner]
      exact kind
    have mapped := actual p survives nativeKind
    rw [sourceState, childState] at mapped
    have notSelected : original.incidence.portAtom (stage.portMap (ports p).val) ∉ A := by
      have fixed : stage.data.incidence.portAtom (ports p).val ∉ selection :=
        by simpa using (ports p).property
      have outsideA : stage.atomMap (stage.data.incidence.portAtom (ports p).val) ∉ A := by
        simpa only [selection, Finset.mem_filter, Finset.mem_univ, true_and] using fixed
      rwa [← owner] at outsideA
    have later := geometry.cFixedLater (A ∪ D) (ports p).val
      (by simp only [Finset.mem_union, not_or]; exact ⟨notSelected, outside⟩) kind
    rw [originalState] at later
    exact mapped.trans later

private def geometry_follow {original : MoleculeData} {d : ℕ}
    (stage : q164ActualFixedStageData original d)
    (steps : List (Finset original.incidence.Atom × Finset original.incidence.Atom)) :
    q164ActualFixedStageData original d :=
  steps.foldl (fun current entry => current.next entry.2) stage

private theorem geometry_follow_geometry {original : MoleculeData} {d : ℕ}
    (stage : q164ActualFixedStageData original d)
    (steps : List (Finset original.incidence.Atom × Finset original.incidence.Atom))
    (geometry : q164ActualFixedStageLiveGeometry stage) :
    q164ActualFixedStageLiveGeometry (geometry_follow stage steps) := by
  induction steps generalizing stage with
  | nil => exact geometry
  | cons entry rest ih => exact ih (stage.next entry.2) (next_live_geometry stage entry.2 geometry)

/-- The source's real regularity and the SAME original T construct all
later live visibility/degree/C-fixed laws of its historical fixed stage. -/
theorem q164_actual_fixed_stage_live_geometry {d : ℕ}
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (T : data.incidence.proposition1217Tally) (count : ℕ) :
    q164ActualFixedStageLiveGeometry (q164ActualFixedStageOfTally (d := d) data wf T count) :=
  geometry_follow_geometry (q164ActualFixedStageData.initial data wf d) (T.steps.take count)
    (initial_live_geometry data wf d regular)

private theorem stage_piece_bond_iff {original : MoleculeData} {d : ℕ}
    (wf : original.WellFormed)
    (stage : q164ActualFixedStageData original d)
    (geometry : q164ActualFixedStageLiveGeometry stage)
    (D : Finset original.incidence.Atom) (B : Finset stage.data.incidence.Atom)
    (m n : stage.data.incidence.Atom) (mMember : m ∈ B) (nMember : n ∈ B)
    (different : m ≠ n) :
    let V := Finset.univ.filter (fun a => stage.atomMap a ∉ D)
    stage.data.incidence.PieceBondBetween V B m n ↔
      original.incidence.PieceBondBetween (stage.live \ D)
        (B.image stage.atomMap) (stage.atomMap m) (stage.atomMap n) := by
  intro V
  have decodedDifferent : stage.atomMap m ≠ stage.atomMap n :=
    fun same => different (stage.atomMap.injective same)
  have mImage : stage.atomMap m ∈ B.image stage.atomMap := Finset.mem_image.mpr ⟨m, mMember, rfl⟩
  have nImage : stage.atomMap n ∈ B.image stage.atomMap := Finset.mem_image.mpr ⟨n, nMember, rfl⟩
  constructor
  · rintro ⟨p, q, pOwner, qOwner, pBond, qBond, pSees, qSees⟩
    have pLive := (geometry.liveGeometry D p n).mp
      ⟨stage.data.incidence.segmentIntact_of_piecePortForm_eq_bond pBond, pSees⟩
    have qLive := (geometry.liveGeometry D q m).mp
      ⟨stage.data.incidence.segmentIntact_of_piecePortForm_eq_bond qBond, qSees⟩
    have pDecoded : original.incidence.portAtom (stage.portMap p) = stage.atomMap m :=
      (stage.portAtom_map p).trans (congrArg stage.atomMap pOwner)
    have qDecoded : original.incidence.portAtom (stage.portMap q) = stage.atomMap n :=
      (stage.portAtom_map q).trans (congrArg stage.atomMap qOwner)
    refine ⟨stage.portMap p, stage.portMap q, pDecoded, qDecoded, ?_, ?_, pLive.2, qLive.2⟩
    · exact original.incidence.piecePortForm_eq_bond_of_seesAtom
        wf.linePathWellFormed pLive.1 nImage
        (by rw [pDecoded]; exact Ne.symm decodedDifferent) pLive.2
    · exact original.incidence.piecePortForm_eq_bond_of_seesAtom
        wf.linePathWellFormed qLive.1 mImage
        (by rw [qDecoded]; exact decodedDifferent) qLive.2
  · rintro ⟨p, q, pOwner, qOwner, pBond, qBond, pSees, qSees⟩
    have lift (p : original.incidence.Port) (a : stage.data.incidence.Atom)
        (owner : original.incidence.portAtom p = stage.atomMap a) :
        ∃ q : stage.data.incidence.Port, stage.portMap q = p ∧ stage.data.incidence.portAtom q = a := by
      have live : original.incidence.portAtom p ∈ stage.live := by
        rw [owner, ← stage.atom_image]
        exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
      obtain ⟨q, read⟩ := (stage.port_range p).mpr live
      refine ⟨q, read, stage.atomMap.injective ?_⟩
      exact (stage.portAtom_map q).symm.trans ((congrArg original.incidence.portAtom read).trans owner)
    obtain ⟨p', pRead, pOwner'⟩ := lift p m pOwner
    obtain ⟨q', qRead, qOwner'⟩ := lift q n qOwner
    have pLive : stage.data.incidence.SegmentIntact V (stage.data.incidence.portEdge p') ∧
        stage.data.incidence.SeesAtom p' n := by
      apply (geometry.liveGeometry D p' n).mpr
      rw [pRead]
      exact ⟨original.incidence.segmentIntact_of_piecePortForm_eq_bond pBond, pSees⟩
    have qLive : stage.data.incidence.SegmentIntact V (stage.data.incidence.portEdge q') ∧
        stage.data.incidence.SeesAtom q' m := by
      apply (geometry.liveGeometry D q' m).mpr
      rw [qRead]
      exact ⟨original.incidence.segmentIntact_of_piecePortForm_eq_bond qBond, qSees⟩
    refine ⟨p', q', pOwner', qOwner', ?_, ?_, pLive.2, qLive.2⟩
    · exact stage.data.incidence.piecePortForm_eq_bond_of_seesAtom
        stage.wf.linePathWellFormed pLive.1 nMember
        (by rw [pOwner']; exact Ne.symm different) pLive.2
    · exact stage.data.incidence.piecePortForm_eq_bond_of_seesAtom
        stage.wf.linePathWellFormed qLive.1 mMember
        (by rw [qOwner']; exact different) qLive.2

private theorem stage_C_two_at_reflect {original : MoleculeData} {d : ℕ}
    (wf : original.WellFormed) (regular : original.incidence.IsRegular)
    (stage : q164ActualFixedStageData original d)
    (geometry : q164ActualFixedStageLiveGeometry stage)
    (D : Finset original.incidence.Atom) (a : stage.data.incidence.Atom)
    (outside : stage.atomMap a ∉ D)
    (kind : original.incidence.atomKind (stage.atomMap a) = .C)
    (two : stage.data.incidence.PieceIsTwoAt
      (Finset.univ.filter (fun b => stage.atomMap b ∉ D)) {a} a) :
    original.incidence.PieceIsTwoAt (stage.live \ D) {stage.atomMap a} (stage.atomMap a) := by
  let V := Finset.univ.filter (fun b : stage.data.incidence.Atom => stage.atomMap b ∉ D)
  have degree : original.incidence.pieceDegree (stage.live \ D) {stage.atomMap a} (stage.atomMap a) = 2 := by
    rw [original.incidence.pieceDegree_eq_degreeIn wf.linePathWellFormed regular
      (Finset.mem_singleton_self _)]
    rw [← geometry.degreeLater D a outside,
      ← stage.data.incidence.pieceDegree_eq_degreeIn stage.wf.linePathWellFormed geometry.regular
        (Finset.mem_singleton_self a)]
    exact two.1
  have liftFixed (p : original.incidence.Port)
      (member : p ∈ original.incidence.fixedPiecePortsAt (stage.live \ D) {stage.atomMap a} (stage.atomMap a)) :
      ∃ q : stage.data.incidence.Port,
        stage.portMap q = p ∧ q ∈ stage.data.incidence.fixedPiecePortsAt V {a} a := by
    rw [original.incidence.fixedPiecePortsAt_eq wf.linePathWellFormed regular
      (Finset.mem_singleton_self _)] at member
    obtain ⟨owner, fixed⟩ := (original.incidence.mem_fixedPortsIn _ _ _).mp member
    have live : original.incidence.portAtom p ∈ stage.live := by
      rw [owner, ← stage.atom_image]
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
    obtain ⟨q, read⟩ := (stage.port_range p).mpr live
    have nativeOwner : stage.data.incidence.portAtom q = a := stage.atomMap.injective
      ((stage.portAtom_map q).symm.trans ((congrArg original.incidence.portAtom read).trans owner))
    have nativeFixed : stage.data.incidence.portForm V q = .nonemptyEnd .fixed := by
      apply (geometry.cFixedLater D q (by rw [read, owner]; exact outside)
        (by rw [read, owner]; exact kind)).mpr
      rwa [read]
    refine ⟨q, read, ?_⟩
    rw [stage.data.incidence.fixedPiecePortsAt_eq stage.wf.linePathWellFormed geometry.regular
      (Finset.mem_singleton_self a)]
    exact (stage.data.incidence.mem_fixedPortsIn _ _ _).mpr ⟨nativeOwner, nativeFixed⟩
  refine ⟨degree, ?_, ?_⟩
  · intro _kind
    obtain top | bottom := two.2.1 ((stage.atomKind_map a).trans kind)
    · refine Or.inl ?_
      intro p member
      obtain ⟨q, read, native⟩ := liftFixed p member
      exact (congrArg original.incidence.portSide read).symm.trans
        ((stage.portSide_map q).symm.trans (top q native))
    · refine Or.inr ?_
      intro p member
      obtain ⟨q, read, native⟩ := liftFixed p member
      exact (congrArg original.incidence.portSide read).symm.trans
        ((stage.portSide_map q).symm.trans (bottom q native))
  · intro isO
    rw [kind] at isO
    cases isO

private theorem stage_B_shape {original : MoleculeData} {d : ℕ}
    (wf : original.WellFormed) (regular : original.incidence.IsRegular)
    (noTwo : original.incidence.NoTwoOvSegments)
    (stage : q164ActualFixedStageData original d)
    (geometry : q164ActualFixedStageLiveGeometry stage)
    (B : Finset stage.data.incidence.Atom)
    (shape : original.incidence.PieceIsThirtyThreeB stage.live (B.image stage.atomMap)) :
    stage.data.incidence.PieceIsThirtyThreeB Finset.univ B := by
  obtain ⟨x, y, different, pair, bond, xDegree, yDegree⟩ := shape.1
  have xMember : x ∈ B.image stage.atomMap := pair.symm ▸ (by simp)
  have yMember : y ∈ B.image stage.atomMap := pair.symm ▸ (by simp)
  obtain ⟨m, mMember, mRead⟩ := Finset.mem_image.mp xMember
  obtain ⟨n, nMember, nRead⟩ := Finset.mem_image.mp yMember
  have nativeDifferent : m ≠ n := fun same =>
    different (mRead.symm.trans ((congrArg stage.atomMap same).trans nRead))
  have nativePair : B = {m, n} := by
    apply Finset.image_injective stage.atomMap.injective
    rw [pair, Finset.image_insert, Finset.image_singleton, mRead, nRead]
  have degree (a : stage.data.incidence.Atom) (member : a ∈ B) :
      stage.data.incidence.pieceDegree Finset.univ B a =
        original.incidence.pieceDegree stage.live (B.image stage.atomMap) (stage.atomMap a) := by
    rw [stage.data.incidence.pieceDegree_eq_degreeIn stage.wf.linePathWellFormed geometry.regular member,
      original.incidence.pieceDegree_eq_degreeIn wf.linePathWellFormed regular
        (Finset.mem_image.mpr ⟨a, member, rfl⟩)]
    have later := geometry.degreeLater ∅ a (Finset.notMem_empty _)
    simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true, Finset.sdiff_empty] using later
  have nativeThirty : stage.data.incidence.PieceIsThirtyThree Finset.univ B := by
    refine ⟨m, n, nativeDifferent, nativePair, ?_, ?_, ?_⟩
    · have actual := (stage_piece_bond_iff wf stage geometry ∅ B m n mMember nMember nativeDifferent).mpr
        (by simpa only [Finset.sdiff_empty, mRead, nRead] using bond)
      simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true] using actual
    · exact (degree m mMember).trans (by simpa only [mRead] using xDegree)
    · exact (degree n nMember).trans (by simpa only [nRead] using yDegree)
  refine ⟨nativeThirty, ?_⟩
  rintro ⟨_thirty, a, b, differentAB, pairAB, two⟩
  have bMember : b ∈ B := by rw [pairAB]; simp
  have kind : original.incidence.atomKind (stage.atomMap b) = .C :=
    p1218_thirtyThreeB_atoms_C wf.linePathWellFormed wf.parentAcyclic regular noTwo shape
      (stage.atomMap b) (Finset.mem_image.mpr ⟨b, bMember, rfl⟩)
  have nativeState : (Finset.univ.filter (fun c : stage.data.incidence.Atom =>
      stage.atomMap c ∉ ({stage.atomMap a} : Finset original.incidence.Atom))) = Finset.univ.erase a := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Finset.mem_erase, and_true, stage.atomMap.injective.eq_iff]
  have outside : stage.atomMap b ∉ ({stage.atomMap a} : Finset original.incidence.Atom) := by
    simp only [Finset.mem_singleton, stage.atomMap.injective.eq_iff]
    exact Ne.symm differentAB
  have originalTwo := stage_C_two_at_reflect wf regular stage geometry {stage.atomMap a} b outside kind
    (by rw [nativeState]; exact two)
  rw [Finset.sdiff_singleton_eq_erase] at originalTwo
  have originalPair : B.image stage.atomMap = {stage.atomMap a, stage.atomMap b} := by
    rw [pairAB, Finset.image_insert, Finset.image_singleton]
  exact shape.2 ⟨shape.1, stage.atomMap a, stage.atomMap b,
    (fun same => differentAB (stage.atomMap.injective same)), originalPair, originalTwo⟩

/-- The SAME original recorded B step is truly B on its calculated
historical CURRENT carrier. Native B and its erased Two test are produced,
not assumed; source NoTwo is used only to prove the original pair is all C. -/
theorem q164_actual_fixed_stage_recorded_B {d : ℕ}
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (noTwo : data.incidence.NoTwoOvSegments)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (j : Fin T.steps.length)
    (shape : data.incidence.PieceIsThirtyThreeB (T.steps.get j).1 (T.steps.get j).2) :
    let stage := q164ActualFixedStageOfTally (d := d) data wf T j.val
    let B := Finset.univ.filter (fun a : stage.data.incidence.Atom => stage.atomMap a ∈ (T.steps.get j).2)
    stage.data.incidence.PieceIsThirtyThreeB Finset.univ B := by
  intro stage B
  have carrier := (q164_actual_fixed_stage_recorded_carrier (d := d) data wf T start j).1
  have image := q164_actual_fixed_stage_recorded_piece_image (d := d) data wf T start j
  have sourceShape : data.incidence.PieceIsThirtyThreeB stage.live (B.image stage.atomMap) := by
    rw [carrier, image]
    exact shape
  exact stage_B_shape wf regular noTwo stage
    (q164_actual_fixed_stage_live_geometry data wf regular T j.val) B sourceShape

end
end Boltzmann.HardSphere

module

public import Boltzmann.Estimates.Prop1217ActualUniformStrongPairPorts
public import Boltzmann.Estimates.Prop1217CompletedOriginalChoiceThreeRun

/-!
# Choice3 on one entire original physical cell

Read the actual free output on the image of the original support. The
fixed pair ports and every physical good witness are transported on that
whole image. Run the existing arbitrary-support Choice3 algorithm and
replay its SAME tally on the original component. The completed selected
layer provides the original Gamma loss for this literal Run.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

noncomputable section

private theorem native_segment_constant
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    {d : ℕ} (support : Set (Definition94Variables d data.incidence))
    (constant : data.incidence.SegmentConstant support) :
    let F := generalCutOutputData data wf A true
    F.incidence.SegmentConstant ((q1217ActualOutputState data wf A true d) '' support) := by
  intro F z member e f same
  obtain ⟨source, sourceMember, rfl⟩ := member
  let realization := generalCutOutputRealization data wf A true
  have phase (edge : F.incidence.Edge) :
      (q1217ActualOutputState data wf A true d source).1 edge =
        source.1 (ActualCutClassReflection.originalEdge wf.linePathWellFormed
          wf.parentAcyclic A (realization.edgeEquiv.symm edge).val) := by
    exact ActualCutClassReflection.phaseReader_eq_original wf.linePathWellFormed
      wf.parentAcyclic A (realization.edgeEquiv.symm edge).val d source.1
  have originalSame := ActualCutClassReflection.originalEdge_sameClass
    wf.linePathWellFormed wf.parentAcyclic A
      (realization.sameMaximalOvSegment_reflect same)
  exact (phase e).trans ((constant source sourceMember _ _ originalSame).trans (phase f).symm)

/-- The original pair's fixed physical ports give Choice3 ports throughout
its actual free-output image, including when the support is empty. -/
theorem q1217_source_uniform_choice_three_actual_free
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (full : data.IsFull) (A : Finset data.incidence.Atom)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen data.incidence.Parent a c →
      Relation.TransGen data.incidence.Parent c b → c ∈ A)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (support : Set (Definition94Variables d data.incidence)) :
    let F := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let nativeD := p1218_actual_output_splittingData data wf A true D
    let nativeR := (q1217ActualOutputState data wf A true d) '' support
    ∀ n n',
      (GoodnessContext.mk D.eps support data.links data.layers :
        GoodnessContext d data.incidence).ChoiceThreePortPair (decode n) (decode n') →
      (GoodnessContext.mk nativeD.eps nativeR F.links F.layers :
        GoodnessContext d F.incidence).ChoiceThreePortPair n n' := by
  intro F atoms decode nativeD nativeR n n' certificate
  let M := data.incidence
  let ports := generalCutOutputPortEquiv data wf A true
  let wfF := generalCutOutputData_wellFormed data wf A true
  have regF := generalCutOutputData_isRegular data wf A regular true
  obtain ⟨kinds, owners, _, _sides, serial⟩ := p1218_actual_output_literal_decoders data wf A true
  have injective : Function.Injective decode := fun _ _ h => atoms.injective (Subtype.ext h)
  have fullF := ActualGeneralFreeFullness.generalCutOutput_free_isFull data wf A full
  let Y := M.pairPiece (decode n) (decode n')
  have form (q : F.incidence.Port) (member : F.incidence.portAtom q ∈ ({n, n'} : Finset _)) :
      (F.incidence.pairPiece n n').portForm q = Y.portForm (ports q).val := by
    have read := p1218_actual_free_piece_portForm data wf regular A ∅
      (Finset.empty_subset A) {n, n'} q member
    change F.incidence.piecePortForm (Finset.univ.filter (fun a => decode a ∉ (∅ : Finset M.Atom)))
      {n, n'} q = M.piecePortForm (Finset.univ \ ∅)
        (({n, n'} : Finset F.incidence.Atom).image decode) (ports q).val at read
    have raw : F.incidence.piecePortForm Finset.univ {n, n'} q =
        M.piecePortForm Finset.univ {decode n, decode n'} (ports q).val := by
      simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true,
        Finset.sdiff_empty, Finset.image_insert, Finset.image_singleton] using read
    have sourceMember : M.portAtom (ports q).val ∈ ({decode n, decode n'} : Finset _) := by
      rw [owners]
      rcases Finset.mem_insert.mp member with eq | eq
      · rw [eq]; simp [decode, atoms]
      · rw [Finset.mem_singleton] at eq
        rw [eq]; simp [decode, atoms]
    exact (CutComponent.piece_remainderOf_portForm F.incidence wfF.linePathWellFormed
      wfF.parentAcyclic regF Finset.univ {n, n'} member).trans
      (raw.trans (CutComponent.piece_remainderOf_portForm M wf.linePathWellFormed
        wf.parentAcyclic regular Finset.univ {decode n, decode n'} sourceMember).symm)
  obtain ⟨sourceDifferent, e, e', owner, owner', fortyFour, free, free', reg, reg', near⟩ := certificate
  let p : F.incidence.Port := ports.symm ⟨e, by rw [owner]; exact (atoms n).property⟩
  let p' : F.incidence.Port := ports.symm ⟨e', by rw [owner']; exact (atoms n').property⟩
  have read : (ports p).val = e := congrArg Subtype.val (ports.apply_symm_apply _)
  have read' : (ports p').val = e' := congrArg Subtype.val (ports.apply_symm_apply _)
  have atP : F.incidence.portAtom p = n := by
    apply injective
    exact (owners p).symm.trans ((congrArg M.portAtom read).trans owner)
  have atP' : F.incidence.portAtom p' = n' := by
    apply injective
    exact (owners p').symm.trans ((congrArg M.portAtom read').trans owner')
  have nativeFree (q : F.incidence.Port) (atQ : F.incidence.portAtom q ∈ ({n, n'} : Finset _))
      (hf : Y.IsFreePort (ports q).val) : (F.incidence.pairPiece n n').IsFreePort q :=
    ⟨atQ, (form q atQ).trans hf.2⟩
  have nativeRegular (q : F.incidence.Port) (atQ : F.incidence.portAtom q ∈ ({n, n'} : Finset _))
      (hr : Y.RegularAfterFixing (ports q).val) :
      (F.incidence.pairPiece n n').RegularAfterFixing q := by
    intro isO r linked
    have sourceO : M.atomKind (M.portAtom (ports q).val) = .O :=
      (congrArg M.atomKind (owners q)).trans ((kinds _).symm.trans isO)
    have atR : F.incidence.portAtom r ∈ ({n, n'} : Finset _) := linked.1 ▸ atQ
    exact (form r atR).trans (hr sourceO (ports r).val ((serial q r).mp linked))
  have sourceBond : Y.BondBetween (decode n) (decode n') := by
    obtain ⟨a, b, distinct, carrier, bond, _first, _second⟩ := fortyFour
    change ({decode n, decode n'} : Finset M.Atom) = {a, b} at carrier
    rcases pair_eq_cases distinct carrier.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact bond
    · obtain ⟨bp, bq, hp, hq, fp, fq, seesP, seesQ⟩ := bond
      exact ⟨bq, bp, hq, hp, fq, fp, seesQ, seesP⟩
  have nativeBond : (F.incidence.pairPiece n n').BondBetween n n' := by
    obtain ⟨bp, bq, hp, hq, fp, fq, seesP, seesQ⟩ := sourceBond
    let np : F.incidence.Port := ports.symm ⟨bp, by rw [hp]; exact (atoms n).property⟩
    let nq : F.incidence.Port := ports.symm ⟨bq, by rw [hq]; exact (atoms n').property⟩
    have readP : (ports np).val = bp := congrArg Subtype.val (ports.apply_symm_apply _)
    have readQ : (ports nq).val = bq := congrArg Subtype.val (ports.apply_symm_apply _)
    have ownerP : F.incidence.portAtom np = n := by
      apply injective
      exact (owners np).symm.trans ((congrArg M.portAtom readP).trans hp)
    have ownerQ : F.incidence.portAtom nq = n' := by
      apply injective
      exact (owners nq).symm.trans ((congrArg M.portAtom readQ).trans hq)
    refine ⟨np, nq, ownerP, ownerQ, ?_, ?_, ?_, ?_⟩
    · exact (form np (ownerP ▸ Finset.mem_insert_self _ _)).trans (readP ▸ fp)
    · exact (form nq (ownerQ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).trans
        (readQ ▸ fq)
    · apply (p1218_actual_free_output_seesAtom_iff data wf A np n').mpr
      rw [readP]
      exact seesP
    · apply (p1218_actual_free_output_seesAtom_iff data wf A nq n).mpr
      rw [readQ]
      exact seesQ
  have nativeDegree (a : F.incidence.Atom) (member : a ∈ ({n, n'} : Finset _)) :
      (F.incidence.pairPiece n n').degree a = 4 := by
    change ((CutComponent.remainderOf F.incidence Finset.univ).piece {n, n'}).degree a = 4
    rw [CutComponent.piece_remainderOf_degree F.incidence wfF.linePathWellFormed
        wfF.parentAcyclic regF Finset.univ {n, n'} member,
      F.incidence.pieceDegree_eq_degreeIn wfF.linePathWellFormed regF member,
      F.incidence.degreeIn_univ_eq_degree wfF.linePathWellFormed wfF.parentAcyclic]
    exact (F.incidence.forall_degree_eq_four_iff_isFull wfF.linePathWellFormed
      wfF.parentAcyclic wfF.atomsHaveTwoTopPorts wfF.atomsHaveTwoBottomPorts).mpr fullF a
  have four : (F.incidence.pairPiece n n').IsFortyFour :=
    ⟨n, n', fun same => sourceDifferent (congrArg decode same), rfl, nativeBond,
      nativeDegree n (by simp), nativeDegree n' (by simp)⟩
  have different : n ≠ n' := fun same => sourceDifferent (congrArg decode same)
  refine ⟨different, p, p', atP, atP', four,
    nativeFree p (atP ▸ Finset.mem_insert_self _ _) (read ▸ free),
    nativeFree p' (atP' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (read' ▸ free'),
    nativeRegular p (atP ▸ Finset.mem_insert_self _ _) (read ▸ reg),
    nativeRegular p' (atP' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (read' ▸ reg'), ?_⟩
  have phase (z : Definition94Variables d M) (q : F.incidence.Port) :
      (q1217ActualOutputState data wf A true d z).1 (F.incidence.portEdge q) =
        z.1 (M.portEdge (ports q).val) :=
    p1218_actual_free_convex_phase_reader_port data wf A convex d z.1 q
  intro z member
  obtain ⟨source, sourceMember, rfl⟩ := member
  change dist ((q1217ActualOutputState data wf A true d source).1 _).1
    ((q1217ActualOutputState data wf A true d source).1 _).1 ≤ D.epsOneMinusUpsilon
  rw [phase source p, phase source p', read, read']
  exact near source sourceMember

/-- Every actual native Choice3 good witness on the entire output image
reflects at the same index to the original support. The good count is read
from that SAME original component list. -/
theorem q1217_actual_free_uniform_choice_three_context_reflection
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen data.incidence.Parent a c →
      Relation.TransGen data.incidence.Parent c b → c ∈ A)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (support : Set (Definition94Variables d data.incidence)) :
    let F := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let nativeD := p1218_actual_output_splittingData data wf A true D
    let nativeR := (q1217ActualOutputState data wf A true d) '' support
    let nativeCtx : GoodnessContext d F.incidence := ⟨nativeD.eps, nativeR, F.links, F.layers⟩
    let sourceCtx : GoodnessContext d data.incidence := ⟨D.eps, support, data.links, data.layers⟩
    ∀ T : F.incidence.proposition1217Tally,
      T.thirtyThreeBCount = 0 → T.fortyFourCount = 0 →
      let sourcePieces := T.steps.map (fun sa => (CutComponent.remainderOf data.incidence
        (Finset.univ \ (A \ sa.1.image decode))).piece (sa.2.image decode))
      (∀ (i : ℕ) (sa : Finset F.incidence.Atom × Finset F.incidence.Atom),
        T.steps[i]? = some sa →
        nativeCtx.IsGood ((q1217TallyComponents T).take i)
          ((CutComponent.remainderOf F.incidence sa.1).piece sa.2) →
        sourceCtx.IsGood (sourcePieces.take i)
          ((CutComponent.remainderOf data.incidence
            (Finset.univ \ (A \ sa.1.image decode))).piece (sa.2.image decode))) ∧
      nativeCtx.goodCount (q1217TallyComponents T) ≤ sourceCtx.goodCount sourcePieces := by
  classical
  intro F atoms decode nativeD nativeR nativeCtx sourceCtx T noB no44 sourcePieces
  let M := data.incidence
  let ports := generalCutOutputPortEquiv data wf A true
  let port := fun p : F.incidence.Port => (ports p).val
  let sourceState := fun V : Finset F.incidence.Atom => Finset.univ \ (A \ V.image decode)
  let nativePiece := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
    (CutComponent.remainderOf F.incidence sa.1).piece sa.2
  let sourcePiece := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
    (CutComponent.remainderOf M (sourceState sa.1)).piece (sa.2.image decode)
  let wfF := generalCutOutputData_wellFormed data wf A true
  have regF := generalCutOutputData_isRegular data wf A regular true
  have injective : Function.Injective decode := fun _ _ h => atoms.injective (Subtype.ext h)
  obtain ⟨kinds, owners, _, _, serial⟩ := p1218_actual_output_literal_decoders data wf A true
  have state (V : Finset F.incidence.Atom) :
      (Finset.univ.filter (fun a : F.incidence.Atom => decode a ∉ A \ V.image decode)) = V := by
    ext a
    have selected : decode a ∈ A := of_decide_eq_true (atoms a).property
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, selected,
      true_and, not_not, Finset.mem_image, injective.eq_iff, exists_eq_right]
  have sourceMember (sa : Finset F.incidence.Atom × Finset F.incidence.Atom)
      (p : F.incidence.Port) (member : F.incidence.portAtom p ∈ (nativePiece sa).atoms) :
      M.portAtom (port p) ∈ (sourcePiece sa).atoms := by
    change M.portAtom (ports p).val ∈ sa.2.image decode
    rw [owners]
    exact Finset.mem_image.mpr ⟨F.incidence.portAtom p, member, rfl⟩
  have form (sa : Finset F.incidence.Atom × Finset F.incidence.Atom)
      (p : F.incidence.Port) (member : F.incidence.portAtom p ∈ (nativePiece sa).atoms) :
      (nativePiece sa).portForm p = (sourcePiece sa).portForm (port p) :=
    q1217_actual_free_component_portForm_to_source data wf regular A sa.1 sa.2 p member
  have sourceFixed (sa : Finset F.incidence.Atom × Finset F.incidence.Atom)
      (p : F.incidence.Port) (fixed : (nativePiece sa).IsFixedPort p) :
      (sourcePiece sa).IsFixedPort (port p) :=
    ⟨sourceMember sa p fixed.1, (form sa p fixed.1).symm.trans fixed.2⟩
  have sourceFree (sa : Finset F.incidence.Atom × Finset F.incidence.Atom)
      (p : F.incidence.Port) (free : (nativePiece sa).IsFreePort p) :
      (sourcePiece sa).IsFreePort (port p) :=
    ⟨sourceMember sa p free.1, (form sa p free.1).symm.trans free.2⟩
  have sourceEnd (sa : Finset F.incidence.Atom × Finset F.incidence.Atom)
      (p : F.incidence.Port) (ending : (nativePiece sa).IsEndPort p) :
      (sourcePiece sa).IsEndPort (port p) := by
    obtain ⟨status, endingForm⟩ := ending.2
    exact ⟨sourceMember sa p ending.1, status, (form sa p ending.1).symm.trans endingForm⟩
  have sourceOwner (p : F.incidence.Port) (n : F.incidence.Atom)
      (owner : F.incidence.portAtom p = n) : M.portAtom (port p) = decode n :=
    (owners p).trans (congrArg decode owner)
  have sourceNonserial (n : F.incidence.Atom) (p q : F.incidence.Port)
      (nonserial : F.incidence.atomKind n = .O → ¬ F.incidence.SerialPortsAt p q) :
      M.atomKind (decode n) = .O → ¬ M.SerialPortsAt (port p) (port q) := by
    intro kind linked
    exact nonserial ((kinds n).trans kind) ((serial p q).mpr linked)
  have sourceEndPair (sa : Finset F.incidence.Atom × Finset F.incidence.Atom)
      (n : F.incidence.Atom) (p q : F.incidence.Port)
      (ending : (nativePiece sa).EndPairAt n p q) :
      (sourcePiece sa).EndPairAt (decode n) (port p) (port q) := by
    obtain ⟨ownerP, ownerQ, different, endP, endQ, nonserial⟩ := ending
    exact ⟨sourceOwner p n ownerP, sourceOwner q n ownerQ,
      fun same => different (ports.injective (Subtype.ext same)),
      sourceEnd sa p endP, sourceEnd sa q endQ, sourceNonserial n p q nonserial⟩
  have degree (sa : Finset F.incidence.Atom × Finset F.incidence.Atom)
      (n : F.incidence.Atom) (member : n ∈ sa.2) :
      (sourcePiece sa).degree (decode n) = (nativePiece sa).degree n := by
    rw [CutComponent.piece_remainderOf_degree M wf.linePathWellFormed wf.parentAcyclic
        regular (sourceState sa.1) (sa.2.image decode) (Finset.mem_image.mpr ⟨n, member, rfl⟩),
      CutComponent.piece_remainderOf_degree F.incidence wfF.linePathWellFormed
        wfF.parentAcyclic regF sa.1 sa.2 member,
      M.pieceDegree_eq_degreeIn wf.linePathWellFormed regular (Finset.mem_image.mpr ⟨n, member, rfl⟩),
      F.incidence.pieceDegree_eq_degreeIn wfF.linePathWellFormed regF member]
    have read := p1218_actual_free_output_degree_sdiff data wf A (A \ sa.1.image decode)
      Finset.sdiff_subset n
    rw [state sa.1] at read
    exact read.symm
  have singleton (sa : Finset F.incidence.Atom × Finset F.incidence.Atom)
      (n : F.incidence.Atom) (carrier : (nativePiece sa).atoms = {n}) :
      (sourcePiece sa).atoms = {decode n} := by
    change sa.2 = {n} at carrier
    change sa.2.image decode = {decode n}
    rw [carrier, Finset.image_singleton]
  have threeShape (sa : Finset F.incidence.Atom × Finset F.incidence.Atom)
      (shape : (nativePiece sa).IsThree) : (sourcePiece sa).IsThree := by
    obtain ⟨n, carrier, deg⟩ := shape
    have member : n ∈ sa.2 := by change sa.2 = {n} at carrier; rw [carrier]; simp
    exact ⟨decode n, singleton sa n carrier, (degree sa n member).trans deg⟩
  have fourShape (sa : Finset F.incidence.Atom × Finset F.incidence.Atom)
      (shape : (nativePiece sa).IsFour) : (sourcePiece sa).IsFour := by
    obtain ⟨n, carrier, deg⟩ := shape
    have member : n ∈ sa.2 := by change sa.2 = {n} at carrier; rw [carrier]; simp
    exact ⟨decode n, singleton sa n carrier, (degree sa n member).trans deg⟩
  have pairAShape (sa : Finset F.incidence.Atom × Finset F.incidence.Atom)
      (member : sa ∈ T.steps) (shape : (nativePiece sa).IsThirtyThreeA) :
      (sourcePiece sa).IsThirtyThreeA := by
    have raw := (CutComponent.piece_remainderOf_isThirtyThreeA_iff F.incidence
      wfF.linePathWellFormed wfF.parentAcyclic regF sa.1 sa.2).mp shape
    have read := p1218_actual_free_thirtyThreeA data wf regular A (A \ sa.1.image decode)
      Finset.sdiff_subset sa.2
    rw [state sa.1] at read
    exact (CutComponent.piece_remainderOf_isThirtyThreeA_iff M wf.linePathWellFormed
      wf.parentAcyclic regular (sourceState sa.1) (sa.2.image decode)).mpr
        (read (T.piece_subset sa member) raw)
  have phase (z : Definition94Variables d M) (p : F.incidence.Port) :
      (q1217ActualOutputState data wf A true d z).1 (F.incidence.portEdge p) =
        z.1 (M.portEdge (port p)) :=
    p1218_actual_free_convex_phase_reader_port data wf A convex d z.1 p
  have positionsNear (p q : F.incidence.Port)
      (near : nativeCtx.PositionsNear (F.incidence.portEdge p) (F.incidence.portEdge q)) :
      sourceCtx.PositionsNear (M.portEdge (port p)) (M.portEdge (port q)) := by
    intro z member
    have read := near (q1217ActualOutputState data wf A true d z)
      (Set.mem_image_of_mem _ member)
    change dist ((q1217ActualOutputState data wf A true d z).1 _).1
      ((q1217ActualOutputState data wf A true d z).1 _).1 ≤ nearThreshold d D.eps at read
    change dist (z.1 (M.portEdge (port p))).1 (z.1 (M.portEdge (port q))).1 ≤ nearThreshold d D.eps
    rwa [phase z p, phase z q] at read
  have positionsFar (p q : F.incidence.Port)
      (far : nativeCtx.PositionsFar (F.incidence.portEdge p) (F.incidence.portEdge q)) :
      sourceCtx.PositionsFar (M.portEdge (port p)) (M.portEdge (port q)) := by
    intro z member
    have read := far (q1217ActualOutputState data wf A true d z)
      (Set.mem_image_of_mem _ member)
    change nearThreshold d D.eps ≤ dist ((q1217ActualOutputState data wf A true d z).1 _).1
      ((q1217ActualOutputState data wf A true d z).1 _).1 at read
    change nearThreshold d D.eps ≤ dist (z.1 (M.portEdge (port p))).1 (z.1 (M.portEdge (port q))).1
    rwa [phase z p, phase z q] at read
  have velocitiesNear (p q : F.incidence.Port)
      (near : nativeCtx.VelocitiesNear (F.incidence.portEdge p) (F.incidence.portEdge q)) :
      sourceCtx.VelocitiesNear (M.portEdge (port p)) (M.portEdge (port q)) := by
    intro z member
    have read := near (q1217ActualOutputState data wf A true d z)
      (Set.mem_image_of_mem _ member)
    change dist ((q1217ActualOutputState data wf A true d z).1 _).2
      ((q1217ActualOutputState data wf A true d z).1 _).2 ≤ farThreshold d D.eps at read
    change dist (z.1 (M.portEdge (port p))).2 (z.1 (M.portEdge (port q))).2 ≤ farThreshold d D.eps
    rwa [phase z p, phase z q] at read
  have velocitiesFar (p q : F.incidence.Port)
      (far : nativeCtx.VelocitiesFarStrong (F.incidence.portEdge p) (F.incidence.portEdge q)) :
      sourceCtx.VelocitiesFarStrong (M.portEdge (port p)) (M.portEdge (port q)) := by
    intro z member
    have read := far (q1217ActualOutputState data wf A true d z)
      (Set.mem_image_of_mem _ member)
    change nearThreshold d D.eps ≤ dist ((q1217ActualOutputState data wf A true d z).1 _).2
      ((q1217ActualOutputState data wf A true d z).1 _).2 at read
    change nearThreshold d D.eps ≤ dist (z.1 (M.portEdge (port p))).2 (z.1 (M.portEdge (port q))).2
    rwa [phase z p, phase z q] at read
  have timesNear (n n' : F.incidence.Atom) (near : nativeCtx.TimesNear n n') :
      sourceCtx.TimesNear (decode n) (decode n') := by
    intro z member
    exact near (q1217ActualOutputState data wf A true d z) (Set.mem_image_of_mem _ member)
  have timesFar (n n' : F.incidence.Atom) (far : nativeCtx.TimesFar n n') :
      sourceCtx.TimesFar (decode n) (decode n') := by
    intro z member
    exact far (q1217ActualOutputState data wf A true d z) (Set.mem_image_of_mem _ member)
  have sourceLinks (p q : F.incidence.Port)
      (linked : LinksEdges nativeCtx.links (F.incidence.portEdge p) (F.incidence.portEdge q)) :
      LinksEdges sourceCtx.links (M.portEdge (port p)) (M.portEdge (port q)) :=
    q1217_actual_free_linksEdges_to_source data wf A p q linked
  have earlier (i : ℕ) (n : F.incidence.Atom) (p : F.incidence.Port)
      (prior : GoodnessContext.EarlierLivePort ((q1217TallyComponents T).take i) n p) :
      GoodnessContext.EarlierLivePort (sourcePieces.take i) (decode n) (port p) :=
    q1217_actual_free_earlierLivePort_to_source data wf regular A T.steps i n p prior
  have goodThree (i : ℕ) (sa : Finset F.incidence.Atom × Finset F.incidence.Atom)
      (good : nativeCtx.IsGoodThree ((q1217TallyComponents T).take i) (nativePiece sa)) :
      sourceCtx.IsGoodThree (sourcePieces.take i) (sourcePiece sa) := by
    obtain ⟨shape, n, carrier, fixed, fixedPort, fixedOwner, witness⟩ := good
    refine ⟨threeShape sa shape, decode n, singleton sa n carrier, port fixed,
      sourceFixed sa fixed fixedPort, sourceOwner fixed n fixedOwner, ?_⟩
    rcases witness with ⟨old, priorPort, prior, close⟩ | ⟨p, q, pair, close⟩
    · refine Or.inl ⟨decode old, port priorPort, earlier i old priorPort prior, ?_⟩
      rcases close with time | ⟨p, free, owner, nonserial, close⟩
      · exact Or.inl (timesNear n old time)
      · refine Or.inr ⟨port p, sourceFree sa p free, sourceOwner p n owner,
          sourceNonserial n p fixed nonserial, ?_⟩
        rcases close with near | linked
        · exact Or.inl (positionsNear p priorPort near)
        · exact Or.inr (sourceLinks p priorPort linked)
    · refine Or.inr ⟨port p, port q, sourceEndPair sa n p q pair, ?_⟩
      rcases close with velocity | position | linked
      · exact Or.inl (velocitiesNear p q velocity)
      · exact Or.inr (Or.inl (positionsNear p q position))
      · exact Or.inr (Or.inr (sourceLinks p q linked))
  have goodPairA (sa : Finset F.incidence.Atom × Finset F.incidence.Atom)
      (member : sa ∈ T.steps) (good : nativeCtx.IsGoodThirtyThreeA (nativePiece sa)) :
      sourceCtx.IsGoodThirtyThreeA (sourcePiece sa) := by
    obtain ⟨shape, n, n', different, carrier, p, q, fixedP, ownerP, fixedQ, ownerQ, far⟩ := good
    refine ⟨pairAShape sa member shape, decode n, decode n',
      fun same => different (injective same), ?_, port p, port q,
      sourceFixed sa p fixedP, sourceOwner p n ownerP,
      sourceFixed sa q fixedQ, sourceOwner q n' ownerQ, ?_⟩
    · change sa.2 = {n, n'} at carrier
      change sa.2.image decode = {decode n, decode n'}
      rw [carrier, Finset.image_insert, Finset.image_singleton]
    · rcases far with position | velocity | time | layer
      · exact Or.inl (positionsFar p q position)
      · exact Or.inr (Or.inl (velocitiesFar p q velocity))
      · exact Or.inr (Or.inr (Or.inl (timesFar n n' time)))
      · have layers (a : F.incidence.Atom) :
            F.layers.atomLayer a = data.layers.atomLayer (decode a) := rfl
        exact Or.inr (Or.inr (Or.inr (by
          change data.layers.atomLayer (decode n) ≠ data.layers.atomLayer (decode n')
          rwa [layers n, layers n'] at layer)))
  have goodFour (i : ℕ) (sa : Finset F.incidence.Atom × Finset F.incidence.Atom)
      (good : nativeCtx.IsGoodFour ((q1217TallyComponents T).take i) (nativePiece sa)) :
      sourceCtx.IsGoodFour (sourcePieces.take i) (sourcePiece sa) := by
    obtain ⟨shape, n, carrier, witness⟩ := good
    refine ⟨fourShape sa shape, decode n, singleton sa n carrier, ?_⟩
    rcases witness with ⟨old, priorPort, prior, p, free, owner, close⟩ | ⟨p, q, pair, close⟩
    · refine Or.inl ⟨decode old, port priorPort, earlier i old priorPort prior,
        port p, sourceFree sa p free, sourceOwner p n owner, ?_⟩
      rcases close with near | linked
      · exact Or.inl (positionsNear p priorPort near)
      · exact Or.inr (sourceLinks p priorPort linked)
    · refine Or.inr ⟨port p, port q, sourceEndPair sa n p q pair, ?_⟩
      rcases close with velocity | position | linked
      · exact Or.inl (velocitiesNear p q velocity)
      · exact Or.inr (Or.inl (positionsNear p q position))
      · exact Or.inr (Or.inr (sourceLinks p q linked))
  have transport (i : ℕ) (sa : Finset F.incidence.Atom × Finset F.incidence.Atom)
      (atIndex : T.steps[i]? = some sa)
      (good : nativeCtx.IsGood ((q1217TallyComponents T).take i) (nativePiece sa)) :
      sourceCtx.IsGood (sourcePieces.take i) (sourcePiece sa) := by
    have member : sa ∈ T.steps := List.mem_of_getElem? atIndex
    rcases good with three | pairA | pairB | fortyFour | four
    · exact Or.inl (goodThree i sa three)
    · exact Or.inr (Or.inl (goodPairA sa member pairA))
    · have raw := (CutComponent.piece_remainderOf_isThirtyThreeB_iff F.incidence
        wfF.linePathWellFormed wfF.parentAcyclic regF sa.1 sa.2).mp pairB.1
      exact ((List.countP_eq_zero.mp noB sa member) (decide_eq_true raw)).elim
    · have raw := (CutComponent.piece_remainderOf_isFortyFour_iff F.incidence
        wfF.linePathWellFormed wfF.parentAcyclic regF sa.1 sa.2).mp fortyFour.1
      exact ((List.countP_eq_zero.mp no44 sa member) (decide_eq_true raw)).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr (goodFour i sa four))))
  refine ⟨transport, ?_⟩
  have lengthEq : (q1217TallyComponents T).length = sourcePieces.length := by
    change (T.steps.map nativePiece).length = (T.steps.map sourcePiece).length
    simp only [List.length_map]
  unfold GoodnessContext.goodCount
  rw [lengthEq]
  simp only [← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro i _ counted
  simp only [decide_eq_true_eq] at counted ⊢
  obtain ⟨X, atIndex, good⟩ := counted
  rw [q1217TallyComponents, List.getElem?_map] at atIndex
  obtain ⟨sa, nativeIndex, rfl⟩ := Option.map_eq_some_iff.mp atIndex
  refine ⟨sourcePiece sa, ?_, transport i sa nativeIndex good⟩
  change (T.steps.map sourcePiece)[i]? = some (sourcePiece sa)
  simp only [List.getElem?_map, nativeIndex, Option.map_some]


private theorem up_components {M : RawIncidence} (T : M.proposition1217Tally)
    (steps : List (UpState M × Finset M.Atom))
    (recorded : T.steps = M.proposition1218UpCutSteps steps) :
    q1217TallyComponents T = M.upRunPieces steps := by
  rw [q1217TallyComponents, recorded]
  clear recorded T
  induction steps with
  | nil => rfl
  | cons entry rest ih =>
      obtain ⟨st, A⟩ := entry
      by_cases empty : A = ∅
      · subst A
        rw [p1218_upCutSteps_cons_empty, upRunPieces, ite_eq_left rfl]
        exact ih
      · rw [p1218_upCutSteps_cons_nonempty st empty rest, List.map_cons,
          upRunPieces, ite_eq_right empty, ih]


private theorem uniform_component_numeric
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (chosen : Finset (AtomLayer M.data.layers.bounds)) (trace : ODeletionPrefix M.data N.data)
    (completed : trace.IsCompletedOriginalLayerRefinement rfl chosen.toList)
    (layer : AtomLayer M.data.layers.bounds) (present : layer ∈ chosen)
    (component : N.data.incidence.BondComponent
      (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    (regular : N.data.incidence.IsRegular) (full : N.data.IsFull)
    (noTwo : N.data.incidence.NoTwoOvSegments)
    {d : ℕ} (D : N.data.incidence.SplittingData d)
    (support : Set (Definition94Variables d N.data.incidence))
    (constant : N.data.incidence.SegmentConstant support) :
    let A := N.data.incidence.componentOfClass
      (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)) component
    let F := generalCutOutputData N.data N.wellFormed A true
    let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
    let nativeR := (q1217ActualOutputState N.data N.wellFormed A true d) '' support
    let ctx : GoodnessContext d F.incidence := ⟨nativeD.eps, nativeR, F.links, F.layers⟩
    ∀ family : Finset (N.data.incidence.Atom × N.data.incidence.Atom),
      (∀ pr ∈ family, pr.1 ∈ A ∧ pr.2 ∈ A) →
      (∀ pr ∈ family,
        N.data.incidence.ActualUniformStrongPairPorts D support pr.1 pr.2 ∧
        N.data.incidence.PrimitivePair N.data.layers pr.1 pr.2) →
      (∀ pr ∈ family, ∀ pr' ∈ family, pr ≠ pr' → Disjoint (pairAtoms pr) (pairAtoms pr')) →
      ∃ T : F.incidence.proposition1217Tally,
        T.start = Finset.univ ∧ T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
        T.fourCount ≤ 1 ∧ GoodnessContext.fourCount (q1217TallyComponents T) = T.fourCount ∧
        family.card ≤ ctx.goodCount (q1217TallyComponents T) + 2 * parameters.recollisionCap + 2 ∧
        (let tree := OperationTree.ofCuts F.incidence (Definition94Variables d F.incidence)
           (T.steps.map Prod.snd) 0
         let branch := OperationTree.branchOfCuts F.incidence (Definition94Variables d F.incidence)
           (T.steps.map Prod.snd) 0
         let state : OperationTree.State F.incidence (Definition94Variables d F.incidence) :=
           ⟨CutMolecule.optional (CutComponent.remainderOf F.incidence Finset.univ), nativeR⟩
         tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal state ∧
           branch.run state = ⟨q1217TallyComponents T, nativeR⟩) := by
  intro A F nativeD nativeR ctx family inside evidence apart
  let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
  let decode := fun a : F.incidence.Atom => (atoms a).val
  obtain ⟨nativeFamily, cardinal, exactImage, nativeApart⟩ :=
    q1217_original_pair_family_actual_free N.data N.wellFormed A family inside apart
  obtain ⟨nonempty, convex, connected⟩ := q1217_original_layer_component_geometry
    N.data N.wellFormed (AtomLayer.cast trace.bounds_eq layer) component
  let wfF := generalCutOutputData_wellFormed N.data N.wellFormed A true
  have regF := generalCutOutputData_isRegular N.data N.wellFormed A regular true
  have fullF := ActualGeneralFreeFullness.generalCutOutput_free_isFull N.data N.wellFormed A full
  have noTwoF := p1218_actual_output_noTwoOvSegments N.data N.wellFormed noTwo A true
  have noTop : F.incidence.NoCTopFixedEnd := fun p _ _ =>
    (F.incidence.isFull_iff_no_fixedEnd).mp fullF (F.incidence.portEdge p)
  have wholeNonempty : (Finset.univ : Finset F.incidence.Atom).Nonempty := by
    obtain ⟨a, member⟩ := nonempty
    exact ⟨atoms.symm ⟨a, by simpa using member⟩, Finset.mem_univ _⟩
  have certificates : ∀ pr ∈ nativeFamily, ctx.ChoiceThreePortPair pr.1 pr.2 := by
    intro pr member
    have originalMember : (decode pr.1, decode pr.2) ∈ family := by
      rw [← exactImage]
      exact Finset.mem_image_of_mem _ member
    have originalPorts := q1217_actual_uniform_strong_pair_ports_choice_three N.data D support
      (evidence _ originalMember).1
    exact q1217_source_uniform_choice_three_actual_free N.data N.wellFormed regular full
      A convex D support pr.1 pr.2 originalPorts
  obtain ⟨steps, _fin, run, terminal, _legal, _output, _elementary, count, fourBound,
      _contextFourBound, rank⟩ := F.incidence.prop125_choice3_ports wfF.linePathWellFormed
        wfF.parentAcyclic regF wfF.atomsHaveTwoTopPorts wfF.atomsHaveTwoBottomPorts noTwoF
        fullF noTop connected wholeNonempty nativeD.eps nativeR
        (native_segment_constant N.data N.wellFormed A support constant)
        F.links F.layers nativeFamily certificates nativeApart
  have invariant := F.incidence.toyUp_initial_invariant
  have mono := F.incidence.monoProperty_initialUpState noTop
  obtain ⟨T, start, recorded, four, _good⟩ := proposition1218_upRun_exists_tally
    wfF.linePathWellFormed wfF.parentAcyclic regF wfF.atomsHaveTwoTopPorts
    wfF.atomsHaveTwoBottomPorts noTwoF run invariant mono terminal
  have components := up_components T steps recorded
  have exclusions := proposition1218_upRun_tally_noExceptional wfF.linePathWellFormed
    wfF.parentAcyclic regF wfF.atomsHaveTwoTopPorts wfF.atomsHaveTwoBottomPorts
    noTwoF run invariant mono recorded
  have shapes : ∀ sa ∈ T.steps, F.incidence.PieceIsTwo sa.1 sa.2 ∨
      F.incidence.PieceIsThree sa.1 sa.2 ∨ F.incidence.PieceIsFour sa.1 sa.2 ∨
      F.incidence.PieceIsThirtyThreeA sa.1 sa.2 := by
    intro sa member
    rcases T.elementary sa member with two | three | fourShape | pair | bad
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inl fourShape))
    · apply Or.inr ∘ Or.inr ∘ Or.inr
      by_contra notA
      exact (exclusions sa member).1 ⟨pair, notA⟩
    · exact ((exclusions sa member).2 bad).elim
  obtain ⟨noB, no44⟩ := q1217_actual_tally_allowed_shape_counts T shapes
  have contextFour := q1217_actual_tally_context_four_count wfF.linePathWellFormed
    wfF.parentAcyclic regF T
  have familyCount : family.card ≤ ctx.goodCount (q1217TallyComponents T) +
      2 * (F.incidence.toyUpCount F.incidence.PieceIsTwo steps +
        F.incidence.toyUpCount F.incidence.PieceIsThirtyThree steps + T.fourCount) := by
    rw [← cardinal, components, four]
    exact count
  have rankInt : (T.fourCount : ℤ) -
      ((F.incidence.toyUpCount F.incidence.PieceIsTwo steps : ℤ) +
        (F.incidence.toyUpCount F.incidence.PieceIsThirtyThree steps : ℤ)) =
      ((Finset.univ : Finset F.incidence.Atom).card : ℤ) - (F.incidence.bondCount : ℤ) := by
    rw [four]
    exact rank
  have cap := (q1217_completed_original_layer_component_cap M N member chosen trace completed
    layer present component).2
  have capInt : (F.incidence.bondCount : ℤ) -
      ((Finset.univ : Finset F.incidence.Atom).card : ℤ) + 1 ≤
      (parameters.recollisionCap : ℤ) := cap
  have countInt : (family.card : ℤ) ≤ (ctx.goodCount (q1217TallyComponents T) : ℤ) +
      2 * ((F.incidence.toyUpCount F.incidence.PieceIsTwo steps : ℤ) +
        (F.incidence.toyUpCount F.incidence.PieceIsThirtyThree steps : ℤ) + (T.fourCount : ℤ)) := by
    exact_mod_cast familyCount
  have fourInt : (T.fourCount : ℤ) ≤ 1 := by exact_mod_cast four.trans_le fourBound
  have numeric : family.card ≤ ctx.goodCount (q1217TallyComponents T) +
      2 * parameters.recollisionCap + 2 := by omega
  refine ⟨T, start, noB, no44, four.trans_le fourBound, contextFour, numeric, ?_⟩
  have operation := q1217_actual_tally_operation (Definition94Variables d F.incidence) T nativeR
  simpa only [start, initialUpState] using operation

/-- The completed selected original component and a uniform physical pair
fiber produce one original Run. Its ordinary context good count is read on
the whole original support, and its Gamma loss comes from that actual
completed layer. This is the SAME replay Run as every recorded step,
normal classification and Four count below. -/
theorem q1217_uniform_completed_original_component_choice_three_run
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (chosen : Finset (AtomLayer M.data.layers.bounds)) (trace : ODeletionPrefix M.data N.data)
    (completed : trace.IsCompletedOriginalLayerRefinement rfl chosen.toList)
    (layer : AtomLayer M.data.layers.bounds) (present : layer ∈ chosen)
    (component : N.data.incidence.BondComponent
      (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    (regular : N.data.incidence.IsRegular) (full : N.data.IsFull)
    (noTwo : N.data.incidence.NoTwoOvSegments)
    {d : ℕ} (D : N.data.incidence.SplittingData d)
    (support : Set (Definition94Variables d N.data.incidence))
    (constant : N.data.incidence.SegmentConstant support) :
    let A := N.data.incidence.componentOfClass
      (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)) component
    let F := generalCutOutputData N.data N.wellFormed A true
    let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
    let nativeR := (q1217ActualOutputState N.data N.wellFormed A true d) '' support
    let nativeCtx : GoodnessContext d F.incidence := ⟨nativeD.eps, nativeR, F.links, F.layers⟩
    let sourceCtx : GoodnessContext d N.data.incidence :=
      ⟨D.eps, support, N.data.links, N.data.layers⟩
    ∀ family : Finset (N.data.incidence.Atom × N.data.incidence.Atom),
      (∀ pr ∈ family, pr.1 ∈ A ∧ pr.2 ∈ A) →
      (∀ pr ∈ family,
        N.data.incidence.ActualUniformStrongPairPorts D support pr.1 pr.2 ∧
        N.data.incidence.PrimitivePair N.data.layers pr.1 pr.2) →
      (∀ pr ∈ family, ∀ pr' ∈ family, pr ≠ pr' → Disjoint (pairAtoms pr) (pairAtoms pr')) →
      ∃ (T : F.incidence.proposition1217Tally) (R : N.data.incidence.proposition1217Run),
        T.start = Finset.univ ∧ T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
        T.fourCount ≤ 1 ∧ GoodnessContext.fourCount (q1217TallyComponents T) = T.fourCount ∧
        R.start = Finset.univ ∧ R.remaining = Finset.univ \ A ∧
        R.steps = T.steps.map
          (fun sa => (Finset.univ \ (A \ sa.1.image decode), sa.2.image decode)) ∧
        R.fourCount = T.fourCount ∧ R.fourCount ≤ 1 ∧
        (∀ sa ∈ R.steps, sa.2 ⊆ A) ∧
        (∀ sa ∈ R.steps, N.data.incidence.PieceIsTwo sa.1 sa.2 ∨
          N.data.incidence.PieceIsThree sa.1 sa.2 ∨ N.data.incidence.PieceIsFour sa.1 sa.2 ∨
          N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
        (∀ sa ∈ R.steps,
          ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsTwo ∨
          ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsThree ∨
          ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsFour ∨
          ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsThirtyThreeA) ∧
        nativeCtx.goodCount (q1217TallyComponents T) ≤
          sourceCtx.goodCount (R.steps.map (fun sa =>
            (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2)) ∧
        family.card ≤ sourceCtx.goodCount (R.steps.map (fun sa =>
          (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2)) +
            2 * parameters.recollisionCap + 2 ∧
        (let tree := OperationTree.ofCuts F.incidence (Definition94Variables d F.incidence)
           (T.steps.map Prod.snd) 0
         let branch := OperationTree.branchOfCuts F.incidence (Definition94Variables d F.incidence)
           (T.steps.map Prod.snd) 0
         let state : OperationTree.State F.incidence (Definition94Variables d F.incidence) :=
           ⟨CutMolecule.optional (CutComponent.remainderOf F.incidence Finset.univ), nativeR⟩
         tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal state ∧
           branch.run state = ⟨q1217TallyComponents T, nativeR⟩) := by
  classical
  intro A F atoms decode nativeD nativeR nativeCtx sourceCtx family inside evidence apart
  obtain ⟨T, start, noB, no44, fourBound, contextFour, count, operation⟩ :=
    uniform_component_numeric M N member chosen trace completed
      layer present component regular full noTwo D support constant family inside evidence apart
  let wfF := generalCutOutputData_wellFormed N.data N.wellFormed A true
  have regF := generalCutOutputData_isRegular N.data N.wellFormed A regular true
  have nativeShapes : ∀ sa ∈ T.steps, F.incidence.PieceIsTwo sa.1 sa.2 ∨
      F.incidence.PieceIsThree sa.1 sa.2 ∨ F.incidence.PieceIsFour sa.1 sa.2 ∨
      F.incidence.PieceIsThirtyThreeA sa.1 sa.2 := by
    intro sa member
    rcases T.elementary sa member with two | three | four | pair | bad
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inl four))
    · apply Or.inr ∘ Or.inr ∘ Or.inr
      by_contra notA
      exact (List.countP_eq_zero.mp noB sa member) (decide_eq_true ⟨pair, notA⟩)
    · exact ((List.countP_eq_zero.mp no44 sa member) (decide_eq_true bad)).elim
  have coarseShapes : ∀ sa ∈ T.steps, F.incidence.PieceIsTwo sa.1 sa.2 ∨
      F.incidence.PieceIsThree sa.1 sa.2 ∨ F.incidence.PieceIsFour sa.1 sa.2 ∨
      F.incidence.PieceIsThirtyThree sa.1 sa.2 := by
    intro sa member
    rcases nativeShapes sa member with two | three | four | pairA
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inl four))
    · exact Or.inr (Or.inr (Or.inr pairA.1))
  obtain ⟨R, rStart, rEnd, recorded, rFour, _coarseOriginalShapes, cuts⟩ :=
    p1218_actual_free_tally_original_run N.data N.wellFormed regular A T start coarseShapes
  let original := N.data.incidence
  let sourceState := fun V : Finset F.incidence.Atom => Finset.univ \ (A \ V.image decode)
  have injective : Function.Injective decode := fun _ _ same => atoms.injective (Subtype.ext same)
  have nativeState (V : Finset F.incidence.Atom) :
      (Finset.univ.filter (fun a : F.incidence.Atom => decode a ∉ A \ V.image decode)) = V := by
    ext a
    have selected : decode a ∈ A := of_decide_eq_true (atoms a).property
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, selected,
      true_and, not_not, Finset.mem_image, injective.eq_iff, exists_eq_right]
  have degree (sa : Finset F.incidence.Atom × Finset F.incidence.Atom)
      (a : F.incidence.Atom) (member : a ∈ sa.2) :
      original.pieceDegree (sourceState sa.1) (sa.2.image decode) (decode a) =
        F.incidence.pieceDegree sa.1 sa.2 a := by
    rw [original.pieceDegree_eq_degreeIn N.wellFormed.linePathWellFormed regular
        (Finset.mem_image.mpr ⟨a, member, rfl⟩),
      F.incidence.pieceDegree_eq_degreeIn wfF.linePathWellFormed regF member]
    have read := p1218_actual_free_output_degree_sdiff N.data N.wellFormed A
      (A \ sa.1.image decode) Finset.sdiff_subset a
    rw [nativeState sa.1] at read
    exact read.symm
  have originalShapes : ∀ sa ∈ R.steps, original.PieceIsTwo sa.1 sa.2 ∨
      original.PieceIsThree sa.1 sa.2 ∨ original.PieceIsFour sa.1 sa.2 ∨
      original.PieceIsThirtyThreeA sa.1 sa.2 := by
    intro sa member
    rw [recorded] at member
    obtain ⟨old, nativeMember, rfl⟩ := List.mem_map.mp member
    rcases nativeShapes old nativeMember with two | three | four | pairA
    · obtain ⟨a, singleton, atTwo⟩ := two
      have member : a ∈ old.2 := by rw [singleton]; simp
      have survives : decode a ∉ A \ old.1.image decode := by
        intro removed
        exact (Finset.mem_sdiff.mp removed).2
          (Finset.mem_image.mpr ⟨a, T.piece_subset old nativeMember member, rfl⟩)
      have nativeAt : F.incidence.PieceIsTwoAt old.1 {a} a := by
        simpa only [singleton] using atTwo
      have read := p1218_actual_free_twoAt N.data N.wellFormed regular A
        (A \ old.1.image decode) Finset.sdiff_subset a survives
      rw [nativeState old.1] at read
      apply Or.inl
      refine ⟨decode a, ?_, ?_⟩
      · change old.2.image decode = {decode a}
        rw [singleton, Finset.image_singleton]
      · simpa only [singleton, Finset.image_singleton] using read nativeAt
    · obtain ⟨a, singleton, value⟩ := three
      have member : a ∈ old.2 := by rw [singleton]; simp
      apply Or.inr ∘ Or.inl
      refine ⟨decode a, ?_, (degree old a member).trans value⟩
      change old.2.image decode = {decode a}
      rw [singleton, Finset.image_singleton]
    · obtain ⟨a, singleton, value⟩ := four
      have member : a ∈ old.2 := by rw [singleton]; simp
      apply Or.inr ∘ Or.inr ∘ Or.inl
      refine ⟨decode a, ?_, (degree old a member).trans value⟩
      change old.2.image decode = {decode a}
      rw [singleton, Finset.image_singleton]
    · apply Or.inr ∘ Or.inr ∘ Or.inr
      have read := p1218_actual_free_thirtyThreeA N.data N.wellFormed regular A
        (A \ old.1.image decode) Finset.sdiff_subset old.2
      rw [nativeState old.1] at read
      exact read (T.piece_subset old nativeMember) pairA
  have componentShapes : ∀ sa ∈ R.steps,
      ((CutComponent.remainderOf original sa.1).piece sa.2).IsTwo ∨
      ((CutComponent.remainderOf original sa.1).piece sa.2).IsThree ∨
      ((CutComponent.remainderOf original sa.1).piece sa.2).IsFour ∨
      ((CutComponent.remainderOf original sa.1).piece sa.2).IsThirtyThreeA := by
    intro sa member
    rcases originalShapes sa member with two | three | four | pairA
    · exact Or.inl ((CutComponent.piece_remainderOf_isTwo_iff original
        N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular sa.1 sa.2).mpr two)
    · exact Or.inr (Or.inl ((CutComponent.piece_remainderOf_isThree_iff original
        N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular sa.1 sa.2).mpr three))
    · exact Or.inr (Or.inr (Or.inl ((CutComponent.piece_remainderOf_isFour_iff original
        N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular sa.1 sa.2).mpr four)))
    · exact Or.inr (Or.inr (Or.inr ((CutComponent.piece_remainderOf_isThirtyThreeA_iff original
        N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular sa.1 sa.2).mpr pairA)))
  obtain ⟨_nonempty, convex, _connected⟩ := q1217_original_layer_component_geometry
    N.data N.wellFormed (AtomLayer.cast trace.bounds_eq layer) component
  have reflected := (q1217_actual_free_uniform_choice_three_context_reflection
    N.data N.wellFormed regular A convex D support T noB no44).2
  have credit : nativeCtx.goodCount (q1217TallyComponents T) ≤
      sourceCtx.goodCount (R.steps.map (fun sa => (CutComponent.remainderOf original sa.1).piece sa.2)) := by
    simpa only [recorded, List.map_map, Function.comp_def] using reflected
  refine ⟨T, R, start, noB, no44, fourBound, contextFour, rStart, rEnd, recorded,
    rFour, rFour.trans_le fourBound, cuts, originalShapes, componentShapes, credit, ?_, operation⟩
  exact count.trans (Nat.add_le_add_right
    (Nat.add_le_add_right credit (2 * parameters.recollisionCap)) 2)


end
end Boltzmann.HardSphere

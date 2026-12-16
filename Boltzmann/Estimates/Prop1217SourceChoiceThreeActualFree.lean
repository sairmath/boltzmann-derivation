module

public import Boltzmann.Estimates.Prop1217ActualDenseChoiceThreeFamily
public import Boltzmann.Estimates.Prop1217SourcePairActualFree

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

private theorem original_pair_bond {M : RawIncidence}
    (path : M.LinePathWellFormed) (_acyclic : M.ParentAcyclic)
    {n n' : M.Atom} (different : n ≠ n') (parent : M.OvParent n n') :
    M.PieceBondBetween Finset.univ {n, n'} n n' := by
  obtain ⟨upper, lower, upperAt, lowerAt, chain⟩ := parent
  obtain ⟨p, ownerP, sideP, edgeP⟩ := M.exists_port_of_edgeAtAtomOnSide upperAt
  obtain ⟨q, ownerQ, sideQ, edgeQ⟩ := M.exists_port_of_edgeAtAtomOnSide lowerAt
  have seesP : M.SeesAtom p n' := Or.inl ⟨sideP, lower, lowerAt, edgeP ▸ chain⟩
  have seesQ : M.SeesAtom q n := Or.inr ⟨sideQ, upper, upperAt, edgeQ ▸ chain⟩
  refine ⟨p, q, ownerP, ownerQ, ?_, ?_, seesP, seesQ⟩
  · exact M.piecePortForm_eq_bond_of_seesAtom path (by simp [SegmentIntact])
      (by simp) (by simpa only [ownerP] using different.symm) seesP
  · exact M.piecePortForm_eq_bond_of_seesAtom path (by simp [SegmentIntact])
      (by simp) (by simpa only [ownerQ] using different) seesQ

private theorem original_pair_shape {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (full : M.IsFull)
    {layers : LayerData M} {n n' : M.Atom} (primitive : M.PrimitivePair layers n n') :
    M.PieceIsFortyFour Finset.univ {n, n'} := by
  have different : n ≠ n' := by
    intro same
    have reach := M.precedes_of_ovParent path primitive.2.1
    subst n'
    exact acyclic n reach
  have degree (a : M.Atom) (member : a ∈ ({n, n'} : Finset M.Atom)) :
      M.pieceDegree Finset.univ {n, n'} a = 4 := by
    rw [M.pieceDegree_eq_degreeIn path regular member, M.degreeIn_univ_eq_degree path acyclic]
    exact (M.forall_degree_eq_four_iff_isFull path acyclic top bottom).mpr full a
  exact ⟨n, n', different, rfl, original_pair_bond path acyclic different primitive.2.1,
    degree n (by simp), degree n' (by simp)⟩

/-- The real original Choice3 port evidence survives the actual free
cut of a parent-convex selected component. -/
theorem q1217_source_choice_three_actual_free
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (full : data.IsFull) (A : Finset data.incidence.Atom)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen data.incidence.Parent a c →
      Relation.TransGen data.incidence.Parent c b → c ∈ A)
    {d : ℕ} (D : data.incidence.SplittingData d) :
    let F := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let nativeD := p1218_actual_output_splittingData data wf A true D
    let nativePoint : Definition94Variables d F.incidence :=
      ((fun e => (nativeD.x e, nativeD.v e)), nativeD.t)
    let sourcePoint : Definition94Variables d data.incidence := ((fun e => (D.x e, D.v e)), D.t)
    ∀ n n',
      data.incidence.definition124IsStronglyDegenerate data.layers D (decode n) (decode n') →
      data.incidence.PrimitivePair data.layers (decode n) (decode n') →
      (GoodnessContext.mk D.eps {sourcePoint} data.links data.layers :
        GoodnessContext d data.incidence).ChoiceThreePortPair (decode n) (decode n') →
      (GoodnessContext.mk nativeD.eps {nativePoint} F.links F.layers :
        GoodnessContext d F.incidence).ChoiceThreePortPair n n'  := by
  intro F atoms decode nativeD nativePoint sourcePoint n n' strong primitive certificate
  let M := data.incidence
  let ports := generalCutOutputPortEquiv data wf A true
  let wfF := generalCutOutputData_wellFormed data wf A true
  have regF := generalCutOutputData_isRegular data wf A regular true
  obtain ⟨kinds, owners, _, _sides, serial⟩ := p1218_actual_output_literal_decoders data wf A true
  have injective : Function.Injective decode := fun _ _ h => atoms.injective (Subtype.ext h)
  have fullF := ActualGeneralFreeFullness.generalCutOutput_free_isFull data wf A full
  have prim := (q1217_source_primitive_strong_actual_free data wf regular A convex D n n'
    strong primitive).2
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
  obtain ⟨sourceDifferent, e, e', owner, owner', _fortyFour, free, free', reg, reg', near⟩ := certificate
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
  have four : (F.incidence.pairPiece n n').IsFortyFour := by
    apply (CutComponent.piece_remainderOf_isFortyFour_iff F.incidence wfF.linePathWellFormed
      wfF.parentAcyclic regF Finset.univ {n, n'}).mpr
    exact original_pair_shape wfF.linePathWellFormed wfF.parentAcyclic regF
      wfF.atomsHaveTwoTopPorts wfF.atomsHaveTwoBottomPorts fullF prim
  have different : n ≠ n' := fun same => sourceDifferent (congrArg decode same)
  refine ⟨different, p, p', atP, atP', four,
    nativeFree p (atP ▸ Finset.mem_insert_self _ _) (read ▸ free),
    nativeFree p' (atP' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (read' ▸ free'),
    nativeRegular p (atP ▸ Finset.mem_insert_self _ _) (read ▸ reg),
    nativeRegular p' (atP' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (read' ▸ reg'), ?_⟩
  have phase (q : F.incidence.Port) :
      (nativeD.x (F.incidence.portEdge q), nativeD.v (F.incidence.portEdge q)) =
        (D.x (M.portEdge (ports q).val), D.v (M.portEdge (ports q).val)) :=
    (p1218_actual_output_splittingData_phase data wf A true D (F.incidence.portEdge q)).trans
      (p1218_actual_free_convex_phase_reader_port data wf A convex d (fun a => (D.x a, D.v a)) q)
  have positions (q : F.incidence.Port) : nativeD.x (F.incidence.portEdge q) =
      D.x (M.portEdge (ports q).val) := congrArg Prod.fst (phase q)
  intro z member
  have same : z = nativePoint := Set.mem_singleton_iff.mp member
  subst z
  change dist (nativeD.x _) (nativeD.x _) ≤ D.epsOneMinusUpsilon
  rw [positions p, positions p', read, read']
  exact near sourcePoint (Set.mem_singleton _)

end Boltzmann.HardSphere

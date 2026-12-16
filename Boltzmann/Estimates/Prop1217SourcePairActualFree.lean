module

public import Boltzmann.Estimates.Prop1217SourceAfterFixingActualFree
public import Boltzmann.Estimates.Prop1217ActualFreeStrongClassification
public import Boltzmann.Estimates.Prop1217ActualFreePrimitiveReflection

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

private theorem parent_iff
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom) :
    let F := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    ∀ n n', F.incidence.OvParent n n' ↔ data.incidence.OvParent (decode n) (decode n') := by
  intro F atoms decode n n'
  let ports := generalCutOutputPortEquiv data wf A true
  obtain ⟨_, owners, _, sides, _⟩ := p1218_actual_output_literal_decoders data wf A true
  constructor
  · rintro ⟨upper, lower, upperAt, lowerAt, chain⟩
    obtain ⟨p, owner, side, edge⟩ := F.incidence.exists_port_of_edgeAtAtomOnSide upperAt
    have sees : F.incidence.SeesAtom p n' := Or.inl ⟨side, lower, lowerAt, by rw [edge]; exact chain⟩
    have originalSees := (p1218_actual_free_output_seesAtom_iff data wf A p n').mp sees
    have originalOwner : data.incidence.portAtom (ports p).val = decode n :=
      (owners p).trans (congrArg decode owner)
    have originalSide : data.incidence.portSide (ports p).val = .bottom := (sides p).symm.trans side
    exact originalOwner ▸ data.incidence.ovParent_of_seesAtom_bottom originalSide originalSees
  · rintro ⟨upper, lower, upperAt, lowerAt, chain⟩
    obtain ⟨p, owner, side, edge⟩ := data.incidence.exists_port_of_edgeAtAtomOnSide upperAt
    have inside : data.incidence.portAtom p ∈ A := by
      rw [owner]
      exact of_decide_eq_true (atoms n).property
    let fp : F.incidence.Port := ports.symm ⟨p, by simpa using inside⟩
    have read : (ports fp).val = p := congrArg Subtype.val (ports.apply_symm_apply _)
    have nativeOwner : F.incidence.portAtom fp = n := by
      apply atoms.injective
      apply Subtype.ext
      change decode (F.incidence.portAtom fp) = decode n
      exact (owners fp).symm.trans ((congrArg data.incidence.portAtom read).trans owner)
    have nativeSide : F.incidence.portSide fp = .bottom := by
      rw [sides fp, read]
      exact side
    have sees : data.incidence.SeesAtom p (decode n') :=
      Or.inl ⟨side, lower, lowerAt, by rw [edge]; exact chain⟩
    have nativeSees : F.incidence.SeesAtom fp n' := by
      apply (p1218_actual_free_output_seesAtom_iff data wf A fp n').mpr
      change data.incidence.SeesAtom (ports fp).val (decode n')
      rw [read]
      exact sees
    exact nativeOwner ▸ F.incidence.ovParent_of_seesAtom_bottom nativeSide nativeSees

/-- The real original pair, its physical strong restrictions and primitive
orientation survive into the same parent-convex actual free output. -/
theorem q1217_source_primitive_strong_actual_free
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen data.incidence.Parent a c →
      Relation.TransGen data.incidence.Parent c b → c ∈ A)
    {d : ℕ} (D : data.incidence.SplittingData d) :
    let F := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let nativeD := p1218_actual_output_splittingData data wf A true D
    ∀ n n',
      data.incidence.definition124IsStronglyDegenerate data.layers D (decode n) (decode n') →
      data.incidence.PrimitivePair data.layers (decode n) (decode n') →
      F.incidence.definition124IsStronglyDegenerate F.layers nativeD n n' ∧
        F.incidence.PrimitivePair F.layers n n' := by
  intro F atoms decode nativeD n n' strong primitive
  let ports := generalCutOutputPortEquiv data wf A true
  let M := data.incidence
  obtain ⟨kinds, owners, _, _, _⟩ := p1218_actual_output_literal_decoders data wf A true
  have injective : Function.Injective decode := fun _ _ h => atoms.injective (Subtype.ext h)
  have prim : F.incidence.PrimitivePair F.layers n n' := by
    refine ⟨primitive.1, (parent_iff data wf A n n').mpr primitive.2.1, ?_⟩
    rintro ⟨chain, nonempty, allC, linked⟩
    apply primitive.2.2
    refine ⟨chain.map decode, fun empty => nonempty (List.map_eq_nil_iff.mp empty), ?_, ?_⟩
    · intro a member
      obtain ⟨b, before, rfl⟩ := List.mem_map.mp member
      exact (kinds b).symm.trans (allC b before)
    · have mapped := List.isChain_map_of_isChain decode
        (fun a b step => (parent_iff data wf A a b).mp step) linked
      simpa only [List.map_cons, List.map_append, List.map_nil] using mapped
  have adjacent : F.incidence.OvAdjacent n n' := by
    rcases strong.1.1 with forward | backward
    · exact Or.inl ((parent_iff data wf A n n').mpr forward)
    · exact Or.inr ((parent_iff data wf A n' n).mpr backward)
  obtain ⟨e, e', first, second, after, nearX, nearV⟩ := strong.2
  let p : F.incidence.Port := ports.symm ⟨e, by
    rw [first.1]
    exact (atoms n).property⟩
  let p' : F.incidence.Port := ports.symm ⟨e', by
    rw [second.1]
    exact (atoms n').property⟩
  have read : (ports p).val = e := congrArg Subtype.val (ports.apply_symm_apply _)
  have read' : (ports p').val = e' := congrArg Subtype.val (ports.apply_symm_apply _)
  have owner : F.incidence.portAtom p = n := by
    apply injective
    exact (owners p).symm.trans ((congrArg M.portAtom read).trans first.1)
  have owner' : F.incidence.portAtom p' = n' := by
    apply injective
    exact (owners p').symm.trans ((congrArg M.portAtom read').trans second.1)
  have form (q : F.incidence.Port) (member : F.incidence.portAtom q ∈ ({n, n'} : Finset _)) :
      F.incidence.piecePortForm Finset.univ {n, n'} q =
        M.piecePortForm Finset.univ {decode n, decode n'} (ports q).val := by
    have r := p1218_actual_free_piece_portForm data wf regular A ∅
      (Finset.empty_subset A) {n, n'} q member
    change F.incidence.piecePortForm (Finset.univ.filter (fun a => decode a ∉ (∅ : Finset M.Atom)))
      {n, n'} q = M.piecePortForm (Finset.univ \ ∅)
        (({n, n'} : Finset F.incidence.Atom).image decode) (ports q).val at r
    simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true,
      Finset.sdiff_empty, Finset.image_insert, Finset.image_singleton] using r
  have phase (q : F.incidence.Port) :
      (nativeD.x (F.incidence.portEdge q), nativeD.v (F.incidence.portEdge q)) =
        (D.x (M.portEdge (ports q).val), D.v (M.portEdge (ports q).val)) :=
    (p1218_actual_output_splittingData_phase data wf A true D (F.incidence.portEdge q)).trans
      (p1218_actual_free_convex_phase_reader_port data wf A convex d (fun a => (D.x a, D.v a)) q)
  have positions (q : F.incidence.Port) : nativeD.x (F.incidence.portEdge q) =
      D.x (M.portEdge (ports q).val) := congrArg Prod.fst (phase q)
  have velocities (q : F.incidence.Port) : nativeD.v (F.incidence.portEdge q) =
      D.v (M.portEdge (ports q).val) := congrArg Prod.snd (phase q)
  refine ⟨⟨⟨adjacent, strong.1.2⟩, p, p', ⟨owner, ?_⟩, ⟨owner', ?_⟩, ?_, ?_, ?_⟩, prim⟩
  · exact (form p (owner ▸ Finset.mem_insert_self _ _)).trans (read ▸ first.2)
  · exact (form p' (owner' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).trans
      (read' ▸ second.2)
  · rcases after with forward | backward
    · apply Or.inl
      apply q1217_source_after_fixing_actual_free data wf regular A n n' p' owner'
      rwa [read']
    · apply Or.inr
      apply q1217_source_after_fixing_actual_free data wf regular A n' n p owner
      rwa [read]
  · change dist (nativeD.x _) (nativeD.x _) ≤ D.epsOneMinusUpsilon
    rw [positions p, positions p', read, read']
    exact nearX
  · change dist (nativeD.v _) (nativeD.v _) ≤ D.epsOneMinusUpsilon
    rw [velocities p, velocities p', read, read']
    exact nearV

end Boltzmann.HardSphere

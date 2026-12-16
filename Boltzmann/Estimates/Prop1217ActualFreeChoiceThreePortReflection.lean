module

public import Boltzmann.Estimates.Prop1217ActualBadChoiceThreePorts
public import Boltzmann.Estimates.Prop1217SourcePairActualFree

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- Retain the actual restored port evidence in the immediate original
physical source, on the same original singleton. -/
theorem q1217_actual_free_choice_three_ports_to_source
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
      (GoodnessContext.mk nativeD.eps {nativePoint} F.links F.layers : GoodnessContext d F.incidence).ChoiceThreePortPair n n' →
      (GoodnessContext.mk D.eps {sourcePoint} data.links data.layers : GoodnessContext d data.incidence).ChoiceThreePortPair (decode n) (decode n') := by
  intro F atoms decode nativeD nativePoint sourcePoint n n' certificate
  let M := data.incidence
  let ports := generalCutOutputPortEquiv data wf A true
  let wfF := generalCutOutputData_wellFormed data wf A true
  have regF := generalCutOutputData_isRegular data wf A regular true
  obtain ⟨kinds, owners, _, sides, serial⟩ := p1218_actual_output_literal_decoders data wf A true
  have injective : Function.Injective decode := fun _ _ h => atoms.injective (Subtype.ext h)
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
  obtain ⟨different, e, e', owner, owner', fortyFour, free, free', reg, reg', near⟩ := certificate
  have sourceDifferent : decode n ≠ decode n' := fun h => different (injective h)
  have sourceOwner : M.portAtom (ports e).val = decode n := (owners e).trans (congrArg decode owner)
  have sourceOwner' : M.portAtom (ports e').val = decode n' := (owners e').trans (congrArg decode owner')
  have sourceFree (q : F.incidence.Port) (hf : (F.incidence.pairPiece n n').IsFreePort q) :
      Y.IsFreePort (ports q).val := by
    refine ⟨?_, (form q hf.1).symm.trans hf.2⟩
    change M.portAtom (ports q).val ∈ ({decode n, decode n'} : Finset _)
    rw [owners]
    rcases Finset.mem_insert.mp hf.1 with eq | eq
    · rw [eq]; simp [decode, atoms]
    · rw [Finset.mem_singleton] at eq
      rw [eq]; simp [decode, atoms]
  have sourceRegular (q : F.incidence.Port) (atQ : F.incidence.portAtom q ∈ ({n, n'} : Finset _))
      (hr : (F.incidence.pairPiece n n').RegularAfterFixing q) :
      Y.RegularAfterFixing (ports q).val := by
    intro isO r linked
    have selected : decide (M.portAtom r ∈ A) = true := by
      rw [← linked.1]
      exact (ports q).property
    let r' : F.incidence.Port := ports.symm ⟨r, selected⟩
    have readR : (ports r').val = r := congrArg Subtype.val (ports.apply_symm_apply _)
    have nativeLinked : F.incidence.SerialPortsAt q r' := by
      apply (serial q r').mpr
      rwa [readR]
    have atR : F.incidence.portAtom r' ∈ ({n, n'} : Finset _) := nativeLinked.1 ▸ atQ
    have nativeO : F.incidence.atomKind (F.incidence.portAtom q) = .O := by
      rw [kinds]
      exact (congrArg M.atomKind (owners q)).symm.trans isO
    have nativeFree := hr nativeO r' nativeLinked
    have originalFree := (form r' atR).symm.trans nativeFree
    rwa [readR] at originalFree
  have degree (a : M.Atom) : Y.degree a = 4 := by
    have notDead (edge : M.Edge) : ¬ Y.dead edge := by
      simp [Y, pairPiece, CutComponent.piece, CutComponent.whole, CutComponent.remainderOf,
        SegmentIntact]
    have zero : Y.fixedPortsAt a = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p member
      exact CutComponent.portForm_ne_fixed_of_not_dead M full Y (notDead _)
        (Finset.mem_filter.mp member).2
    have sum := CutComponent.card_fixedPortsAt_add_degree M wf.atomsHaveTwoTopPorts
      wf.atomsHaveTwoBottomPorts Y a
    rw [zero, Finset.card_empty, Nat.zero_add] at sum
    exact sum
  have sourceBond : Y.BondBetween (decode n) (decode n') := by
    have bond : (F.incidence.pairPiece n n').BondBetween n n' := by
      obtain ⟨a, b, distinct, carrier, bond, _first, _second⟩ := fortyFour
      change ({n, n'} : Finset _) = {a, b} at carrier
      rcases pair_eq_cases distinct carrier.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact bond
      · obtain ⟨p, q, hp, hq, bp, bq, seesP, seesQ⟩ := bond
        exact ⟨q, p, hq, hp, bq, bp, seesQ, seesP⟩
    obtain ⟨p, q, hp, hq, bp, bq, seesP, seesQ⟩ := bond
    refine ⟨(ports p).val, (ports q).val, (owners p).trans (congrArg decode hp),
      (owners q).trans (congrArg decode hq), ?_, ?_, ?_, ?_⟩
    · exact (form p (hp ▸ Finset.mem_insert_self _ _)).symm.trans bp
    · exact (form q (hq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).symm.trans bq
    · exact (p1218_actual_free_output_seesAtom_iff data wf A p n').mp seesP
    · exact (p1218_actual_free_output_seesAtom_iff data wf A q n).mp seesQ
  refine ⟨sourceDifferent, (ports e).val, (ports e').val, sourceOwner, sourceOwner',
    ⟨decode n, decode n', sourceDifferent, rfl, sourceBond, degree _, degree _⟩,
    sourceFree e free, sourceFree e' free', sourceRegular e free.1 reg,
    sourceRegular e' free'.1 reg', ?_⟩
  have phase (q : F.incidence.Port) :
      (nativeD.x (F.incidence.portEdge q), nativeD.v (F.incidence.portEdge q)) =
        (D.x (M.portEdge (ports q).val), D.v (M.portEdge (ports q).val)) :=
    (p1218_actual_output_splittingData_phase data wf A true D (F.incidence.portEdge q)).trans
      (p1218_actual_free_convex_phase_reader_port data wf A convex d (fun a => (D.x a, D.v a)) q)
  have positions (q : F.incidence.Port) : nativeD.x (F.incidence.portEdge q) =
      D.x (M.portEdge (ports q).val) := congrArg Prod.fst (phase q)
  have nativeNear := near nativePoint (Set.mem_singleton _)
  change dist (nativeD.x _) (nativeD.x _) ≤ D.epsOneMinusUpsilon at nativeNear
  rw [positions e, positions e'] at nativeNear
  intro z member
  have same : z = sourcePoint := Set.mem_singleton_iff.mp member
  subst z
  exact nativeNear

end Boltzmann.HardSphere

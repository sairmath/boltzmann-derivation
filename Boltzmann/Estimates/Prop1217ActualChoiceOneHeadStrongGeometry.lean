module

public import Boltzmann.Estimates.Prop1217ActualPairAfterFixing
public import Boltzmann.Estimates.Prop1217ActualFreeAfterFixing
public import Boltzmann.Molecule.Cutting.GainBranches
public import Boltzmann.Molecule.Cutting.Prop125Choice3
public import Boltzmann.Molecule.Cutting.Prop1218ActualOutputSplittingData
public import Boltzmann.Molecule.Cutting.Prop1218ActualOutputNoTwo
public import Boltzmann.Molecule.ActualGeneralFreeFullness

/-!
# One physical port witness for the actual Choice1 pair

The original bad-{33A} singleton producer supplies one fixed end at each
atom. Restore those SAME original ports once. Their actual free forms,
both regular-after-fixing conditions, oriented raw-afterfix shape, and
original position AND velocity restrictions remain in one certificate.

Reflection through the actual free output decodes those ports literally
and retains both original physical readers. It never replaces this
certificate by two independent existential witnesses for raw strong
degeneracy and Choice3. The certificate supplies the missing original
physical input to the subsequent rebased-head and same-Q consumer; it
does not assert a native head shape or an integral estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

/-- The SAME restored original ports carry every physical pair condition
required by the actual marked-{44} strong-close consumer. -/
def ActualStrongPairPorts (M : RawIncidence) {d : ℕ} (D : M.SplittingData d)
    (n n' : M.Atom) : Prop :=
  n ≠ n' ∧ ∃ e e' : M.Port,
    M.portAtom e = n ∧ M.portAtom e' = n' ∧
    (M.pairPiece n n').IsFortyFour ∧
    (M.pairPiece n n').IsFreePort e ∧ (M.pairPiece n n').IsFreePort e' ∧
    (M.pairPiece n n').RegularAfterFixing e ∧
    (M.pairPiece n n').RegularAfterFixing e' ∧
    (M.IsThirtyThreeAAfterFixing Finset.univ n n' e' ∨
      M.IsThirtyThreeAAfterFixing Finset.univ n' n e) ∧
    dist (D.x (M.portEdge e)) (D.x (M.portEdge e')) ≤ D.epsOneMinusUpsilon ∧
    dist (D.v (M.portEdge e)) (D.v (M.portEdge e')) ≤ D.epsOneMinusUpsilon

/-- Reversing the ordered pair reverses the SAME ports and afterfix branch. -/
theorem ActualStrongPairPorts.symm {M : RawIncidence} {d : ℕ}
    {D : M.SplittingData d} {n n' : M.Atom} (h : M.ActualStrongPairPorts D n n') :
    M.ActualStrongPairPorts D n' n := by
  obtain ⟨different, e, e', owner, owner', shape, free, free', regular, regular',
    after, nearX, nearV⟩ := h
  have piece : M.pairPiece n' n = M.pairPiece n n' := by
    simp only [pairPiece, Finset.pair_comm n' n]
  refine ⟨different.symm, e', e, owner', owner, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [piece]
  · rwa [piece]
  · rwa [piece]
  · rwa [piece]
  · rwa [piece]
  · exact after.symm
  · simpa only [dist_comm] using nearX
  · simpa only [dist_comm] using nearV

end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- The linked physical certificate supplies the existing Choice3 port
input while retaining its stronger SAME-port fields for Choice1. -/
theorem q1217_actual_strong_pair_ports_choice_three
    (data : MoleculeData) {d : ℕ} (D : data.incidence.SplittingData d)
    {n n' : data.incidence.Atom} (certificate : data.incidence.ActualStrongPairPorts D n n') :
    (GoodnessContext.mk D.eps {((fun e => (D.x e, D.v e)), D.t)} data.links data.layers :
      GoodnessContext d data.incidence).ChoiceThreePortPair n n' := by
  obtain ⟨different, e, e', owner, owner', shape, free, free', regular, regular',
    _after, nearX, _nearV⟩ := certificate
  refine ⟨different, e, e', owner, owner', shape, free, free', regular, regular', ?_⟩
  intro point member
  have same : point = ((fun edge => (D.x edge, D.v edge)), D.t) :=
    Set.mem_singleton_iff.mp member
  subst point
  exact nearX

/-- Preserve the original Definition12.4 predicate when its primitive
orientation is already supplied, using the SAME linked physical ports. -/
theorem q1217_actual_strong_pair_ports_strongly_degenerate
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    {d : ℕ} (D : data.incidence.SplittingData d) {n n' : data.incidence.Atom}
    (primitive : data.incidence.PrimitivePair data.layers n n')
    (certificate : data.incidence.ActualStrongPairPorts D n n') :
    data.incidence.definition124IsStronglyDegenerate data.layers D n n' := by
  obtain ⟨_different, e, e', owner, owner', _shape, free, free', _regular, _regular',
    after, nearX, nearV⟩ := certificate
  have rawFree (p : data.incidence.Port) (freePort : (data.incidence.pairPiece n n').IsFreePort p) :
      data.incidence.piecePortForm Finset.univ {n, n'} p = .nonemptyEnd .free :=
    (CutComponent.piece_remainderOf_portForm data.incidence wf.linePathWellFormed
      wf.parentAcyclic regular Finset.univ {n, n'} freePort.1).symm.trans freePort.2
  exact ⟨⟨Or.inl primitive.2.1, primitive.1⟩, e, e',
    ⟨owner, rawFree e free⟩, ⟨owner', rawFree e' free'⟩, after, nearX, nearV⟩

/-- A real bad-{33A} singleton produces all fields on its SAME original
fixed ends, including velocity and both regular-after-fixing clauses. -/
theorem q1217_actual_bad33A_strong_pair_ports
    {data : MoleculeData} (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (full : data.incidence.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments) {d : ℕ}
    (D : data.incidence.SplittingData d) (gain : InitialGainSet data)
    (T : data.incidence.proposition1217Tally)
    (history : OperationTree data.incidence (Definition94Variables d data.incidence))
    (branch : history.Branch) (i : ℕ) (X : data.incidence.CutComponent)
    (shape : X.IsThirtyThreeA) :
    let point : Definition94Variables d data.incidence := ((fun e => (D.x e, D.v e)), D.t)
    let output := branch.run ⟨q1217TallyComponents T, {point}⟩
    let ctx : GoodnessContext d data.incidence :=
      ⟨D.eps, output.restriction, data.links, data.layers⟩
    ¬ InitialGainGoodness.Component.IsGood gain ctx (output.molecule.take i) X →
    ∃ n n', n ≠ n' ∧ X.atoms = {n, n'} ∧
      data.layers.atomLayer n = data.layers.atomLayer n' ∧
      data.incidence.ActualStrongPairPorts D n n' := by
  intro point output ctx bad
  obtain ⟨present, n, n', different, atoms, e, e', fixed, owner, fixed', owner',
    layers, nearX, nearV, _nearT⟩ :=
    q1217_actual_singleton_bad33A_geometry wf D gain T history branch i X shape bad
  have pairShape : X.BondBetween n n' ∧ X.degree n = 3 ∧ X.degree n' = 3 := by
    obtain ⟨a, b, distinct, carrier, bond, first, second⟩ := shape.1
    rcases pair_eq_cases distinct (carrier.symm.trans atoms) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨bond, first, second⟩
    · obtain ⟨p, q, hp, hq, bp, bq, seesP, seesQ⟩ := bond
      exact ⟨⟨q, p, hq, hp, bq, bp, seesQ, seesP⟩, second, first⟩
  have bondReverse : X.BondBetween n' n := by
    obtain ⟨p, q, hp, hq, bp, bq, seesP, seesQ⟩ := pairShape.1
    exact ⟨q, p, hq, hp, bq, bp, seesQ, seesP⟩
  obtain ⟨four, restoredFree, restoredRegular⟩ :=
    q1217_actual_pair_restores_fixed_ports wf.linePathWellFormed full noTwo
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts different atoms pairShape.1
  have after : data.incidence.IsThirtyThreeAAfterFixing Finset.univ n n' e' ∨
      data.incidence.IsThirtyThreeAAfterFixing Finset.univ n' n e := by
    obtain ⟨a, b, distinct, carrier, two⟩ := shape.2
    rcases pair_eq_cases distinct (carrier.symm.trans atoms) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (q1217_actual_pair_after_fixing wf.linePathWellFormed wf.parentAcyclic
        regular full noTwo wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts
        different pairShape.1 pairShape.2.2 two owner' fixed')
    · exact Or.inr (q1217_actual_pair_after_fixing wf.linePathWellFormed wf.parentAcyclic
        regular full noTwo wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts
        different.symm bondReverse pairShape.2.1 two owner fixed)
  refine ⟨n, n', different, atoms, layers, different, e, e', owner, owner', four,
    restoredFree e fixed, restoredFree e' fixed', restoredRegular e fixed,
    restoredRegular e' fixed', after, ?_, ?_⟩
  · exact nearX point present
  · exact nearV point present

/-- Decode the SAME native restored ports through the actual free-output
port equivalence, retaining raw afterfix and both original x/v readers. -/
theorem q1217_actual_free_strong_pair_ports_to_source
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
    ∀ n n', F.incidence.ActualStrongPairPorts nativeD n n' →
      data.incidence.ActualStrongPairPorts D (decode n) (decode n') := by
  intro F atoms decode nativeD n n' certificate
  let M := data.incidence
  let ports := generalCutOutputPortEquiv data wf A true
  let wfF := generalCutOutputData_wellFormed data wf A true
  have regF := generalCutOutputData_isRegular data wf A regular true
  obtain ⟨kinds, owners, _, _sides, serial⟩ := p1218_actual_output_literal_decoders data wf A true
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
  obtain ⟨different, e, e', owner, owner', fortyFour, free, free', reg, reg', after,
    nearX, nearV⟩ := certificate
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
  have sourceAfter : M.IsThirtyThreeAAfterFixing Finset.univ (decode n) (decode n') (ports e').val ∨
      M.IsThirtyThreeAAfterFixing Finset.univ (decode n') (decode n) (ports e).val := by
    rcases after with forward | backward
    · exact Or.inl (q1217_actual_free_after_fixing data wf regular A n n' e' owner' forward)
    · exact Or.inr (q1217_actual_free_after_fixing data wf regular A n' n e owner backward)
  have phase (q : F.incidence.Port) :
      (nativeD.x (F.incidence.portEdge q), nativeD.v (F.incidence.portEdge q)) =
        (D.x (M.portEdge (ports q).val), D.v (M.portEdge (ports q).val)) :=
    (p1218_actual_output_splittingData_phase data wf A true D (F.incidence.portEdge q)).trans
      (p1218_actual_free_convex_phase_reader_port data wf A convex d (fun a => (D.x a, D.v a)) q)
  have positions (q : F.incidence.Port) : nativeD.x (F.incidence.portEdge q) =
      D.x (M.portEdge (ports q).val) := congrArg Prod.fst (phase q)
  have velocities (q : F.incidence.Port) : nativeD.v (F.incidence.portEdge q) =
      D.v (M.portEdge (ports q).val) := congrArg Prod.snd (phase q)
  refine ⟨sourceDifferent, (ports e).val, (ports e').val, sourceOwner, sourceOwner',
    ⟨decode n, decode n', sourceDifferent, rfl, sourceBond, degree _, degree _⟩,
    sourceFree e free, sourceFree e' free', sourceRegular e free.1 reg,
    sourceRegular e' free'.1 reg', sourceAfter, ?_, ?_⟩
  · change dist (nativeD.x _) (nativeD.x _) ≤ D.epsOneMinusUpsilon at nearX
    rwa [positions e, positions e'] at nearX
  · change dist (nativeD.v _) (nativeD.v _) ≤ D.epsOneMinusUpsilon at nearV
    rwa [velocities e, velocities e'] at nearV

/-- The actual free-output bad singleton produces a linked certificate on
the immediate ORIGINAL source, retaining its literal atom carrier and layer. -/
theorem q1217_actual_free_bad33A_original_strong_pair_ports
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (full : data.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
    (A : Finset data.incidence.Atom)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen data.incidence.Parent a c →
      Relation.TransGen data.incidence.Parent c b → c ∈ A)
    {d : ℕ} (D : data.incidence.SplittingData d) :
    let F := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let nativeD := p1218_actual_output_splittingData data wf A true D
    ∀ (gain : InitialGainSet F) (T : F.incidence.proposition1217Tally)
      (history : OperationTree F.incidence (Definition94Variables d F.incidence))
      (branch : history.Branch) (i : ℕ) (X : F.incidence.CutComponent),
      X.IsThirtyThreeA →
      let point : Definition94Variables d F.incidence :=
        ((fun e => (nativeD.x e, nativeD.v e)), nativeD.t)
      let output := branch.run ⟨q1217TallyComponents T, {point}⟩
      let ctx : GoodnessContext d F.incidence :=
        ⟨nativeD.eps, output.restriction, F.links, F.layers⟩
      ¬ InitialGainGoodness.Component.IsGood gain ctx (output.molecule.take i) X →
      ∃ n n', n ≠ n' ∧ X.atoms = {n, n'} ∧
        data.layers.atomLayer (decode n) = data.layers.atomLayer (decode n') ∧
        data.incidence.ActualStrongPairPorts D (decode n) (decode n') := by
  intro F atoms decode nativeD gain T history branch i X shape point output ctx bad
  obtain ⟨n, n', different, pair, layers, certificate⟩ :=
    q1217_actual_bad33A_strong_pair_ports (generalCutOutputData_wellFormed data wf A true)
      (generalCutOutputData_isRegular data wf A regular true)
      (ActualGeneralFreeFullness.generalCutOutput_free_isFull data wf A full)
      (p1218_actual_output_noTwoOvSegments data wf noTwo A true)
      nativeD gain T history branch i X shape bad
  exact ⟨n, n', different, pair, layers,
    q1217_actual_free_strong_pair_ports_to_source data wf regular full A convex D n n' certificate⟩

end Boltzmann.HardSphere

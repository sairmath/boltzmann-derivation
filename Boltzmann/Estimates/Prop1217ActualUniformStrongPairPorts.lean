module

public import Boltzmann.Estimates.Prop1217ActualPrimitivePortCellSplitting
public import Boltzmann.Estimates.Prop1217ActualChoiceOneHeadStrongGeometry
public import Boltzmann.Estimates.Prop1217ActualFreePrimitiveReflection
public import Boltzmann.Estimates.Prop1217ActualOutputStateMeasurability

/-!
# SAME physical pair ports on an actual whole profile cell

The actual final-component position/velocity splitting selects its two
fixed ports before reading any state. Restore those SAME ports in the
full ambient molecule. Actual free forms, both regular-after-fixing
conditions and oriented raw-afterfix geometry are fixed once, while both
physical near inequalities hold throughout the unchanged profile cell.

The literal actual-output state reader reflects this one certificate to
the original source on the exact preimage of the cell. The ports remain
outside the state quantifier. This supplies the physical entire-cell
input to the actual Choice1 same-Q pair estimate, without a singleton
restriction or an integral-success premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

/-- Fixed pair geometry and one pair of ports for BOTH physical near
conditions on the entire support. The threshold and metadata are D's. -/
def ActualUniformStrongPairPorts (M : RawIncidence) {d : ℕ} (D : M.SplittingData d)
    (R : Set (Definition94Variables d M)) (n n' : M.Atom) : Prop :=
  n ≠ n' ∧ ∃ e e' : M.Port,
    M.portAtom e = n ∧ M.portAtom e' = n' ∧
    (M.pairPiece n n').IsFortyFour ∧
    (M.pairPiece n n').IsFreePort e ∧ (M.pairPiece n n').IsFreePort e' ∧
    (M.pairPiece n n').RegularAfterFixing e ∧
    (M.pairPiece n n').RegularAfterFixing e' ∧
    (M.IsThirtyThreeAAfterFixing Finset.univ n n' e' ∨
      M.IsThirtyThreeAAfterFixing Finset.univ n' n e) ∧
    (∀ z ∈ R, dist (z.1 (M.portEdge e)).1 (z.1 (M.portEdge e')).1 ≤
      D.epsOneMinusUpsilon) ∧
    (∀ z ∈ R, dist (z.1 (M.portEdge e)).2 (z.1 (M.portEdge e')).2 ≤
      D.epsOneMinusUpsilon)

/-- Evaluation retains every fixed geometric field of the uniform
certificate and gives the existing physical certificate at that state. -/
theorem ActualUniformStrongPairPorts.atState {M : RawIncidence} {d : ℕ}
    {D : M.SplittingData d} {R : Set (Definition94Variables d M)} {n n' : M.Atom}
    (certificate : M.ActualUniformStrongPairPorts D R n n')
    (z : Definition94Variables d M) (member : z ∈ R) :
    M.ActualStrongPairPorts (Boltzmann.HardSphere.q1217PhysicalStateData D z) n n' := by
  obtain ⟨different, e, e', owner, owner', shape, free, free', regular, regular',
    after, nearX, nearV⟩ := certificate
  exact ⟨different, e, e', owner, owner', shape, free, free', regular, regular',
    after, nearX z member, nearV z member⟩

/-- Reverse the SAME ports and afterfix branch on the whole support. -/
theorem ActualUniformStrongPairPorts.symm {M : RawIncidence} {d : ℕ}
    {D : M.SplittingData d} {R : Set (Definition94Variables d M)} {n n' : M.Atom}
    (certificate : M.ActualUniformStrongPairPorts D R n n') :
    M.ActualUniformStrongPairPorts D R n' n := by
  obtain ⟨different, e, e', owner, owner', shape, free, free', regular, regular',
    after, nearX, nearV⟩ := certificate
  have piece : M.pairPiece n' n = M.pairPiece n n' := by
    simp only [pairPiece, Finset.pair_comm n' n]
  refine ⟨different.symm, e', e, owner', owner, ?_, ?_, ?_, ?_, ?_, after.symm, ?_, ?_⟩
  · rwa [piece]
  · rwa [piece]
  · rwa [piece]
  · rwa [piece]
  · rwa [piece]
  · intro z member
    simpa only [dist_comm] using nearX z member
  · intro z member
    simpa only [dist_comm] using nearV z member

/-- Restricting the same physical cell keeps its chosen ports. -/
theorem ActualUniformStrongPairPorts.restrict {M : RawIncidence} {d : ℕ}
    {D : M.SplittingData d} {R S : Set (Definition94Variables d M)} {n n' : M.Atom}
    (certificate : M.ActualUniformStrongPairPorts D R n n') (subset : S ⊆ R) :
    M.ActualUniformStrongPairPorts D S n n' := by
  obtain ⟨different, e, e', owner, owner', shape, free, free', regular, regular',
    after, nearX, nearV⟩ := certificate
  exact ⟨different, e, e', owner, owner', shape, free, free', regular, regular', after,
    (fun z member => nearX z (subset member)), fun z member => nearV z (subset member)⟩

end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

noncomputable section

/-- The uniform certificate supplies the original Choice3 input on this
entire support, without forgetting its additional SAME-port fields. -/
theorem q1217_actual_uniform_strong_pair_ports_choice_three
    (data : MoleculeData) {d : ℕ} (D : data.incidence.SplittingData d)
    (R : Set (Definition94Variables d data.incidence)) {n n' : data.incidence.Atom}
    (certificate : data.incidence.ActualUniformStrongPairPorts D R n n') :
    (GoodnessContext.mk D.eps R data.links data.layers :
      GoodnessContext d data.incidence).ChoiceThreePortPair n n' := by
  obtain ⟨different, e, e', owner, owner', shape, free, free', regular, regular',
    _after, nearX, _nearV⟩ := certificate
  exact ⟨different, e, e', owner, owner', shape, free, free', regular, regular', nearX⟩

/-- The real fixed-port profile produces one restored physical pair on
the whole cell. No uniform-close or target-geometry input is supplied. -/
theorem q1217_actual_primitive_port_cell_linked_geometry
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (full : data.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments) {d : ℕ}
    (D : data.incidence.SplittingData d) (gain : InitialGainSet data)
    (mol : data.incidence.CutMolecule) (R : Set (Definition94Variables d data.incidence))
    (code : Fin (q1217ActualPrimitivePortCellSplitting data wf mol d D.eps).numCases)
    (i : Fin mol.length) (shape : (mol[i.val]).IsThirtyThreeA) :
    let cell := q1217ActualPrimitivePortCell data wf mol d D.eps R code
    let ctx : GoodnessContext d data.incidence := ⟨D.eps, cell, data.links, data.layers⟩
    ¬ InitialGainGoodness.Component.IsGood gain ctx (mol.take i.val) (mol[i.val]) →
      cell.Nonempty ∧ ∃ n n', n ≠ n' ∧ (mol[i.val]).atoms = {n, n'} ∧
        data.layers.atomLayer n = data.layers.atomLayer n' ∧
        data.incidence.ActualUniformStrongPairPorts D cell n n' := by
  intro cell ctx bad
  obtain ⟨present, n, n', different, atoms, e, e', fixed, owner, fixed', owner',
    _unique, _unique', layers, nearX, nearV⟩ :=
    q1217_actual_primitive_port_cell_geometry data wf mol D.eps gain R code i shape bad
  have pairShape : (mol[i.val]).BondBetween n n' ∧
      (mol[i.val]).degree n = 3 ∧ (mol[i.val]).degree n' = 3 := by
    obtain ⟨a, b, distinct, carrier, bond, first, second⟩ := shape.1
    rcases pair_eq_cases distinct (carrier.symm.trans atoms) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨bond, first, second⟩
    · obtain ⟨p, q, hp, hq, bp, bq, seesP, seesQ⟩ := bond
      exact ⟨⟨q, p, hq, hp, bq, bp, seesQ, seesP⟩, second, first⟩
  have bondReverse : (mol[i.val]).BondBetween n' n := by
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
  exact ⟨present, n, n', different, atoms, layers, different, e, e', owner, owner',
    four, restoredFree e fixed, restoredFree e' fixed', restoredRegular e fixed,
    restoredRegular e' fixed', after, nearX, nearV⟩

/-- Decode the chosen ports ONCE. Their geometry and both physical
readers hold throughout the exact original-state preimage of the cell. -/
theorem q1217_actual_free_uniform_strong_pair_ports_to_source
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
    ∀ (R : Set (Definition94Variables d F.incidence)) n n',
      F.incidence.ActualUniformStrongPairPorts nativeD R n n' →
      data.incidence.ActualUniformStrongPairPorts D
        ((q1217ActualOutputState data wf A true d) ⁻¹' R) (decode n) (decode n') := by
  intro F atoms decode nativeD R n n' certificate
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
  have phase (z : Definition94Variables d M) (q : F.incidence.Port) :
      (q1217ActualOutputState data wf A true d z).1 (F.incidence.portEdge q) =
        z.1 (M.portEdge (ports q).val) :=
    p1218_actual_free_convex_phase_reader_port data wf A convex d z.1 q
  refine ⟨sourceDifferent, (ports e).val, (ports e').val, sourceOwner, sourceOwner',
    ⟨decode n, decode n', sourceDifferent, rfl, sourceBond, degree _, degree _⟩,
    sourceFree e free, sourceFree e' free', sourceRegular e free.1 reg,
    sourceRegular e' free'.1 reg', sourceAfter, ?_, ?_⟩
  · intro z member
    have near := nearX (q1217ActualOutputState data wf A true d z) member
    change dist ((q1217ActualOutputState data wf A true d z).1 _).1
      ((q1217ActualOutputState data wf A true d z).1 _).1 ≤ D.epsOneMinusUpsilon at near
    rwa [phase z e, phase z e'] at near
  · intro z member
    have near := nearV (q1217ActualOutputState data wf A true d z) member
    change dist ((q1217ActualOutputState data wf A true d z).1 _).2
      ((q1217ActualOutputState data wf A true d z).1 _).2 ≤ D.epsOneMinusUpsilon at near
    rwa [phase z e, phase z e'] at near

/-- Apply the real cell producer to the SAME final list of the actual
free-output refinement. The finished field is the output of the finite
Ov charge refinement. Restrict it to this cell, then a genuine bad
component forces a primitive orientation. Reflect that orientation and
the uniform SAME-port certificate to the original source. -/
theorem q1217_actual_free_primitive_port_cell_original_linked_geometry
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (full : data.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments) (A : Finset data.incidence.Atom)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen data.incidence.Parent a c →
      Relation.TransGen data.incidence.Parent c b → c ∈ A)
    {d : ℕ} (D : data.incidence.SplittingData d) :
    let F := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let nativeD := p1218_actual_output_splittingData data wf A true D
    ∀ (mol : F.incidence.CutMolecule) (R : Set (Definition94Variables d F.incidence))
      (gain : InitialGainSet F)
      (_finished : ∀ j X, mol[j]? = some X → X.IsThirtyThreeA →
        ∀ n n', X.atoms = {n, n'} → F.incidence.OvParent n n' →
          ¬ F.incidence.PrimitivePair F.layers n n' →
          InitialGainGoodness.Component.IsGood gain
            (GoodnessContext.mk nativeD.eps R F.links F.layers) (mol.take j) X)
      (code : Fin (q1217ActualPrimitivePortCellSplitting F
        (generalCutOutputData_wellFormed data wf A true) mol d nativeD.eps).numCases)
      (i : Fin mol.length) (_shape : (mol[i.val]).IsThirtyThreeA),
    let cell := q1217ActualPrimitivePortCell F
      (generalCutOutputData_wellFormed data wf A true) mol d nativeD.eps R code
    let ctx : GoodnessContext d F.incidence := ⟨nativeD.eps, cell, F.links, F.layers⟩
    ¬ InitialGainGoodness.Component.IsGood gain ctx (mol.take i.val) (mol[i.val]) →
      cell.Nonempty ∧ ∃ n n', n ≠ n' ∧ (mol[i.val]).atoms = {n, n'} ∧
        data.layers.atomLayer (decode n) = data.layers.atomLayer (decode n') ∧
        data.incidence.ActualUniformStrongPairPorts D
          ((q1217ActualOutputState data wf A true d) ⁻¹' cell) (decode n) (decode n') ∧
        (data.incidence.PrimitivePair data.layers (decode n) (decode n') ∨
          data.incidence.PrimitivePair data.layers (decode n') (decode n)) := by
  intro F atoms decode nativeD mol R gain finished code i shape cell ctx bad
  let wfF := generalCutOutputData_wellFormed data wf A true
  have regF := generalCutOutputData_isRegular data wf A regular true
  have fullF := ActualGeneralFreeFullness.generalCutOutput_free_isFull data wf A full
  have noTwoF := p1218_actual_output_noTwoOvSegments data wf noTwo A true
  obtain ⟨present, n, n', different, carrier, layers, certificate⟩ :=
    q1217_actual_primitive_port_cell_linked_geometry F wfF regF fullF noTwoF
      nativeD gain mol R code i shape bad
  have bond : (mol[i.val]).BondBetween n n' := by
    obtain ⟨a, b, distinct, pair, bond, _first, _second⟩ := shape.1
    rcases pair_eq_cases distinct (pair.symm.trans carrier) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact bond
    · obtain ⟨p, q, hp, hq, bp, bq, seesP, seesQ⟩ := bond
      exact ⟨q, p, hq, hp, bq, bp, seesQ, seesP⟩
  have adjacent : F.incidence.OvAdjacent n n' := by
    obtain ⟨p, _q, atN, _atN', _bp, _bq, sees, _⟩ := bond
    cases side : F.incidence.portSide p with
    | bottom => exact Or.inl (atN ▸ F.incidence.ovParent_of_seesAtom_bottom side sees)
    | top => exact Or.inr (atN ▸ F.incidence.ovParent_of_seesAtom_top side sees)
  have subset : cell ⊆ R := q1217_actual_primitive_port_cell_subset F wfF mol d nativeD.eps R code
  have primitive : F.incidence.PrimitivePair F.layers n n' ∨
      F.incidence.PrimitivePair F.layers n' n := by
    rcases adjacent with forward | backward
    · apply Or.inl
      by_contra nonprimitive
      exact bad (q1217_actual_corrected_good_restrict subset gain
        (finished i.val (mol[i.val]) (List.getElem?_eq_getElem i.isLt) shape
          n n' carrier forward nonprimitive))
    · apply Or.inr
      by_contra nonprimitive
      exact bad (q1217_actual_corrected_good_restrict subset gain
        (finished i.val (mol[i.val]) (List.getElem?_eq_getElem i.isLt) shape
          n' n (carrier.trans (Finset.pair_comm n n')) backward nonprimitive))
  have sourceCertificate := q1217_actual_free_uniform_strong_pair_ports_to_source data wf regular full
    A convex D cell n n' certificate
  refine ⟨present, n, n', different, carrier, layers, sourceCertificate, ?_⟩
  rcases primitive with forward | backward
  · exact Or.inl (q1217_actual_free_primitive_to_source data wf A convex n n' forward)
  · exact Or.inr (q1217_actual_free_primitive_to_source data wf A convex n' n backward)

end
end Boltzmann.HardSphere

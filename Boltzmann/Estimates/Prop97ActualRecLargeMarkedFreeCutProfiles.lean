module

public import Boltzmann.Estimates.Prop97ActualRecLargeMarkedFreeEdgeCarrier
public import Boltzmann.Molecule.Cutting.Elementary
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoFirstRun

/-!
# The actual cut profiles of the same marked free carrier

The maps come from the fixed original marked selection and its full edge
and port decoders. Local seriality transports the O chains used by cuts;
no initial-link or whole particle-line isomorphism is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open MoleculeData.GeneralCutComponents

noncomputable section

attribute [local instance] Classical.propDecidable

private structure CutCarrier (source target : RawIncidence) where
  atoms : source.Atom ≃ target.Atom
  edges : source.Edge ≃ target.Edge
  ports : source.Port ≃ target.Port
  kinds : ∀ atom, target.atomKind (atoms atom) = source.atomKind atom
  owners : ∀ port, target.portAtom (ports port) = atoms (source.portAtom port)
  incident : ∀ port, target.portEdge (ports port) = edges (source.portEdge port)
  sides : ∀ port, target.portSide (ports port) = source.portSide port
  forms : ∀ edge, target.edgeForm (edges edge) = source.edgeForm edge
  serial : ∀ first second, target.SerialPortsAt (ports first) (ports second) ↔
    source.SerialPortsAt first second

private def marked_carrier
    (data : MoleculeData) (wf : data.WellFormed) (R : data.layers.Refinement)
    (empty : R.deleted = ∅)
    (ordered : ∀ a b : data.incidence.Atom, data.incidence.Parent a b →
      (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer data.layers.bounds) {J : Type*}
    (X : J → Finset data.incidence.Atom) :
    let Y := data.incidence.p1211MarkedUnion (R.atomsThinIcc lower upper) X
    CutCarrier (data.toyCutOutput wf Y true).incidence
      (generalCutOutputData data wf Y true).incidence := by
  intro Y
  refine ⟨q97ActualMarkedFreeAtomEquiv data wf Y,
    q97ActualMarkedFreeEdgeEquiv data wf R empty ordered lower upper X,
    q97ActualMarkedFreePortEquiv data wf Y, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (q97_actual_marked_free_local_incidence data wf Y).1
  · exact (q97_actual_marked_free_local_incidence data wf Y).2.1
  · intro port
    exact ((q97_actual_marked_free_edge_carrier_readback
      data wf R empty ordered lower upper X).1 port).symm
  · exact (q97_actual_marked_free_local_incidence data wf Y).2.2.1
  · exact (q97_actual_marked_free_edge_carrier_readback
      data wf R empty ordered lower upper X).2
  · exact (q97_actual_marked_free_local_incidence data wf Y).2.2.2

private theorem carrier_incident
    {source target : RawIncidence} (maps : CutCarrier source target)
    (atom : source.Atom) (edge : source.Edge) (side : Side) :
    target.EdgeAtAtomOnSide (maps.atoms atom) side (maps.edges edge) ↔
      source.EdgeAtAtomOnSide atom side edge := by
  rw [target.edgeAtAtomOnSide_iff, source.edgeAtAtomOnSide_iff]
  constructor
  · rintro ⟨native, owner, localSide, incident⟩
    obtain ⟨port, rfl⟩ := maps.ports.surjective native
    rw [maps.owners] at owner
    rw [maps.sides] at localSide
    rw [maps.incident] at incident
    exact ⟨port, maps.atoms.injective owner, localSide, maps.edges.injective incident⟩
  · rintro ⟨port, owner, localSide, incident⟩
    exact ⟨maps.ports port, (maps.owners port).trans (congrArg maps.atoms owner),
      (maps.sides port).trans localSide,
      (maps.incident port).trans (congrArg maps.edges incident)⟩

private theorem carrier_serial
    {source target : RawIncidence} (maps : CutCarrier source target)
    (atom : source.Atom) (first second : source.Edge) :
    target.SerialAt (maps.atoms atom) (maps.edges first) (maps.edges second) ↔
      source.SerialAt atom first second := by
  have lines (bottom : source.EdgeAtAtomOnSide atom .bottom first)
      (top : source.EdgeAtAtomOnSide atom .top second) :
      target.lineOfEdge (maps.edges first) = target.lineOfEdge (maps.edges second) ↔
        source.lineOfEdge first = source.lineOfEdge second := by
    obtain ⟨p, pa, ps, pe⟩ := (source.edgeAtAtomOnSide_iff _ _ _).mp bottom
    obtain ⟨q, qa, qs, qe⟩ := (source.edgeAtAtomOnSide_iff _ _ _).mp top
    have sourceOwner : source.portAtom p = source.portAtom q := pa.trans qa.symm
    have sourceOpposite : source.portSide p ≠ source.portSide q := by
      rw [ps, qs]
      intro same
      cases same
    have targetOwner : target.portAtom (maps.ports p) = target.portAtom (maps.ports q) := by
      rw [maps.owners, maps.owners, sourceOwner]
    have targetOpposite : target.portSide (maps.ports p) ≠ target.portSide (maps.ports q) := by
      rwa [maps.sides, maps.sides]
    have paired := maps.serial p q
    constructor
    · intro sameLine
      have nativeLine : target.lineOfEdge (target.portEdge (maps.ports p)) =
          target.lineOfEdge (target.portEdge (maps.ports q)) := by
        rw [maps.incident, maps.incident, pe, qe]
        exact sameLine
      have original := paired.mp ⟨targetOwner, targetOpposite, nativeLine⟩
      have originalLine := original.2.2
      rw [pe, qe] at originalLine
      exact originalLine
    · intro sameLine
      have originalLine : source.lineOfEdge (source.portEdge p) =
          source.lineOfEdge (source.portEdge q) := by
        rw [pe, qe]
        exact sameLine
      have native := paired.mpr ⟨sourceOwner, sourceOpposite, originalLine⟩
      have nativeLine := native.2.2
      rw [maps.incident, maps.incident, pe, qe] at nativeLine
      exact nativeLine
  constructor
  · rintro ⟨bottom, top, same⟩
    have originalBottom := (carrier_incident maps atom first .bottom).mp bottom
    have originalTop := (carrier_incident maps atom second .top).mp top
    exact ⟨originalBottom, originalTop, (lines originalBottom originalTop).mp same⟩
  · rintro ⟨bottom, top, same⟩
    exact ⟨(carrier_incident maps atom first .bottom).mpr bottom,
      (carrier_incident maps atom second .top).mpr top, (lines bottom top).mpr same⟩

private theorem carrier_o_next
    {source target : RawIncidence} (maps : CutCarrier source target)
    (first second : source.Edge) :
    target.OSerialNext (maps.edges first) (maps.edges second) ↔
      source.OSerialNext first second := by
  constructor
  · rintro ⟨native, kind, serial⟩
    obtain ⟨atom, rfl⟩ := maps.atoms.surjective native
    rw [maps.kinds] at kind
    exact ⟨atom, kind, (carrier_serial maps atom first second).mp serial⟩
  · rintro ⟨atom, kind, serial⟩
    exact ⟨maps.atoms atom, (maps.kinds atom).trans kind,
      (carrier_serial maps atom first second).mpr serial⟩

private theorem carrier_chain
    {α β : Type*} (names : α ≃ β) (source : α → α → Prop) (target : β → β → Prop)
    (step : ∀ first second, target (names first) (names second) ↔ source first second)
    (first second : α) :
    Relation.ReflTransGen target (names first) (names second) ↔
      Relation.ReflTransGen source first second := by
  constructor
  · intro chain
    have reflected := Relation.ReflTransGen.lift (r := target) (p := source) names.symm
      (fun a b related => by
        obtain ⟨a, rfl⟩ := names.surjective a
        obtain ⟨b, rfl⟩ := names.surjective b
        change source (names.symm (names a)) (names.symm (names b))
        simpa only [Equiv.symm_apply_apply] using (step a b).mp related)
      _ _ chain
    change Relation.ReflTransGen source (names.symm (names first))
      (names.symm (names second)) at reflected
    simpa only [Equiv.symm_apply_apply] using reflected
  · intro chain
    exact Relation.ReflTransGen.lift (r := source) (p := target) names
      (fun a b related => (step a b).mpr related)
      _ _ chain

private theorem carrier_segment
    {source target : RawIncidence} (maps : CutCarrier source target)
    (first second : source.Edge) :
    target.SameMaximalOvSegment (maps.edges first) (maps.edges second) ↔
      source.SameMaximalOvSegment first second := by
  exact carrier_chain maps.edges source.OSerialAdjacent target.OSerialAdjacent
    (fun a b => or_congr (carrier_o_next maps a b) (carrier_o_next maps b a)) first second

private theorem carrier_segment_atom
    {source target : RawIncidence} (maps : CutCarrier source target)
    (edge : source.Edge) (atom : source.Atom) :
    maps.atoms atom ∈ target.segmentAtoms (maps.edges edge) ↔ atom ∈ source.segmentAtoms edge := by
  rw [target.mem_segmentAtoms, source.mem_segmentAtoms]
  constructor
  · rintro ⟨native, owner, same⟩
    obtain ⟨port, rfl⟩ := maps.ports.surjective native
    rw [maps.owners] at owner
    rw [maps.incident] at same
    exact ⟨port, maps.atoms.injective owner, (carrier_segment maps _ _).mp same⟩
  · rintro ⟨port, owner, same⟩
    refine ⟨maps.ports port, (maps.owners port).trans (congrArg maps.atoms owner), ?_⟩
    rw [maps.incident]
    exact (carrier_segment maps _ _).mpr same

private theorem carrier_intact
    {source target : RawIncidence} (maps : CutCarrier source target)
    (S : Finset source.Atom) (edge : source.Edge) :
    target.SegmentIntact (S.map maps.atoms.toEmbedding) (maps.edges edge) ↔
      source.SegmentIntact S edge := by
  constructor
  · intro intact atom member
    have native := intact ((carrier_segment_atom maps edge atom).mpr member)
    simpa only [Finset.mem_map_equiv, Equiv.symm_apply_apply] using native
  · intro intact native member
    obtain ⟨atom, rfl⟩ := maps.atoms.surjective native
    exact Finset.mem_map.mpr ⟨atom, intact ((carrier_segment_atom maps edge atom).mp member), rfl⟩

private theorem carrier_sees
    {source target : RawIncidence} (maps : CutCarrier source target)
    (port : source.Port) (atom : source.Atom) :
    target.SeesAtom (maps.ports port) (maps.atoms atom) ↔ source.SeesAtom port atom := by
  have chains := carrier_chain maps.edges source.OSerialNext target.OSerialNext
    (carrier_o_next maps)
  constructor
  · rintro (⟨side, native, incident, chain⟩ | ⟨side, native, incident, chain⟩)
    · obtain ⟨edge, rfl⟩ := maps.edges.surjective native
      rw [maps.sides] at side
      rw [maps.incident] at chain
      exact Or.inl ⟨side, edge, (carrier_incident maps atom edge .top).mp incident,
        (chains _ _).mp chain⟩
    · obtain ⟨edge, rfl⟩ := maps.edges.surjective native
      rw [maps.sides] at side
      rw [maps.incident] at chain
      exact Or.inr ⟨side, edge, (carrier_incident maps atom edge .bottom).mp incident,
        (chains _ _).mp chain⟩
  · rintro (⟨side, edge, incident, chain⟩ | ⟨side, edge, incident, chain⟩)
    · refine Or.inl ⟨(maps.sides port).trans side, maps.edges edge,
        (carrier_incident maps atom edge .top).mpr incident, ?_⟩
      rw [maps.incident]
      exact (chains _ _).mpr chain
    · refine Or.inr ⟨(maps.sides port).trans side, maps.edges edge,
        (carrier_incident maps atom edge .bottom).mpr incident, ?_⟩
      rw [maps.incident]
      exact (chains _ _).mpr chain

private theorem carrier_port_form
    {source target : RawIncidence} (maps : CutCarrier source target)
    (S : Finset source.Atom) (port : source.Port) :
    target.portForm (S.map maps.atoms.toEmbedding) (maps.ports port) =
      source.portForm S port := by
  unfold portForm
  rw [maps.incident, carrier_intact, maps.forms, maps.owners, maps.kinds, maps.sides]

private theorem carrier_piece_form
    {source target : RawIncidence} (maps : CutCarrier source target)
    (S A : Finset source.Atom) (port : source.Port) :
    target.piecePortForm (S.map maps.atoms.toEmbedding) (A.map maps.atoms.toEmbedding)
      (maps.ports port) = source.piecePortForm S A port := by
  have witness : (∃ native ∈ A.map maps.atoms.toEmbedding,
      native ≠ target.portAtom (maps.ports port) ∧ target.SeesAtom (maps.ports port) native) ↔
      ∃ atom ∈ A, atom ≠ source.portAtom port ∧ source.SeesAtom port atom := by
    constructor
    · rintro ⟨native, member, different, sees⟩
      obtain ⟨atom, oldMember, equal⟩ := Finset.mem_map.mp member
      subst native
      rw [maps.owners] at different
      exact ⟨atom, oldMember, fun same => different (congrArg maps.atoms same),
        (carrier_sees maps port atom).mp sees⟩
    · rintro ⟨atom, member, different, sees⟩
      refine ⟨maps.atoms atom, Finset.mem_map.mpr ⟨atom, member, rfl⟩, ?_,
        (carrier_sees maps port atom).mpr sees⟩
      rw [maps.owners]
      exact fun same => different (maps.atoms.injective same)
  unfold piecePortForm
  rw [maps.incident, carrier_intact, carrier_intact, maps.forms, witness, carrier_port_form]

private theorem carrier_degree
    {source target : RawIncidence} (maps : CutCarrier source target)
    (S A : Finset source.Atom) (atom : source.Atom) :
    target.pieceDegree (S.map maps.atoms.toEmbedding) (A.map maps.atoms.toEmbedding)
      (maps.atoms atom) = source.pieceDegree S A atom := by
  have ports : (source.nonFixedPiecePortsIn S A atom).map maps.ports.toEmbedding =
      target.nonFixedPiecePortsIn (S.map maps.atoms.toEmbedding)
        (A.map maps.atoms.toEmbedding) (maps.atoms atom) := by
    ext native
    obtain ⟨port, rfl⟩ := maps.ports.surjective native
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply,
      mem_nonFixedPiecePortsIn, maps.owners, maps.atoms.injective.eq_iff,
      carrier_piece_form]
  unfold pieceDegree
  rw [← ports, Finset.card_map]

private theorem carrier_fixed_ports
    {source target : RawIncidence} (maps : CutCarrier source target)
    (S A : Finset source.Atom) (atom : source.Atom) (port : source.Port) :
    maps.ports port ∈ target.fixedPiecePortsAt (S.map maps.atoms.toEmbedding)
      (A.map maps.atoms.toEmbedding) (maps.atoms atom) ↔
        port ∈ source.fixedPiecePortsAt S A atom := by
  simp only [mem_fixedPiecePortsAt, maps.owners, maps.atoms.injective.eq_iff,
    carrier_piece_form]

private theorem carrier_two_at
    {source target : RawIncidence} (maps : CutCarrier source target)
    (S A : Finset source.Atom) (atom : source.Atom) :
    target.PieceIsTwoAt (S.map maps.atoms.toEmbedding) (A.map maps.atoms.toEmbedding)
      (maps.atoms atom) ↔ source.PieceIsTwoAt S A atom := by
  have fixedSide (side : Side) :
      (∀ port ∈ target.fixedPiecePortsAt (S.map maps.atoms.toEmbedding)
        (A.map maps.atoms.toEmbedding) (maps.atoms atom), target.portSide port = side) ↔
        ∀ port ∈ source.fixedPiecePortsAt S A atom, source.portSide port = side := by
    exact (maps.ports.forall_congr (fun port => by
      simp only [carrier_fixed_ports, maps.sides])).symm
  have noSerial :
      (∀ p ∈ target.fixedPiecePortsAt (S.map maps.atoms.toEmbedding)
        (A.map maps.atoms.toEmbedding) (maps.atoms atom),
        ∀ q ∈ target.fixedPiecePortsAt (S.map maps.atoms.toEmbedding)
          (A.map maps.atoms.toEmbedding) (maps.atoms atom),
          p ≠ q → ¬ target.SerialPortsAt p q) ↔
      (∀ p ∈ source.fixedPiecePortsAt S A atom,
        ∀ q ∈ source.fixedPiecePortsAt S A atom, p ≠ q → ¬ source.SerialPortsAt p q) := by
    constructor
    · intro native p pFixed q qFixed different related
      exact native (maps.ports p) ((carrier_fixed_ports maps S A atom p).mpr pFixed)
        (maps.ports q) ((carrier_fixed_ports maps S A atom q).mpr qFixed)
        (fun same => different (maps.ports.injective same)) ((maps.serial p q).mpr related)
    · intro original native pFixed other qFixed different related
      obtain ⟨p, rfl⟩ := maps.ports.surjective native
      obtain ⟨q, rfl⟩ := maps.ports.surjective other
      exact original p ((carrier_fixed_ports maps S A atom p).mp pFixed)
        q ((carrier_fixed_ports maps S A atom q).mp qFixed)
        (fun same => different (congrArg maps.ports same)) ((maps.serial p q).mp related)
  simp only [PieceIsTwoAt, carrier_degree, maps.kinds, fixedSide, noSerial]

private theorem carrier_singleton
    {source target : RawIncidence} (maps : CutCarrier source target)
    (A : Finset source.Atom) (atom : source.Atom) :
    A.map maps.atoms.toEmbedding = {maps.atoms atom} ↔ A = {atom} := by
  change A.map maps.atoms.toEmbedding = {maps.atoms.toEmbedding atom} ↔ A = {atom}
  rw [← Finset.map_singleton maps.atoms.toEmbedding atom]
  exact Finset.map_inj

private theorem carrier_pair
    {source target : RawIncidence} (maps : CutCarrier source target)
    (A : Finset source.Atom) (first second : source.Atom) :
    A.map maps.atoms.toEmbedding = {maps.atoms first, maps.atoms second} ↔ A = {first, second} := by
  have pair : ({first, second} : Finset source.Atom).map maps.atoms.toEmbedding =
      {maps.atoms first, maps.atoms second} := by
    change ({first, second} : Finset source.Atom).map maps.atoms.toEmbedding =
      {maps.atoms.toEmbedding first, maps.atoms.toEmbedding second}
    rw [Finset.map_insert, Finset.map_singleton]
  rw [← pair]
  exact Finset.map_inj

private theorem carrier_two
    {source target : RawIncidence} (maps : CutCarrier source target)
    (S A : Finset source.Atom) :
    target.PieceIsTwo (S.map maps.atoms.toEmbedding) (A.map maps.atoms.toEmbedding) ↔
      source.PieceIsTwo S A := by
  constructor
  · rintro ⟨native, singleton, two⟩
    obtain ⟨atom, rfl⟩ := maps.atoms.surjective native
    exact ⟨atom, (carrier_singleton maps A atom).mp singleton,
      (carrier_two_at maps S A atom).mp two⟩
  · rintro ⟨atom, singleton, two⟩
    exact ⟨maps.atoms atom, (carrier_singleton maps A atom).mpr singleton,
      (carrier_two_at maps S A atom).mpr two⟩

private theorem carrier_single_degree
    {source target : RawIncidence} (maps : CutCarrier source target)
    (S A : Finset source.Atom) (degree : ℕ) :
    (∃ native, A.map maps.atoms.toEmbedding = {native} ∧
      target.pieceDegree (S.map maps.atoms.toEmbedding) (A.map maps.atoms.toEmbedding) native = degree) ↔
      ∃ atom, A = {atom} ∧ source.pieceDegree S A atom = degree := by
  constructor
  · rintro ⟨native, singleton, count⟩
    obtain ⟨atom, rfl⟩ := maps.atoms.surjective native
    rw [carrier_degree] at count
    exact ⟨atom, (carrier_singleton maps A atom).mp singleton, count⟩
  · rintro ⟨atom, singleton, count⟩
    refine ⟨maps.atoms atom, (carrier_singleton maps A atom).mpr singleton, ?_⟩
    rwa [carrier_degree]

private theorem carrier_bond
    {source target : RawIncidence} (maps : CutCarrier source target)
    (S A : Finset source.Atom) (first second : source.Atom) :
    target.PieceBondBetween (S.map maps.atoms.toEmbedding) (A.map maps.atoms.toEmbedding)
      (maps.atoms first) (maps.atoms second) ↔ source.PieceBondBetween S A first second := by
  constructor
  · rintro ⟨native, other, owner, secondOwner, form, secondForm, sees, secondSees⟩
    obtain ⟨p, rfl⟩ := maps.ports.surjective native
    obtain ⟨q, rfl⟩ := maps.ports.surjective other
    rw [maps.owners] at owner secondOwner
    rw [carrier_piece_form] at form secondForm
    exact ⟨p, q, maps.atoms.injective owner, maps.atoms.injective secondOwner,
      form, secondForm, (carrier_sees maps p second).mp sees,
      (carrier_sees maps q first).mp secondSees⟩
  · rintro ⟨p, q, owner, secondOwner, form, secondForm, sees, secondSees⟩
    refine ⟨maps.ports p, maps.ports q,
      (maps.owners p).trans (congrArg maps.atoms owner),
      (maps.owners q).trans (congrArg maps.atoms secondOwner), ?_, ?_,
      (carrier_sees maps p second).mpr sees, (carrier_sees maps q first).mpr secondSees⟩
    · rwa [carrier_piece_form]
    · rwa [carrier_piece_form]

private theorem carrier_pair_degree
    {source target : RawIncidence} (maps : CutCarrier source target)
    (S A : Finset source.Atom) (degree : ℕ) :
    (∃ first second : target.Atom, first ≠ second ∧ A.map maps.atoms.toEmbedding = {first, second} ∧
      target.PieceBondBetween (S.map maps.atoms.toEmbedding) (A.map maps.atoms.toEmbedding) first second ∧
      target.pieceDegree (S.map maps.atoms.toEmbedding) (A.map maps.atoms.toEmbedding) first = degree ∧
      target.pieceDegree (S.map maps.atoms.toEmbedding) (A.map maps.atoms.toEmbedding) second = degree) ↔
    (∃ first second : source.Atom, first ≠ second ∧ A = {first, second} ∧
      source.PieceBondBetween S A first second ∧ source.pieceDegree S A first = degree ∧
      source.pieceDegree S A second = degree) := by
  constructor
  · rintro ⟨native, other, different, pair, bond, degreeFirst, degreeSecond⟩
    obtain ⟨first, rfl⟩ := maps.atoms.surjective native
    obtain ⟨second, rfl⟩ := maps.atoms.surjective other
    rw [carrier_degree] at degreeFirst degreeSecond
    exact ⟨first, second, fun same => different (congrArg maps.atoms same),
      (carrier_pair maps A first second).mp pair,
      (carrier_bond maps S A first second).mp bond, degreeFirst, degreeSecond⟩
  · rintro ⟨first, second, different, pair, bond, degreeFirst, degreeSecond⟩
    refine ⟨maps.atoms first, maps.atoms second,
      fun same => different (maps.atoms.injective same),
      (carrier_pair maps A first second).mpr pair,
      (carrier_bond maps S A first second).mpr bond, ?_, ?_⟩
    · rwa [carrier_degree]
    · rwa [carrier_degree]

private theorem carrier_thirtyThreeA
    {source target : RawIncidence} (maps : CutCarrier source target)
    (S A : Finset source.Atom) :
    target.PieceIsThirtyThreeA (S.map maps.atoms.toEmbedding) (A.map maps.atoms.toEmbedding) ↔
      source.PieceIsThirtyThreeA S A := by
  have pairShape := carrier_pair_degree maps S A 3
  have residual :
      (∃ first second : target.Atom, first ≠ second ∧ A.map maps.atoms.toEmbedding = {first, second} ∧
        target.PieceIsTwoAt ((S.map maps.atoms.toEmbedding).erase first) {second} second) ↔
      (∃ first second : source.Atom, first ≠ second ∧ A = {first, second} ∧
        source.PieceIsTwoAt (S.erase first) {second} second) := by
    constructor
    · rintro ⟨native, other, different, pair, two⟩
      obtain ⟨first, rfl⟩ := maps.atoms.surjective native
      obtain ⟨second, rfl⟩ := maps.atoms.surjective other
      change target.PieceIsTwoAt
        ((S.map maps.atoms.toEmbedding).erase (maps.atoms.toEmbedding first))
        {maps.atoms.toEmbedding second} (maps.atoms second) at two
      rw [← Finset.map_erase, ← Finset.map_singleton maps.atoms.toEmbedding second,
        carrier_two_at] at two
      exact ⟨first, second, fun same => different (congrArg maps.atoms same),
        (carrier_pair maps A first second).mp pair, two⟩
    · rintro ⟨first, second, different, pair, two⟩
      refine ⟨maps.atoms first, maps.atoms second,
        fun same => different (maps.atoms.injective same),
        (carrier_pair maps A first second).mpr pair, ?_⟩
      change target.PieceIsTwoAt
        ((S.map maps.atoms.toEmbedding).erase (maps.atoms.toEmbedding first))
        {maps.atoms.toEmbedding second} (maps.atoms second)
      rw [← Finset.map_erase, ← Finset.map_singleton maps.atoms.toEmbedding second]
      exact (carrier_two_at maps (S.erase first) {second} second).mpr two
  exact and_congr pairShape residual

/-- The same marked selection has the same complete current-state and free
piece port profiles, including O-serial chains, for every subsequent cut.
It does not identify a toy tally with an actual general-carrier tally. -/
theorem q97_actual_marked_free_cut_profiles
    (data : MoleculeData) (wf : data.WellFormed) (R : data.layers.Refinement)
    (empty : R.deleted = ∅)
    (ordered : ∀ a b : data.incidence.Atom, data.incidence.Parent a b →
      (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer data.layers.bounds) {J : Type*}
    (X : J → Finset data.incidence.Atom) :
    let Y := data.incidence.p1211MarkedUnion (R.atomsThinIcc lower upper) X
    let toy := (data.toyCutOutput wf Y true).incidence
    let actual := (generalCutOutputData data wf Y true).incidence
    let atoms := q97ActualMarkedFreeAtomEquiv data wf Y
    let ports := q97ActualMarkedFreePortEquiv data wf Y
    (∀ S port, actual.portForm (S.map atoms.toEmbedding) (ports port) = toy.portForm S port) ∧
      (∀ S A port, actual.piecePortForm (S.map atoms.toEmbedding) (A.map atoms.toEmbedding)
        (ports port) = toy.piecePortForm S A port) ∧
      (∀ S A atom, actual.pieceDegree (S.map atoms.toEmbedding) (A.map atoms.toEmbedding)
        (atoms atom) = toy.pieceDegree S A atom) := by
  intro Y toy actual atoms ports
  let maps := marked_carrier data wf R empty ordered lower upper X
  exact ⟨carrier_port_form maps, carrier_piece_form maps, carrier_degree maps⟩

/-- All elementary shapes, including the actual second cut defining 33A,
agree on the literal mapped current state and cut set of the same marked
free carrier. This is the certificate used to construct its actual tally. -/
theorem q97_actual_marked_free_elementary_shapes
    (data : MoleculeData) (wf : data.WellFormed) (R : data.layers.Refinement)
    (empty : R.deleted = ∅)
    (ordered : ∀ a b : data.incidence.Atom, data.incidence.Parent a b →
      (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer data.layers.bounds) {J : Type*}
    (X : J → Finset data.incidence.Atom) :
    let Y := data.incidence.p1211MarkedUnion (R.atomsThinIcc lower upper) X
    let toy := (data.toyCutOutput wf Y true).incidence
    let actual := (generalCutOutputData data wf Y true).incidence
    let atoms := q97ActualMarkedFreeAtomEquiv data wf Y
    ∀ S A,
      (actual.PieceIsTwo (S.map atoms.toEmbedding) (A.map atoms.toEmbedding) ↔ toy.PieceIsTwo S A) ∧
      (actual.PieceIsThree (S.map atoms.toEmbedding) (A.map atoms.toEmbedding) ↔ toy.PieceIsThree S A) ∧
      (actual.PieceIsFour (S.map atoms.toEmbedding) (A.map atoms.toEmbedding) ↔ toy.PieceIsFour S A) ∧
      (actual.PieceIsThirtyThree (S.map atoms.toEmbedding) (A.map atoms.toEmbedding) ↔ toy.PieceIsThirtyThree S A) ∧
      (actual.PieceIsThirtyThreeA (S.map atoms.toEmbedding) (A.map atoms.toEmbedding) ↔ toy.PieceIsThirtyThreeA S A) ∧
      (actual.PieceIsThirtyThreeB (S.map atoms.toEmbedding) (A.map atoms.toEmbedding) ↔ toy.PieceIsThirtyThreeB S A) ∧
      (actual.PieceIsFortyFour (S.map atoms.toEmbedding) (A.map atoms.toEmbedding) ↔ toy.PieceIsFortyFour S A) := by
  intro Y toy actual atoms S A
  let maps := marked_carrier data wf R empty ordered lower upper X
  have pair := carrier_pair_degree maps S A 3
  have afterCut := carrier_thirtyThreeA maps S A
  exact ⟨carrier_two maps S A, carrier_single_degree maps S A 3,
    carrier_single_degree maps S A 4, pair, afterCut,
    and_congr pair (not_congr afterCut), carrier_pair_degree maps S A 4⟩

private def carrier_entry
    {source target : RawIncidence} (maps : CutCarrier source target)
    (entry : Finset source.Atom × Finset source.Atom) :
    Finset target.Atom × Finset target.Atom :=
  (entry.1.map maps.atoms.toEmbedding, entry.2.map maps.atoms.toEmbedding)

private theorem carrier_remaining
    {source target : RawIncidence} (maps : CutCarrier source target)
    (S : Finset source.Atom) (steps : List (Finset source.Atom × Finset source.Atom)) :
    target.proposition1217Remaining (S.map maps.atoms.toEmbedding) (steps.map (carrier_entry maps)) =
      (source.proposition1217Remaining S steps).map maps.atoms.toEmbedding := by
  induction steps generalizing S with
  | nil => rfl
  | cons entry rest ih =>
      change target.proposition1217Remaining
        (S.map maps.atoms.toEmbedding \ entry.2.map maps.atoms.toEmbedding)
        (rest.map (carrier_entry maps)) =
          (source.proposition1217Remaining (S \ entry.2) rest).map maps.atoms.toEmbedding
      rw [← Finset.map_sdiff]
      exact ih (S \ entry.2)

private def carrier_tally
    {source target : RawIncidence} (maps : CutCarrier source target)
    (T : source.proposition1217Tally) : target.proposition1217Tally :=
  { start := T.start.map maps.atoms.toEmbedding
    steps := T.steps.map (carrier_entry maps)
    piece_subset := by
      intro native member
      obtain ⟨entry, oldMember, equal⟩ := List.mem_map.mp member
      subst native
      intro atom selected
      obtain ⟨old, oldSelected, equal⟩ := Finset.mem_map.mp selected
      subst atom
      exact Finset.mem_map.mpr ⟨old, T.piece_subset entry oldMember oldSelected, rfl⟩
    elementary := by
      intro native member
      obtain ⟨entry, oldMember, equal⟩ := List.mem_map.mp member
      subst native
      rcases T.elementary entry oldMember with two | three | four | pair | fortyFour
      · exact Or.inl ((carrier_two maps entry.1 entry.2).mpr two)
      · exact Or.inr (Or.inl ((carrier_single_degree maps entry.1 entry.2 3).mpr three))
      · exact Or.inr (Or.inr (Or.inl ((carrier_single_degree maps entry.1 entry.2 4).mpr four)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ((carrier_pair_degree maps entry.1 entry.2 3).mpr pair))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ((carrier_pair_degree maps entry.1 entry.2 4).mpr fortyFour))))
    chain := by
      apply List.isChain_map_of_isChain (carrier_entry maps) _ T.chain
      intro first second link
      change second.1.map maps.atoms.toEmbedding =
        first.1.map maps.atoms.toEmbedding \ first.2.map maps.atoms.toEmbedding
      rw [link, Finset.map_sdiff]
    head := by
      intro native member
      have mapped : (T.steps.map (carrier_entry maps)).head? = some native := member
      rw [List.head?_map] at mapped
      obtain ⟨entry, atHead, rfl⟩ := Option.map_eq_some_iff.mp mapped
      change entry.1.map maps.atoms.toEmbedding = T.start.map maps.atoms.toEmbedding
      rw [T.head entry atHead]
    complete := by
      rw [carrier_remaining, T.complete, Finset.map_empty] }

private theorem carrier_count
    {source target : RawIncidence} (maps : CutCarrier source target)
    (steps : List (Finset source.Atom × Finset source.Atom))
    (sourceShape : Finset source.Atom → Finset source.Atom → Prop)
    (targetShape : Finset target.Atom → Finset target.Atom → Prop)
    (same : ∀ S A, targetShape (S.map maps.atoms.toEmbedding) (A.map maps.atoms.toEmbedding) ↔
      sourceShape S A) :
    (steps.map (carrier_entry maps)).countP (fun entry => decide (targetShape entry.1 entry.2)) =
      steps.countP (fun entry => decide (sourceShape entry.1 entry.2)) := by
  rw [List.countP_map]
  apply List.countP_congr
  intro entry _member
  change decide (targetShape (entry.1.map maps.atoms.toEmbedding)
    (entry.2.map maps.atoms.toEmbedding)) = true ↔ decide (sourceShape entry.1 entry.2) = true
  simpa only [decide_eq_true_eq] using same entry.1 entry.2

/-- Construct the actual general-carrier tally by mapping each same recorded
state and cut of the marked toy tally. No algorithm is rerun and no tally is
identified across different raw incidences. -/
def q97ActualMarkedGeneralFreeTally
    (data : MoleculeData) (wf : data.WellFormed) (R : data.layers.Refinement)
    (empty : R.deleted = ∅)
    (ordered : ∀ a b : data.incidence.Atom, data.incidence.Parent a b →
      (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer data.layers.bounds) {J : Type*}
    (X : J → Finset data.incidence.Atom) :
    let Y := data.incidence.p1211MarkedUnion (R.atomsThinIcc lower upper) X
    (data.toyCutOutput wf Y true).incidence.proposition1217Tally →
      (generalCutOutputData data wf Y true).incidence.proposition1217Tally := by
  intro Y T
  exact carrier_tally (marked_carrier data wf R empty ordered lower upper X) T

/-- Literal chronology and all exceptional/raw-33A counts of the same
selected tally are retained on the actual general free carrier. -/
theorem q97_actual_marked_general_free_tally_readback
    (data : MoleculeData) (wf : data.WellFormed) (R : data.layers.Refinement)
    (empty : R.deleted = ∅)
    (ordered : ∀ a b : data.incidence.Atom, data.incidence.Parent a b →
      (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer data.layers.bounds) {J : Type*}
    (X : J → Finset data.incidence.Atom) :
    let Y := data.incidence.p1211MarkedUnion (R.atomsThinIcc lower upper) X
    let atoms := q97ActualMarkedFreeAtomEquiv data wf Y
    ∀ T : (data.toyCutOutput wf Y true).incidence.proposition1217Tally,
      let actualT := q97ActualMarkedGeneralFreeTally data wf R empty ordered lower upper X T
      actualT.start = T.start.map atoms.toEmbedding ∧
      actualT.steps = T.steps.map (fun entry =>
        (entry.1.map atoms.toEmbedding, entry.2.map atoms.toEmbedding)) ∧
      actualT.fourCount = T.fourCount ∧
      actualT.thirtyThreeBCount = T.thirtyThreeBCount ∧
      actualT.fortyFourCount = T.fortyFourCount ∧
      actualT.toproposition1217Run.thirtyThreeACount = T.toproposition1217Run.thirtyThreeACount := by
  intro Y atoms T actualT
  let maps := marked_carrier data wf R empty ordered lower upper X
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · exact carrier_count maps T.steps _ _ (fun S A => carrier_single_degree maps S A 4)
  · exact carrier_count maps T.steps _ _ (fun S A =>
      and_congr (carrier_pair_degree maps S A 3) (not_congr (carrier_thirtyThreeA maps S A)))
  · exact carrier_count maps T.steps _ _ (fun S A => carrier_pair_degree maps S A 4)
  · exact carrier_count maps T.steps _ _ (fun S A => carrier_thirtyThreeA maps S A)

end
end Boltzmann.Molecule.RawIncidence

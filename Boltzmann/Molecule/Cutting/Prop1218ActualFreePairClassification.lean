module

public import Boltzmann.Molecule.Cutting.Prop1218ActualFreeTallyReplay

/-!
# Original 33A classification for actual later free-output pieces

Keep the actual free branch and its literal atom decoder. Transport its
33A intermediate erase as one more original deletion. This prevents an
original 33B piece from arising from a native 33A piece when physical
Stage 4 tallies are composed, so the lower-carrier location can be tracked.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents GeneralCutOutputRegular

private theorem free_piece_bond
    (data : MoleculeData) (wf : data.WellFormed)
    (A D : Finset data.incidence.Atom) (inside : D ⊆ A) :
    let M := data.incidence
    let F := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    ∀ (B : Finset F.incidence.Atom) (m n : F.incidence.Atom), m ∈ B → n ∈ B → m ≠ n →
      F.incidence.PieceBondBetween (Finset.univ.filter (fun b => decode b ∉ D)) B m n →
        M.PieceBondBetween (Finset.univ \ D) (B.image decode) (decode m) (decode n) := by
  intro M F atoms decode B m n mMember nMember different bond
  let ports := generalCutOutputPortEquiv data wf A true
  obtain ⟨_, owner, _, _, _⟩ := p1218_actual_output_literal_decoders data wf A true
  have injective : Function.Injective decode := fun _ _ equal => atoms.injective (Subtype.ext equal)
  obtain ⟨p, q, pOwner, qOwner, pBond, qBond, pSees, qSees⟩ := bond
  have pIntact := (p1218_actual_free_output_segmentIntact_sdiff_iff data wf A D inside p).mp
    (F.incidence.segmentIntact_of_piecePortForm_eq_bond pBond)
  have qIntact := (p1218_actual_free_output_segmentIntact_sdiff_iff data wf A D inside q).mp
    (F.incidence.segmentIntact_of_piecePortForm_eq_bond qBond)
  have pLive := (p1218_actual_free_output_seesAtom_iff data wf A p n).mp pSees
  have qLive := (p1218_actual_free_output_seesAtom_iff data wf A q m).mp qSees
  have pOwn : M.portAtom (ports p).val = decode m := (owner p).trans (congrArg decode pOwner)
  have qOwn : M.portAtom (ports q).val = decode n := (owner q).trans (congrArg decode qOwner)
  refine ⟨(ports p).val, (ports q).val, pOwn, qOwn, ?_, ?_, pLive, qLive⟩
  · exact M.piecePortForm_eq_bond_of_seesAtom wf.linePathWellFormed pIntact
      (Finset.mem_image.mpr ⟨n, nMember, rfl⟩)
      (by rw [pOwn]; exact fun h => different (injective h).symm) pLive
  · exact M.piecePortForm_eq_bond_of_seesAtom wf.linePathWellFormed qIntact
      (Finset.mem_image.mpr ⟨m, mMember, rfl⟩)
      (by rw [qOwn]; exact fun h => different (injective h)) qLive

private theorem free_piece_degree
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A D : Finset data.incidence.Atom) (inside : D ⊆ A) :
    let M := data.incidence
    let F := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    ∀ (B : Finset F.incidence.Atom) (a : F.incidence.Atom), a ∈ B → decode a ∉ D →
      F.incidence.pieceDegree (Finset.univ.filter (fun b => decode b ∉ D)) B a =
        M.pieceDegree (Finset.univ \ D) (B.image decode) (decode a) := by
  intro M F atoms decode B a member _survives
  rw [F.incidence.pieceDegree_eq_degreeIn
    (generalCutOutputData_wellFormed data wf A true).linePathWellFormed
    (generalCutOutputData_isRegular data wf A regular true) member,
    M.pieceDegree_eq_degreeIn wf.linePathWellFormed regular
      (Finset.mem_image.mpr ⟨a, member, rfl⟩)]
  exact p1218_actual_free_output_degree_sdiff data wf A D inside a

/-- A native ThirtyThreeA piece in any later state of the same actual
standalone output retains its original ThirtyThreeA classification,
including the definition's intermediate erase. -/
theorem p1218_actual_free_thirtyThreeA
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A D : Finset data.incidence.Atom) (inside : D ⊆ A) :
    let M := data.incidence
    let F := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let V := Finset.univ.filter (fun b => decode b ∉ D)
    ∀ B : Finset F.incidence.Atom, B ⊆ V → F.incidence.PieceIsThirtyThreeA V B →
      M.PieceIsThirtyThreeA (Finset.univ \ D) (B.image decode) := by
  classical
  intro M F atoms decode V B contained shape
  have injective : Function.Injective decode := fun _ _ h => atoms.injective (Subtype.ext h)
  have survives {a : F.incidence.Atom} (member : a ∈ B) : decode a ∉ D :=
    (Finset.mem_filter.mp (contained member)).2
  have originalThirty : M.PieceIsThirtyThree (Finset.univ \ D) (B.image decode) := by
    obtain ⟨m, n, different, pair, bond, mDegree, nDegree⟩ := shape.1
    have mMember : m ∈ B := by rw [pair]; simp
    have nMember : n ∈ B := by rw [pair]; simp
    refine ⟨decode m, decode n, fun equal => different (injective equal), ?_,
      free_piece_bond data wf A D inside
        B m n mMember nMember different bond, ?_, ?_⟩
    · rw [pair, Finset.image_insert, Finset.image_singleton]
    · exact (free_piece_degree data wf regular A D inside
        B m mMember (survives mMember)).symm.trans mDegree
    · exact (free_piece_degree data wf regular A D inside
        B n nMember (survives nMember)).symm.trans nDegree
  obtain ⟨m, n, different, pair, two⟩ := shape.2
  have nMember : n ∈ B := by rw [pair]; simp
  let deleted := insert (decode m) D
  have deletedInside : deleted ⊆ A :=
    Finset.insert_subset (of_decide_eq_true (atoms m).property) inside
  have survivesNext : decode n ∉ deleted := by
    intro removed
    rcases Finset.mem_insert.mp removed with same | old
    · exact different (injective same).symm
    · exact survives nMember old
  have nativeState :
      (Finset.univ.filter (fun b : F.incidence.Atom => decode b ∉ deleted)) = V.erase m := by
    ext b
    simp only [deleted, V, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, not_or, Finset.mem_erase, injective.eq_iff]
  have originalState : Finset.univ \ deleted = (Finset.univ \ D).erase (decode m) := by
    ext b
    simp only [deleted, Finset.mem_sdiff, Finset.mem_insert, not_or, Finset.mem_erase]
    tauto
  have originalTwo : M.PieceIsTwoAt (Finset.univ \ deleted) {decode n} (decode n) := by
    apply p1218_actual_free_twoAt data wf regular A deleted deletedInside n survivesNext
    rw [nativeState]
    exact two
  refine ⟨originalThirty, decode m, decode n, fun equal => different (injective equal), ?_, ?_⟩
  · rw [pair, Finset.image_insert, Finset.image_singleton]
  · rwa [originalState] at originalTwo



/-- A decoded original 33B piece must already have been 33B on the same
actual free output. A native 33A cannot change into B under replay. -/
theorem p1218_actual_free_thirtyThreeB_reflect
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A D : Finset data.incidence.Atom) (inside : D ⊆ A) :
    let M := data.incidence
    let F := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let V := Finset.univ.filter (fun b => decode b ∉ D)
    ∀ B : Finset F.incidence.Atom, B ⊆ V → F.incidence.PieceIsElementary V B →
      ¬ F.incidence.PieceIsFortyFour V B →
      M.PieceIsThirtyThreeB (Finset.univ \ D) (B.image decode) →
        F.incidence.PieceIsThirtyThreeB V B := by
  intro M F atoms decode V B contained elementary no44 original
  have count : B.card = 2 := by
    obtain ⟨m, n, different, equal, _⟩ := original.1
    have card := Finset.card_image_of_injective B
      (fun _ _ h => atoms.injective (Subtype.ext h))
    change (B.image decode).card = B.card at card
    rw [equal, Finset.card_pair different] at card
    exact card.symm
  rcases elementary with ⟨a, equal, _⟩ | ⟨a, equal, _⟩ | ⟨a, equal, _⟩ | pair | bad
  · rw [equal, Finset.card_singleton] at count
    omega
  · rw [equal, Finset.card_singleton] at count
    omega
  · rw [equal, Finset.card_singleton] at count
    omega
  · exact ⟨pair, fun nativeA => original.2
      (p1218_actual_free_thirtyThreeA data wf regular A D inside B contained nativeA)⟩
  · exact False.elim (no44 bad)

end Boltzmann.Molecule.RawIncidence

module

public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedLaterGeometry
public import Boltzmann.Molecule.Cutting.Prop1218StageFourSecondFreeShapes

/-!
# Elementary pieces of the same actual fixed branch on the original input

Decode the fixed branch after its selected free complement has been cut.
The original later state is exactly the decoded surviving state. Two,
Three, Four and ThirtyThreeA pieces retain their classification, and the
Four predicate is equivalent. The intermediate erase in ThirtyThreeA is
one more deletion on the same branch, not a fresh execution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents GeneralCutOutputRegular

private theorem fixed_piece_degree
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S D : Finset data.incidence.Atom) :
    let M := data.incidence
    let F := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let decode := fun a : F.incidence.Atom => (atoms a).val
    ∀ (B : Finset F.incidence.Atom) (a : F.incidence.Atom), a ∈ B → decode a ∉ D →
      F.incidence.pieceDegree (Finset.univ.filter (fun b => decode b ∉ D)) B a =
        M.pieceDegree (S \ D) (B.image decode) (decode a) := by
  intro M F atoms decode B a member survives
  rw [F.incidence.pieceDegree_eq_degreeIn
    (generalCutOutputData_wellFormed data wf Sᶜ false).linePathWellFormed
    (generalCutOutputData_isRegular data wf Sᶜ regular false) member,
    M.pieceDegree_eq_degreeIn wf.linePathWellFormed regular
      (Finset.mem_image.mpr ⟨a, member, rfl⟩)]
  exact p1218_actual_fixed_degree_sdiff data wf regular S D a survives

/-- A bond of a later native piece becomes a bond of its original decoded
piece, with literal endpoint and port witnesses. -/
theorem p1218_actual_fixed_piece_bond
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S D : Finset data.incidence.Atom) :
    let M := data.incidence
    let F := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let decode := fun a : F.incidence.Atom => (atoms a).val
    ∀ (B : Finset F.incidence.Atom) (m n : F.incidence.Atom), m ∈ B → n ∈ B → m ≠ n →
      F.incidence.PieceBondBetween (Finset.univ.filter (fun b => decode b ∉ D)) B m n →
        M.PieceBondBetween (S \ D) (B.image decode) (decode m) (decode n) := by
  classical
  intro M F atoms decode B m n mMember nMember different bond
  let ports := generalCutOutputPortEquiv data wf Sᶜ false
  let port := fun p : F.incidence.Port => (ports p).val
  have injective : Function.Injective decode := fun _ _ h => atoms.injective (Subtype.ext h)
  obtain ⟨_, owner, _, _, _⟩ := p1218_actual_output_literal_decoders data wf Sᶜ false
  obtain ⟨p, q, pOwner, qOwner, pBond, qBond, pSees, qSees⟩ := bond
  have pLive := p1218_actual_fixed_live_seesAtom data wf regular S D p n
    (F.incidence.segmentIntact_of_piecePortForm_eq_bond pBond) pSees
  have qLive := p1218_actual_fixed_live_seesAtom data wf regular S D q m
    (F.incidence.segmentIntact_of_piecePortForm_eq_bond qBond) qSees
  have oldPOwner : M.portAtom (port p) = decode m := (owner p).trans (congrArg decode pOwner)
  have oldQOwner : M.portAtom (port q) = decode n := (owner q).trans (congrArg decode qOwner)
  refine ⟨port p, port q, oldPOwner, oldQOwner, ?_, ?_, pLive.2, qLive.2⟩
  · exact M.piecePortForm_eq_bond_of_seesAtom wf.linePathWellFormed pLive.1
      (Finset.mem_image.mpr ⟨n, nMember, rfl⟩)
      (by rw [oldPOwner]; exact fun h => different (injective h).symm) pLive.2
  · exact M.piecePortForm_eq_bond_of_seesAtom wf.linePathWellFormed qLive.1
      (Finset.mem_image.mpr ⟨m, mMember, rfl⟩)
      (by rw [oldQOwner]; exact fun h => different (injective h)) qLive.2

/-- A native ThirtyThreeA piece in any later state of the same actual
standalone output retains its original ThirtyThreeA classification,
including the definition's intermediate erase. -/
theorem p1218_actual_fixed_thirtyThreeA
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S D : Finset data.incidence.Atom) :
    let M := data.incidence
    let F := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let V := Finset.univ.filter (fun b => decode b ∉ D)
    ∀ B : Finset F.incidence.Atom, B ⊆ V → F.incidence.PieceIsThirtyThreeA V B →
      M.PieceIsThirtyThreeA (S \ D) (B.image decode) := by
  classical
  intro M F atoms decode V B contained shape
  have injective : Function.Injective decode := fun _ _ h => atoms.injective (Subtype.ext h)
  have survives {a : F.incidence.Atom} (member : a ∈ B) : decode a ∉ D :=
    (Finset.mem_filter.mp (contained member)).2
  have originalThirty : M.PieceIsThirtyThree (S \ D) (B.image decode) := by
    obtain ⟨m, n, different, pair, bond, mDegree, nDegree⟩ := shape.1
    have mMember : m ∈ B := by rw [pair]; simp
    have nMember : n ∈ B := by rw [pair]; simp
    refine ⟨decode m, decode n, fun equal => different (injective equal), ?_,
      p1218_actual_fixed_piece_bond data wf regular S D
        B m n mMember nMember different bond, ?_, ?_⟩
    · rw [pair, Finset.image_insert, Finset.image_singleton]
    · exact (fixed_piece_degree data wf regular S D
        B m mMember (survives mMember)).symm.trans mDegree
    · exact (fixed_piece_degree data wf regular S D
        B n nMember (survives nMember)).symm.trans nDegree
  obtain ⟨m, n, different, pair, two⟩ := shape.2
  have nMember : n ∈ B := by rw [pair]; simp
  let deleted := insert (decode m) D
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
  have originalState : S \ deleted = (S \ D).erase (decode m) := by
    ext b
    simp only [deleted, Finset.mem_sdiff, Finset.mem_insert, not_or, Finset.mem_erase]
    tauto
  have originalTwo : M.PieceIsTwoAt (S \ deleted) {decode n} (decode n) := by
    apply p1218_actual_fixed_twoAt data wf regular S deleted n survivesNext
    rw [nativeState]
    exact two
  refine ⟨originalThirty, decode m, decode n, fun equal => different (injective equal), ?_, ?_⟩
  · rw [pair, Finset.image_insert, Finset.image_singleton]
  · rwa [originalState] at originalTwo


/-- Every elementary piece allowed by the actual DOWN producer retains
its original shape, and Four status is exact in both directions. -/
theorem p1218_actual_fixed_piece_shapes
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S D : Finset data.incidence.Atom) :
    let M := data.incidence
    let F := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let V := Finset.univ.filter (fun b => decode b ∉ D)
    ∀ B : Finset F.incidence.Atom, B ⊆ V →
      (F.incidence.PieceIsFour V B ↔ M.PieceIsFour (S \ D) (B.image decode)) ∧
      (F.incidence.PieceIsElementary V B →
        ¬ F.incidence.PieceIsThirtyThreeB V B → ¬ F.incidence.PieceIsFortyFour V B →
        M.PieceIsTwo (S \ D) (B.image decode) ∨ M.PieceIsThree (S \ D) (B.image decode) ∨
          M.PieceIsFour (S \ D) (B.image decode) ∨
            M.PieceIsThirtyThreeA (S \ D) (B.image decode)) := by
  classical
  intro M F atoms decode V B contained
  have injective : Function.Injective decode := fun _ _ h => atoms.injective (Subtype.ext h)
  have survives {a : F.incidence.Atom} (member : a ∈ B) : decode a ∉ D :=
    (Finset.mem_filter.mp (contained member)).2
  have degree (a : F.incidence.Atom) (member : a ∈ B) :
      F.incidence.pieceDegree V B a = M.pieceDegree (S \ D) (B.image decode) (decode a) :=
    fixed_piece_degree data wf regular S D
      B a member (survives member)
  have fourIff : F.incidence.PieceIsFour V B ↔ M.PieceIsFour (S \ D) (B.image decode) := by
    constructor
    · rintro ⟨a, single, four⟩
      have member : a ∈ B := by rw [single]; exact Finset.mem_singleton_self a
      refine ⟨decode a, ?_, (degree a member).symm.trans four⟩
      rw [single, Finset.image_singleton]
    · rintro ⟨original, single, four⟩
      have originalMember : original ∈ B.image decode := by
        rw [single]
        exact Finset.mem_singleton_self original
      obtain ⟨a, member, decoded⟩ := Finset.mem_image.mp originalMember
      have carrier : B = {a} := by
        apply Finset.Subset.antisymm
        · intro b bMember
          apply Finset.mem_singleton.mpr
          apply injective
          have decodedB : decode b ∈ B.image decode := Finset.mem_image.mpr ⟨b, bMember, rfl⟩
          rw [single] at decodedB
          exact (Finset.mem_singleton.mp decodedB).trans decoded.symm
        · intro b bMember
          rwa [Finset.mem_singleton.mp bMember]
      refine ⟨a, carrier, ?_⟩
      have transported := degree a member
      rw [decoded] at transported
      exact transported.trans four
  refine ⟨fourIff, ?_⟩
  intro elementary no33B no44
  rcases elementary with two | three | four | pair | fortyFour
  · obtain ⟨a, single, shape⟩ := two
    have member : a ∈ B := by rw [single]; exact Finset.mem_singleton_self a
    have native : F.incidence.PieceIsTwoAt V {a} a := by rwa [single] at shape
    have original := p1218_actual_fixed_twoAt data wf regular S D a (survives member) native
    left
    refine ⟨decode a, ?_, ?_⟩
    · rw [single, Finset.image_singleton]
    · simpa only [single, Finset.image_singleton] using original
  · obtain ⟨a, single, three⟩ := three
    have member : a ∈ B := by rw [single]; exact Finset.mem_singleton_self a
    refine Or.inr (Or.inl ⟨decode a, ?_, (degree a member).symm.trans three⟩)
    rw [single, Finset.image_singleton]
  · exact Or.inr (Or.inr (Or.inl (fourIff.mp four)))
  · have native : F.incidence.PieceIsThirtyThreeA V B := by
      by_contra excluded
      exact no33B ⟨pair, excluded⟩
    exact Or.inr (Or.inr (Or.inr (p1218_actual_fixed_thirtyThreeA
      data wf regular S D B contained native)))
  · exact False.elim (no44 fortyFour)


end Boltzmann.Molecule.RawIncidence

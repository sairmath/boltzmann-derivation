module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourSecondFreePorts
public import Boltzmann.Molecule.Cutting.Prop1218ActualFreeOutputDeletion
public import Boltzmann.Molecule.Cutting.Prop1218ActualFreeOutputVisibility
public import Boltzmann.Molecule.Definition83GeneralCutOutputRegular
public import Boltzmann.Molecule.Cutting.Prop122Four

/-!
# Original shapes of actual later free-MD pieces

Only the Three/Four/general ThirtyThree shapes used by the lower producer
are transported. Literal port and atom decoders, later segment integrity
and exact degrees give original pieces at the corresponding deletion.
Four status is equivalent in both directions, so its actual count survives.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents GeneralCutOutputRegular

private theorem piece_bond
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

/-- Every actual later lower output keeps its original Three/Four/33 shape.
The exact Four equivalence holds on the same native piece and state. -/
theorem p1218_lower_actual_free_piece_shapes
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A D : Finset data.incidence.Atom) (inside : D ⊆ A) :
    let M := data.incidence
    let F := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let V := Finset.univ.filter (fun b => decode b ∉ D)
    ∀ B : Finset F.incidence.Atom, B ⊆ V →
      (F.incidence.PieceIsFour V B ↔ M.PieceIsFour (Finset.univ \ D) (B.image decode)) ∧
      ((F.incidence.PieceIsThree V B ∨ F.incidence.PieceIsFour V B ∨ F.incidence.PieceIsThirtyThree V B) →
        M.PieceIsThree (Finset.univ \ D) (B.image decode) ∨
        M.PieceIsFour (Finset.univ \ D) (B.image decode) ∨
        M.PieceIsThirtyThree (Finset.univ \ D) (B.image decode)) := by
  intro M F atoms decode V B _contained
  have injective : Function.Injective decode := fun _ _ equal => atoms.injective (Subtype.ext equal)
  have degree (a : F.incidence.Atom) (member : a ∈ B) :
      F.incidence.pieceDegree V B a = M.pieceDegree (Finset.univ \ D) (B.image decode) (decode a) := by
    rw [F.incidence.pieceDegree_eq_degreeIn
      (generalCutOutputData_wellFormed data wf A true).linePathWellFormed
      (generalCutOutputData_isRegular data wf A regular true) member,
      M.pieceDegree_eq_degreeIn wf.linePathWellFormed regular (Finset.mem_image.mpr ⟨a, member, rfl⟩)]
    exact p1218_actual_free_output_degree_sdiff data wf A D inside a
  have fourIff : F.incidence.PieceIsFour V B ↔ M.PieceIsFour (Finset.univ \ D) (B.image decode) := by
    constructor
    · rintro ⟨a, single, four⟩
      have member : a ∈ B := by rw [single]; exact Finset.mem_singleton_self a
      refine ⟨decode a, ?_, (degree a member).symm.trans four⟩
      rw [single, Finset.image_singleton]
    · rintro ⟨original, single, four⟩
      have originalMember : original ∈ B.image decode := by rw [single]; exact Finset.mem_singleton_self original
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
  intro shape
  rcases shape with three | four | pair
  · obtain ⟨a, single, three⟩ := three
    have member : a ∈ B := by rw [single]; exact Finset.mem_singleton_self a
    refine Or.inl ⟨decode a, ?_, (degree a member).symm.trans three⟩
    rw [single, Finset.image_singleton]
  · exact Or.inr (Or.inl (fourIff.mp four))
  · obtain ⟨m, n, different, carrier, bond, dm, dn⟩ := pair
    have hm : m ∈ B := by rw [carrier]; simp
    have hn : n ∈ B := by rw [carrier]; simp
    exact Or.inr (Or.inr ⟨decode m, decode n, fun h => different (injective h),
      by rw [carrier, Finset.image_insert, Finset.image_singleton],
      piece_bond data wf A D inside B m n hm hn different bond,
      (degree m hm).symm.trans dm, (degree n hn).symm.trans dn⟩)

end Boltzmann.Molecule.RawIncidence

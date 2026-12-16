module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourSecondFreeTwo
public import Boltzmann.Molecule.Cutting.Prop1218StageFourSecondFreeLiveSees
public import Boltzmann.Molecule.Cutting.Prop122Four

/-!
# Original pair shapes from actual later standalone pieces

Native piece bonds yield original live ports in the same later state.
Together with exact piece degrees this transports ThirtyThree pieces.
For ThirtyThreeA, the native intermediate singleton erase is precisely
one more original decoded deletion; the already proved Two transport
applies to that same state, without a new MONO or execution premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open MoleculeData.GeneralCutComponents

/-- A bond of a later native piece becomes a bond of its original decoded
piece, with literal endpoint and port witnesses. -/
theorem p1218_stageFour_second_free_piece_bond
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S A D : Finset data.incidence.Atom) (inside : D ⊆ A) :
    let M := data.incidence
    let F := generalCutOutputData data wf Sᶜ false
    let wfF := generalCutOutputData_wellFormed data wf Sᶜ false
    let atomsF := generalCutOutputAtomEquiv data wf Sᶜ false
    let T := Finset.univ.filter (fun a : F.incidence.Atom => (atomsF a).val ∈ A)
    let G := generalCutOutputData F wfF T true
    let atomsG := generalCutOutputAtomEquiv F wfF T true
    let decode := fun a : G.incidence.Atom => (atomsF (atomsG a).val).val
    ∀ (B : Finset G.incidence.Atom) (m n : G.incidence.Atom), m ∈ B → n ∈ B → m ≠ n →
      G.incidence.PieceBondBetween (Finset.univ.filter (fun b => decode b ∉ D)) B m n →
        M.PieceBondBetween (S \ D) (B.image decode) (decode m) (decode n) := by
  classical
  intro M F wfF atomsF T G atomsG decode B m n mMember nMember different bond
  let portsF := generalCutOutputPortEquiv data wf Sᶜ false
  let portsG := generalCutOutputPortEquiv F wfF T true
  let port := fun p : G.incidence.Port => (portsF (portsG p).val).val
  have injective : Function.Injective decode := by
    intro a b equal
    exact atomsG.injective (Subtype.ext (atomsF.injective (Subtype.ext equal)))
  obtain ⟨_, ownerF, _, _, _⟩ := p1218_actual_output_literal_decoders data wf Sᶜ false
  obtain ⟨_, ownerG, _, _, _⟩ := p1218_actual_output_literal_decoders F wfF T true
  have owner (p : G.incidence.Port) : M.portAtom (port p) = decode (G.incidence.portAtom p) :=
    (ownerF (portsG p).val).trans (congrArg (fun a => (atomsF a).val) (ownerG p))
  obtain ⟨p, q, pOwner, qOwner, pBond, qBond, pSees, qSees⟩ := bond
  have pLive := p1218_stageFour_second_free_live_seesAtom data wf regular S A D inside p n
    (G.incidence.segmentIntact_of_piecePortForm_eq_bond pBond) pSees
  have qLive := p1218_stageFour_second_free_live_seesAtom data wf regular S A D inside q m
    (G.incidence.segmentIntact_of_piecePortForm_eq_bond qBond) qSees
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
theorem p1218_stageFour_second_free_thirtyThreeA
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S A D : Finset data.incidence.Atom) (insideA : A ⊆ S) (insideD : D ⊆ A) :
    let M := data.incidence
    let F := generalCutOutputData data wf Sᶜ false
    let wfF := generalCutOutputData_wellFormed data wf Sᶜ false
    let atomsF := generalCutOutputAtomEquiv data wf Sᶜ false
    let T := Finset.univ.filter (fun a : F.incidence.Atom => (atomsF a).val ∈ A)
    let G := generalCutOutputData F wfF T true
    let atomsG := generalCutOutputAtomEquiv F wfF T true
    let decode := fun a : G.incidence.Atom => (atomsF (atomsG a).val).val
    let V := Finset.univ.filter (fun b => decode b ∉ D)
    ∀ B : Finset G.incidence.Atom, B ⊆ V → G.incidence.PieceIsThirtyThreeA V B →
      M.PieceIsThirtyThreeA (S \ D) (B.image decode) := by
  classical
  intro M F wfF atomsF T G atomsG decode V B contained shape
  have injective : Function.Injective decode := by
    intro a b equal
    exact atomsG.injective (Subtype.ext (atomsF.injective (Subtype.ext equal)))
  have selected (a : G.incidence.Atom) : decode a ∈ A := by
    have member : (atomsG a).val ∈ T := of_decide_eq_true (atomsG a).property
    exact (Finset.mem_filter.mp member).2
  have survives {a : G.incidence.Atom} (member : a ∈ B) : decode a ∉ D :=
    (Finset.mem_filter.mp (contained member)).2
  have originalThirty : M.PieceIsThirtyThree (S \ D) (B.image decode) := by
    obtain ⟨m, n, different, pair, bond, mDegree, nDegree⟩ := shape.1
    have mMember : m ∈ B := by rw [pair]; simp
    have nMember : n ∈ B := by rw [pair]; simp
    refine ⟨decode m, decode n, fun equal => different (injective equal), ?_,
      p1218_stageFour_second_free_piece_bond data wf regular S A D insideD
        B m n mMember nMember different bond, ?_, ?_⟩
    · rw [pair, Finset.image_insert, Finset.image_singleton]
    · exact (p1218_stageFour_second_free_piece_degree data wf regular S A D insideD
        B m mMember (survives mMember)).symm.trans mDegree
    · exact (p1218_stageFour_second_free_piece_degree data wf regular S A D insideD
        B n nMember (survives nMember)).symm.trans nDegree
  obtain ⟨m, n, different, pair, two⟩ := shape.2
  have nMember : n ∈ B := by rw [pair]; simp
  let deleted := insert (decode m) D
  have inside : deleted ⊆ A := Finset.insert_subset (selected m) insideD
  have survivesNext : decode n ∉ deleted := by
    intro removed
    rcases Finset.mem_insert.mp removed with same | old
    · exact different (injective same).symm
    · exact survives nMember old
  have nativeState :
      (Finset.univ.filter (fun b : G.incidence.Atom => decode b ∉ deleted)) = V.erase m := by
    ext b
    simp only [deleted, V, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, not_or, Finset.mem_erase, injective.eq_iff]
  have originalState : S \ deleted = (S \ D).erase (decode m) := by
    ext b
    simp only [deleted, Finset.mem_sdiff, Finset.mem_insert, not_or, Finset.mem_erase]
    tauto
  have originalTwo : M.PieceIsTwoAt (S \ deleted) {decode n} (decode n) := by
    apply p1218_stageFour_second_free_twoAt data wf regular S A deleted insideA inside n survivesNext
    rw [nativeState]
    exact two
  refine ⟨originalThirty, decode m, decode n, fun equal => different (injective equal), ?_, ?_⟩
  · rw [pair, Finset.image_insert, Finset.image_singleton]
  · rwa [originalState] at originalTwo

end Boltzmann.Molecule.RawIncidence

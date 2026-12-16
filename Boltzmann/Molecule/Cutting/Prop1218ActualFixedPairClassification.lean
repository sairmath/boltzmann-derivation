module

public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedPieceShapes

/-!
# General pair classification on the actual fixed output

Allow ThirtyThreeB in the retained output. Decode its later elementary
pieces on the original retained state, preserving Four exactly and all
ThirtyThree pairs. Original ThirtyThreeB reflects to the same native
piece, so its lower-carrier location can subsequently be recovered.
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

/-- Any native ThirtyThree pair decodes to a ThirtyThree pair at the
same later retained state, including native ThirtyThreeB. -/
theorem p1218_actual_fixed_thirtyThree
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S D : Finset data.incidence.Atom) :
    let M := data.incidence
    let F := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let V := Finset.univ.filter (fun b => decode b ∉ D)
    ∀ B : Finset F.incidence.Atom, B ⊆ V → F.incidence.PieceIsThirtyThree V B →
      M.PieceIsThirtyThree (S \ D) (B.image decode) := by
  intro M F atoms decode V B contained shape
  have injective : Function.Injective decode := fun _ _ h => atoms.injective (Subtype.ext h)
  have survives {a : F.incidence.Atom} (member : a ∈ B) : decode a ∉ D :=
    (Finset.mem_filter.mp (contained member)).2
  obtain ⟨m, n, different, pair, bond, mDegree, nDegree⟩ := shape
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

/-- A decoded original 33B piece must already have been 33B on the same
actual fixed output. A native 33A cannot change into B under replay. -/
theorem p1218_actual_fixed_thirtyThreeB_reflect
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S D : Finset data.incidence.Atom) :
    let M := data.incidence
    let F := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let V := Finset.univ.filter (fun b => decode b ∉ D)
    ∀ B : Finset F.incidence.Atom, B ⊆ V → F.incidence.PieceIsElementary V B →
      ¬ F.incidence.PieceIsFortyFour V B →
      M.PieceIsThirtyThreeB (S \ D) (B.image decode) →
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
      (p1218_actual_fixed_thirtyThreeA data wf regular S D B contained nativeA)⟩
  · exact False.elim (no44 bad)

/-- Every elementary fixed-output piece other than FortyFour retains
one of the four allowed original shapes. This does not exclude native B. -/
theorem p1218_actual_fixed_piece_shapes_no44
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S D : Finset data.incidence.Atom) :
    let M := data.incidence
    let F := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let V := Finset.univ.filter (fun b => decode b ∉ D)
    ∀ B : Finset F.incidence.Atom, B ⊆ V →
      (F.incidence.PieceIsFour V B ↔ M.PieceIsFour (S \ D) (B.image decode)) ∧
      (F.incidence.PieceIsElementary V B → ¬ F.incidence.PieceIsFortyFour V B →
        M.PieceIsTwo (S \ D) (B.image decode) ∨ M.PieceIsThree (S \ D) (B.image decode) ∨
          M.PieceIsFour (S \ D) (B.image decode) ∨ M.PieceIsThirtyThree (S \ D) (B.image decode)) := by
  intro M F atoms decode V B contained
  have survives {a : F.incidence.Atom} (member : a ∈ B) : decode a ∉ D :=
    (Finset.mem_filter.mp (contained member)).2
  have degree (a : F.incidence.Atom) (member : a ∈ B) :
      F.incidence.pieceDegree V B a = M.pieceDegree (S \ D) (B.image decode) (decode a) :=
    fixed_piece_degree data wf regular S D B a member (survives member)
  have fourIff := (p1218_actual_fixed_piece_shapes data wf regular S D B contained).1
  refine ⟨fourIff, ?_⟩
  intro elementary no44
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
  · exact Or.inr (Or.inr (Or.inr (p1218_actual_fixed_thirtyThree
      data wf regular S D B contained pair)))
  · exact False.elim (no44 fortyFour)

end Boltzmann.Molecule.RawIncidence

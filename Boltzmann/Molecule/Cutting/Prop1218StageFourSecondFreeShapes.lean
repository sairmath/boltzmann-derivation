module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourSecondFreePair

/-!
# Original elementary shapes and exact Four status of actual later pieces

Map the same native piece by the literal double atom decoder. Degrees,
Two singletons and ThirtyThreeA pairs supply its original classification.
Injectivity of that decoder reflects singleton carriers, giving an exact
Four equivalence rather than only a one-sided Four implication.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open MoleculeData.GeneralCutComponents

/-- Every elementary piece allowed by the actual DOWN producer retains
its original shape, and Four status is exact in both directions. -/
theorem p1218_stageFour_second_free_piece_shapes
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
    ∀ B : Finset G.incidence.Atom, B ⊆ V →
      (G.incidence.PieceIsFour V B ↔ M.PieceIsFour (S \ D) (B.image decode)) ∧
      (G.incidence.PieceIsElementary V B →
        ¬ G.incidence.PieceIsThirtyThreeB V B → ¬ G.incidence.PieceIsFortyFour V B →
        M.PieceIsTwo (S \ D) (B.image decode) ∨ M.PieceIsThree (S \ D) (B.image decode) ∨
          M.PieceIsFour (S \ D) (B.image decode) ∨
            M.PieceIsThirtyThreeA (S \ D) (B.image decode)) := by
  classical
  intro M F wfF atomsF T G atomsG decode V B contained
  have injective : Function.Injective decode := by
    intro a b equal
    exact atomsG.injective (Subtype.ext (atomsF.injective (Subtype.ext equal)))
  have survives {a : G.incidence.Atom} (member : a ∈ B) : decode a ∉ D :=
    (Finset.mem_filter.mp (contained member)).2
  have degree (a : G.incidence.Atom) (member : a ∈ B) :
      G.incidence.pieceDegree V B a = M.pieceDegree (S \ D) (B.image decode) (decode a) :=
    p1218_stageFour_second_free_piece_degree data wf regular S A D insideD
      B a member (survives member)
  have fourIff : G.incidence.PieceIsFour V B ↔ M.PieceIsFour (S \ D) (B.image decode) := by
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
    have native : G.incidence.PieceIsTwoAt V {a} a := by rwa [single] at shape
    have original := p1218_stageFour_second_free_twoAt data wf regular S A D
      insideA insideD a (survives member) native
    left
    refine ⟨decode a, ?_, ?_⟩
    · rw [single, Finset.image_singleton]
    · simpa only [single, Finset.image_singleton] using original
  · obtain ⟨a, single, three⟩ := three
    have member : a ∈ B := by rw [single]; exact Finset.mem_singleton_self a
    refine Or.inr (Or.inl ⟨decode a, ?_, (degree a member).symm.trans three⟩)
    rw [single, Finset.image_singleton]
  · exact Or.inr (Or.inr (Or.inl (fourIff.mp four)))
  · have native : G.incidence.PieceIsThirtyThreeA V B := by
      by_contra excluded
      exact no33B ⟨pair, excluded⟩
    exact Or.inr (Or.inr (Or.inr (p1218_stageFour_second_free_thirtyThreeA
      data wf regular S A D insideA insideD B contained native)))
  · exact False.elim (no44 fortyFour)

end Boltzmann.Molecule.RawIncidence

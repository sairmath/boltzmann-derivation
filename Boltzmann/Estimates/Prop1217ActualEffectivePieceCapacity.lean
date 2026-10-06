module

public import Boltzmann.Estimates.Prop1217ActualFreeEffectiveDegree
public import Boltzmann.Molecule.Cutting.Prop1217Proof

/-!
# Actual elementary pieces meet only finitely many effective OWN pairs

Count original bottom segments meeting a piece by their distinct particle
lines. Each atom has exactly two lines. The proved native OWN degree at
each bottom then bounds the pairs meeting the piece. An actual elementary
piece has at most two atoms, so at most eight native OWN pairs meet it.
This is a structural capacity bound, independent of a chosen good-step map.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutComponents

/-- Literal original bottom segments meeting the specified atom set. -/
noncomputable def q1217PieceBottomSegments (M : RawIncidence) (B : Finset M.Atom) :
    Finset M.BottomEnd :=
  Finset.univ.filter fun ending => (B ∩ M.segmentAtoms ending.val).Nonempty

/-- Bottom ends inject into lines; each atom contributes exactly two lines. -/
theorem q1217_piece_bottom_segments_card {M : RawIncidence}
    (path : M.LinePathWellFormed) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (B : Finset M.Atom) :
    (q1217PieceBottomSegments M B).card ≤ 2 * B.card := by
  let line := fun ending : M.BottomEnd => M.lineOfEdge ending.val
  have injective : Function.Injective line := path.lineEnds.lineEquivBottomEnd.symm.injective
  have subset : (q1217PieceBottomSegments M B).image line ⊆ B.biUnion M.linesAtAtom := by
    intro l member
    obtain ⟨ending, selected, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨n, hit⟩ := (Finset.mem_filter.mp selected).2
    obtain ⟨inPiece, onSegment⟩ := Finset.mem_inter.mp hit
    obtain ⟨p, owner, same⟩ := (M.mem_segmentAtoms ending.val n).mp onSegment
    refine Finset.mem_biUnion.mpr ⟨n, inPiece, (M.mem_linesAtAtom n _).mpr ?_⟩
    exact ⟨p, owner, (M.lineOfEdge_eq_of_sameMaximalOvSegment same).symm⟩
  have bound := (Finset.card_le_card subset).trans
    (Finset.card_biUnion_le_card_mul B M.linesAtAtom 2
      (fun n _ => (M.card_linesAtAtom path top bottom n).le))
  rw [Finset.card_image_of_injective _ injective] at bound
  simpa only [Nat.mul_comm] using bound

/-- OWN pairs having at least one literal bottom segment meeting a piece. -/
noncomputable def q1217PieceEffectivePairs (M : RawIncidence)
    (pairs : Finset (Sym2 M.BottomEnd)) (B : Finset M.Atom) : Finset (Sym2 M.BottomEnd) :=
  pairs.filter fun pair => ∃ ending ∈ pair, (B ∩ M.segmentAtoms ending.val).Nonempty

/-- Summing the actual endpoint incidences bounds the piece's pair count. -/
theorem q1217_piece_effective_pairs_card {M : RawIncidence}
    (path : M.LinePathWellFormed) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (pairs : Finset (Sym2 M.BottomEnd))
    {k : ℕ} (degree : ∀ ending, (pairs.filter fun pair => ending ∈ pair).card ≤ k)
    (B : Finset M.Atom) :
    (q1217PieceEffectivePairs M pairs B).card ≤ k * (2 * B.card) := by
  have subset : q1217PieceEffectivePairs M pairs B ⊆
      (q1217PieceBottomSegments M B).biUnion (fun ending => pairs.filter fun pair => ending ∈ pair) := by
    intro pair member
    obtain ⟨inPairs, ending, incident, hit⟩ := Finset.mem_filter.mp member
    exact Finset.mem_biUnion.mpr ⟨ending, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hit⟩,
      Finset.mem_filter.mpr ⟨inPairs, incident⟩⟩
  have bound := (Finset.card_le_card subset).trans
    (Finset.card_biUnion_le_card_mul (q1217PieceBottomSegments M B)
      (fun ending => pairs.filter fun pair => ending ∈ pair) k (fun ending _ => degree ending))
  calc
    _ ≤ k * (q1217PieceBottomSegments M B).card := by simpa only [Nat.mul_comm] using bound
    _ ≤ _ := Nat.mul_le_mul_left k (q1217_piece_bottom_segments_card path top bottom B)

/-- Every actual elementary piece meets at most eight reached native OWN
pairs, using the constructed free carrier's proved degree bound. -/
theorem q1217_actual_free_effective_piece_capacity (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    (closed : ∀ {ancestor descendant : M.data.incidence.Atom}, ancestor ∈ A →
      M.data.incidence.IsDescendant descendant ancestor → descendant ∈ A)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    (S B : Finset (generalCutOutputData M.data M.wellFormed A true).incidence.Atom)
    (elementary : (generalCutOutputData M.data M.wellFormed A true).incidence.PieceIsElementary S B) :
    (q1217PieceEffectivePairs (generalCutOutputData M.data M.wellFormed A true).incidence
      (q1217ActualFreeEffectivePairs M lowest A closed candidate) B).card ≤ 8 := by
  let native := (generalCutOutputData M.data M.wellFormed A true).incidence
  let wf := generalCutOutputData_wellFormed M.data M.wellFormed A true
  have size : B.card ≤ 2 := by
    rcases elementary with two | three | four | thirtyThree | fortyFour
    · exact (native.card_eq_one_of_pieceIsTwo two).le.trans (by decide)
    · exact (native.card_eq_one_of_pieceIsThree three).le.trans (by decide)
    · exact (native.card_eq_one_of_pieceIsFour four).le.trans (by decide)
    · exact (native.card_eq_two_of_pieceIsThirtyThree thirtyThree).le
    · exact (native.card_eq_two_of_pieceIsFortyFour fortyFour).le
  have bound := q1217_piece_effective_pairs_card wf.linePathWellFormed wf.atomsHaveTwoTopPorts
    wf.atomsHaveTwoBottomPorts (q1217ActualFreeEffectivePairs M lowest A closed candidate)
    (q1217_actual_free_effective_degree M lowest A closed candidate) B
  omega

end Boltzmann.HardSphere

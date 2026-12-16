module

public import Boltzmann.Molecule.InitialGainDecoration
public import Boltzmann.Molecule.Cutting.Definition94
public import Boltzmann.Molecule.Cutting.Good
public import Boltzmann.Molecule.Cutting.CutEffect

/-!
# The author-corrected initial-gain branch of Definition 9.4

The gain is read from the original source's selected `InitialGainSet`.
A cut component must contain the port of that very original bottom edge;
same-line or same-ov-segment copies do not create new gain witnesses.
Empty ends are read separately and are not required to have an atom.

Only the Three, Four and empty clauses change. The normal Three clause
excludes the new good branch as well. These are the classification readers
needed by the Section 10 normalization and Section 12 initial-support cases.
The scalar payment and its disjoint allocation are proved separately.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.InitialGainGoodness

open Classical
noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

variable {data : MoleculeData}

/-- A selected original bottom end is incident to an atom of this piece.
There is no transport through an ov segment in this definition. -/
def HasGainAt (gain : InitialGainSet data)
    (atoms : Finset data.incidence.Atom) : Prop :=
  ∃ bottom ∈ gain.ends, ∃ port : data.incidence.Port,
    data.incidence.portEdge port = bottom.1 ∧ data.incidence.portAtom port ∈ atoms

/-- A selected original bottom edge, with its actual bottom-end proof. -/
def HasGainEdge (gain : InitialGainSet data) (edge : data.incidence.Edge) : Prop :=
  ∃ bottom ∈ gain.ends, bottom.1 = edge

@[simp] theorem empty_hasGainAt (atoms : Finset data.incidence.Atom) :
    ¬ HasGainAt (InitialGainSet.empty data) atoms := by
  simp [HasGainAt, InitialGainSet.empty]

@[simp] theorem empty_hasGainEdge (edge : data.incidence.Edge) :
    ¬ HasGainEdge (InitialGainSet.empty data) edge := by
  simp [HasGainEdge, InitialGainSet.empty]

/-- The new branch always supplies an actual original bottom end, never a
cut-created end or a partner invented for a singleton. -/
theorem bottom_of_hasGainEdge (gain : InitialGainSet data)
    {edge : data.incidence.Edge} (marked : HasGainEdge gain edge) :
    data.incidence.IsBottomEnd edge := by
  obtain ⟨bottom, _, rfl⟩ := marked
  exact bottom.2

/-- Empty original ends have no incident atom, so the empty and atom-bearing
readers cannot consume the same marked end. -/
theorem empty_gain_has_no_port (wellFormed : data.WellFormed)
    {bottom : data.incidence.BottomEnd}
    (empty : data.incidence.edgeForm bottom.1 = .emptyEnd) :
    ¬ ∃ port : data.incidence.Port, data.incidence.portEdge port = bottom.1 := by
  rintro ⟨port, atBottom⟩
  have noPorts := wellFormed.emptyEndsHaveNoPorts bottom.1 empty
  have hasPort : 0 < (data.incidence.portsOfEdge bottom.1).card :=
    Finset.card_pos.mpr ⟨port, (data.incidence.mem_portsOfEdge _ _).mpr atBottom⟩
  omega

/-- The original bottom-end identity has at most one port. In particular
two disjoint atom pieces cannot spend its mark independently. -/
theorem port_unique (wellFormed : data.WellFormed)
    (bottom : data.incidence.BottomEnd) {first second : data.incidence.Port}
    (atFirst : data.incidence.portEdge first = bottom.1)
    (atSecond : data.incidence.portEdge second = bottom.1) : first = second := by
  have endEdge := (data.incidence.isBottomEnd_iff bottom.1).mp bottom.2 |>.1
  rcases (data.incidence.mem_endEdges bottom.1).mp endEdge with free | fixed | empty
  · exact data.incidence.nonemptyEnd_unique_port wellFormed.linePathWellFormed
      free atFirst atSecond
  · exact data.incidence.nonemptyEnd_unique_port wellFormed.linePathWellFormed
      fixed atFirst atSecond
  · exact False.elim (empty_gain_has_no_port wellFormed empty ⟨first, atFirst⟩)

namespace Component

variable {d : ℕ} (gain : InitialGainSet data)
    (ctx : RawIncidence.GoodnessContext d data.incidence)

def IsGoodThree (earlier : data.incidence.CutMolecule)
    (X : data.incidence.CutComponent) : Prop :=
  ctx.IsGoodThree earlier X ∨ (X.IsThree ∧ HasGainAt gain X.atoms)

def IsGoodFour (earlier : data.incidence.CutMolecule)
    (X : data.incidence.CutComponent) : Prop :=
  ctx.IsGoodFour earlier X ∨ (X.IsFour ∧ HasGainAt gain X.atoms)

def IsGood (earlier : data.incidence.CutMolecule)
    (X : data.incidence.CutComponent) : Prop :=
  ctx.IsGood earlier X ∨ ((X.IsThree ∨ X.IsFour) ∧ HasGainAt gain X.atoms)

def IsNormal (earlier : data.incidence.CutMolecule)
    (X : data.incidence.CutComponent) : Prop :=
  X.IsTwo ∨ (X.IsThree ∧ ¬ IsGoodThree gain ctx earlier X) ∨
    (X.IsThirtyThreeA ∧ ¬ ctx.IsGoodThirtyThreeA X)

def IsGoodEmptyEnd (edge : data.incidence.Edge) : Prop :=
  ctx.IsGoodEmptyEnd edge ∨
    (data.incidence.edgeForm edge = .emptyEnd ∧ HasGainEdge gain edge)

theorem good_of_old {earlier : data.incidence.CutMolecule}
    {X : data.incidence.CutComponent} (good : ctx.IsGood earlier X) :
    IsGood gain ctx earlier X := Or.inl good

theorem good_three_of_gain {earlier : data.incidence.CutMolecule}
    {X : data.incidence.CutComponent} (shape : X.IsThree)
    (marked : HasGainAt gain X.atoms) : IsGood gain ctx earlier X :=
  Or.inr ⟨Or.inl shape, marked⟩

theorem good_four_of_gain {earlier : data.incidence.CutMolecule}
    {X : data.incidence.CutComponent} (shape : X.IsFour)
    (marked : HasGainAt gain X.atoms) : IsGood gain ctx earlier X :=
  Or.inr ⟨Or.inr shape, marked⟩

theorem good_empty_of_gain {edge : data.incidence.Edge}
    (shape : data.incidence.edgeForm edge = .emptyEnd)
    (marked : HasGainEdge gain edge) : IsGoodEmptyEnd gain ctx edge :=
  Or.inr ⟨shape, marked⟩

theorem normal_implies_old {earlier : data.incidence.CutMolecule}
    {X : data.incidence.CutComponent} (normal : IsNormal gain ctx earlier X) :
    ctx.IsNormal earlier X := by
  rcases normal with two | three | thirtyThree
  · exact Or.inl two
  · exact Or.inr (Or.inl ⟨three.1, fun old => three.2 (Or.inl old)⟩)
  · exact Or.inr (Or.inr thirtyThree)

/-- Old normal pieces are reclassified when they have a selected bottom
gain. Thus old normality is not silently reused as new normality. -/
theorem old_normal_good_or_normal {earlier : data.incidence.CutMolecule}
    {X : data.incidence.CutComponent} (normal : ctx.IsNormal earlier X) :
    IsGood gain ctx earlier X ∨ IsNormal gain ctx earlier X := by
  rcases normal with two | three | thirtyThree
  · exact Or.inr (Or.inl two)
  · by_cases marked : HasGainAt gain X.atoms
    · exact Or.inl (good_three_of_gain gain ctx three.1 marked)
    · exact Or.inr (Or.inr (Or.inl ⟨three.1, by
        rintro (old | new)
        · exact three.2 old
        · exact marked new.2⟩))
  · exact Or.inr (Or.inr (Or.inr thirtyThree))

@[simp] theorem empty_good_iff (earlier : data.incidence.CutMolecule)
    (X : data.incidence.CutComponent) :
    IsGood (InitialGainSet.empty data) ctx earlier X ↔ ctx.IsGood earlier X := by
  simp [IsGood]

@[simp] theorem empty_normal_iff (earlier : data.incidence.CutMolecule)
    (X : data.incidence.CutComponent) :
    IsNormal (InitialGainSet.empty data) ctx earlier X ↔ ctx.IsNormal earlier X := by
  simp [IsNormal, IsGoodThree, RawIncidence.GoodnessContext.IsNormal]

@[simp] theorem empty_empty_good_iff (edge : data.incidence.Edge) :
    IsGoodEmptyEnd (InitialGainSet.empty data) ctx edge ↔ ctx.IsGoodEmptyEnd edge := by
  simp [IsGoodEmptyEnd]

end Component

namespace Piece

variable {d : ℕ} (gain : InitialGainSet data)
    (D : data.incidence.SplittingData d)

def GoodThree (S A : Finset data.incidence.Atom) : Prop :=
  data.incidence.GoodThree S A D ∨
    (data.incidence.PieceIsThree S A ∧ HasGainAt gain A)

def GoodFour (S A : Finset data.incidence.Atom) : Prop :=
  data.incidence.GoodFour S A D ∨
    (data.incidence.PieceIsFour S A ∧ HasGainAt gain A)

def IsGood (S A : Finset data.incidence.Atom) : Prop :=
  data.incidence.IsGoodPiece S A D ∨
    ((data.incidence.PieceIsThree S A ∨ data.incidence.PieceIsFour S A) ∧
      HasGainAt gain A)

def IsNormal (S A : Finset data.incidence.Atom) : Prop :=
  data.incidence.PieceIsTwo S A ∨
    (data.incidence.PieceIsThree S A ∧ ¬ GoodThree gain D S A) ∨
    (data.incidence.PieceIsThirtyThreeA S A ∧ ¬ data.incidence.GoodThirtyThreeA S A D)

def IsGoodEmptyEnd (edge : data.incidence.Edge) : Prop :=
  data.incidence.IsGoodEmptyEnd D edge ∨
    (data.incidence.edgeForm edge = .emptyEnd ∧ HasGainEdge gain edge)

theorem good_of_old {S A : Finset data.incidence.Atom}
    (good : data.incidence.IsGoodPiece S A D) : IsGood gain D S A := Or.inl good

theorem good_three_of_gain {S A : Finset data.incidence.Atom}
    (shape : data.incidence.PieceIsThree S A) (marked : HasGainAt gain A) :
    IsGood gain D S A := Or.inr ⟨Or.inl shape, marked⟩

theorem good_four_of_gain {S A : Finset data.incidence.Atom}
    (shape : data.incidence.PieceIsFour S A) (marked : HasGainAt gain A) :
    IsGood gain D S A := Or.inr ⟨Or.inr shape, marked⟩

theorem good_empty_of_gain {edge : data.incidence.Edge}
    (shape : data.incidence.edgeForm edge = .emptyEnd)
    (marked : HasGainEdge gain edge) : IsGoodEmptyEnd gain D edge :=
  Or.inr ⟨shape, marked⟩

theorem good_isElementary {S A : Finset data.incidence.Atom}
    (good : IsGood gain D S A) : data.incidence.PieceIsElementary S A := by
  rcases good with old | ⟨shape | shape, _⟩
  · exact data.incidence.pieceIsElementary_of_isGoodPiece old
  · exact data.incidence.pieceIsElementary_of_pieceIsThree shape
  · exact data.incidence.pieceIsElementary_of_pieceIsFour shape

theorem normal_implies_old {S A : Finset data.incidence.Atom}
    (normal : IsNormal gain D S A) : data.incidence.IsNormalPiece S A D := by
  rcases normal with two | three | thirtyThree
  · exact Or.inl two
  · exact Or.inr (Or.inl ⟨three.1, fun old => three.2 (Or.inl old)⟩)
  · exact Or.inr (Or.inr thirtyThree)

theorem old_normal_good_or_normal {S A : Finset data.incidence.Atom}
    (normal : data.incidence.IsNormalPiece S A D) :
    IsGood gain D S A ∨ IsNormal gain D S A := by
  rcases normal with two | three | thirtyThree
  · exact Or.inr (Or.inl two)
  · by_cases marked : HasGainAt gain A
    · exact Or.inl (good_three_of_gain gain D three.1 marked)
    · exact Or.inr (Or.inr (Or.inl ⟨three.1, by
        rintro (old | new)
        · exact three.2 old
        · exact marked new.2⟩))
  · exact Or.inr (Or.inr (Or.inr thirtyThree))

@[simp] theorem empty_good_iff (S A : Finset data.incidence.Atom) :
    IsGood (InitialGainSet.empty data) D S A ↔ data.incidence.IsGoodPiece S A D := by
  simp [IsGood]

@[simp] theorem empty_normal_iff (S A : Finset data.incidence.Atom) :
    IsNormal (InitialGainSet.empty data) D S A ↔ data.incidence.IsNormalPiece S A D := by
  simp [IsNormal, GoodThree, RawIncidence.IsNormalPiece]

@[simp] theorem empty_empty_good_iff (edge : data.incidence.Edge) :
    IsGoodEmptyEnd (InitialGainSet.empty data) D edge ↔
      data.incidence.IsGoodEmptyEnd D edge := by
  simp [IsGoodEmptyEnd]

end Piece
end
end Boltzmann.Molecule.InitialGainGoodness

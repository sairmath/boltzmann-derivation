module

public import Boltzmann.HardSphere.Equation588AtomFreeRunBoundary

/-!
# Original atom-free lines and actual empty edges are equivalent

The full original line-path certificate identifies every atom-free line
with its actual unique bottom end, which has emptyEnd form. Conversely,
an actual empty edge is a bottom end, and its original owner carries no
atom by the already proved empty-particle-line equivalence. The existing
line/end inverse laws prove both carrier inverses, without enumeration.

Source: the empty-end convention and unique ends in Definition 3.1(1b),(2),
printed pages 25--26, and the atom-free runs in the merge (5.87)--(5.88),
pages 57--58. No lifespan coverage, line count, forest, representative,
or cut/gluing certificate is assumed beyond the displayed actual path law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- Every actual original empty edge has an atom-free original owner. -/
theorem originalEmptyEdge_owner_atomFree (incidence : RawIncidence)
    (hpath : incidence.LinePathWellFormed)
    (edge : {edge : incidence.Edge // incidence.edgeForm edge = .emptyEnd}) :
    ¬ ∃ atom : incidence.Atom, incidence.AtomOnLine atom (incidence.lineOfEdge edge.1) := by
  intro bearing
  exact ((equation588_bottomEnd_not_empty_iff_owner_atomBearing incidence hpath
    ⟨edge.1, incidence.isBottomEnd_of_emptyEnd edge.2⟩).mpr bearing) edge.2

/-- The complete atom-free original line carrier is equivalent to the
complete original empty-edge carrier, using its actual unique bottom end. -/
def originalAtomFreeLineEquivEmptyEdge (incidence : RawIncidence)
    (hpath : incidence.LinePathWellFormed) :
    {line : incidence.Line // ¬ ∃ atom : incidence.Atom, incidence.AtomOnLine atom line} ≃
      {edge : incidence.Edge // incidence.edgeForm edge = .emptyEnd} where
  toFun line := ⟨(hpath.lineEnds.bottomEndOf line.1).1,
    ((equation588_formsEmptyParticleLinePath_iff_atomFree incidence hpath line.1).mpr line.2).1⟩
  invFun edge := ⟨incidence.lineOfEdge edge.1, originalEmptyEdge_owner_atomFree incidence hpath edge⟩
  left_inv line := Subtype.ext (hpath.lineEnds.lineOfEdge_bottomEndOf line.1)
  right_inv edge := Subtype.ext (congrArg (fun endEdge : incidence.BottomEnd => endEdge.1)
    (hpath.lineEnds.bottomEndOf_lineOfEdge
      ⟨edge.1, incidence.isBottomEnd_of_emptyEnd edge.2⟩))

/-- The forward map names the actual original bottom-end identity. -/
@[simp] theorem originalAtomFreeLineEquivEmptyEdge_val (incidence : RawIncidence)
    (hpath : incidence.LinePathWellFormed)
    (line : {line : incidence.Line // ¬ ∃ atom : incidence.Atom, incidence.AtomOnLine atom line}) :
    (originalAtomFreeLineEquivEmptyEdge incidence hpath line).1 =
      (hpath.lineEnds.bottomEndOf line.1).1 := rfl

/-- The inverse map keeps the actual original edge owner, not a label. -/
@[simp] theorem originalAtomFreeLineEquivEmptyEdge_symm_val (incidence : RawIncidence)
    (hpath : incidence.LinePathWellFormed)
    (edge : {edge : incidence.Edge // incidence.edgeForm edge = .emptyEnd}) :
    ((originalAtomFreeLineEquivEmptyEdge incidence hpath).symm edge).1 =
      incidence.lineOfEdge edge.1 := rfl

/-- The original owning line is preserved by the empty-edge map. -/
@[simp] theorem originalAtomFreeLineEquivEmptyEdge_owner (incidence : RawIncidence)
    (hpath : incidence.LinePathWellFormed)
    (line : {line : incidence.Line // ¬ ∃ atom : incidence.Atom, incidence.AtomOnLine atom line}) :
    incidence.lineOfEdge (originalAtomFreeLineEquivEmptyEdge incidence hpath line).1 =
      line.1 := hpath.lineEnds.lineOfEdge_bottomEndOf line.1

/-- The retained original edge has actual emptyEnd form. -/
@[simp] theorem originalAtomFreeLineEquivEmptyEdge_form (incidence : RawIncidence)
    (hpath : incidence.LinePathWellFormed)
    (line : {line : incidence.Line // ¬ ∃ atom : incidence.Atom, incidence.AtomOnLine atom line}) :
    incidence.edgeForm (originalAtomFreeLineEquivEmptyEdge incidence hpath line).1 =
      .emptyEnd := (originalAtomFreeLineEquivEmptyEdge incidence hpath line).2

/-- The same original empty edge is also the actual unique top end. -/
@[simp] theorem originalAtomFreeLineEquivEmptyEdge_topEnd (incidence : RawIncidence)
    (hpath : incidence.LinePathWellFormed)
    (line : {line : incidence.Line // ¬ ∃ atom : incidence.Atom, incidence.AtomOnLine atom line}) :
    (hpath.lineEnds.topEndOf line.1).1 =
      (originalAtomFreeLineEquivEmptyEdge incidence hpath line).1 :=
  hpath.topEndOf_eq_bottomEndOf_of_bottom_emptyEnd line.1
    (originalAtomFreeLineEquivEmptyEdge incidence hpath line).2

end

end Boltzmann.HardSphere

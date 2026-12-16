module

public import Boltzmann.Molecule.Cutting.ToyCutMolecule
public import Boltzmann.Molecule.Cutting.ToyCutOutputData

/-!
# Standalone outputs and residual-only composition of actual cuts

The first free output is put aside. A second operation acts only on the
first fixed remainder, with its atom set pulled back through the actual
original-atom map. In particular, the first free output's empty ends are
not fed to the second operation. All output certificates are constructed
from the original source certificate.

Global initial-link pairs are retained in `toyCutData`; each standalone
output has the existing restriction's exact internal-link carrier. A pair
joining different outputs is not claimed to belong to either internal
carrier or to disappear from the original global data.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section
attribute [local instance] Classical.propDecidable

/-- The complete standalone output on a specified side of an actual cut.
The free side is `true`; the fixed remainder is `false`. -/
abbrev toyCutOutput (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) (side : Bool) : MoleculeData :=
  data.incidence.toyCutOutputData A (data.toyCutLayers hdata A)
    (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A) side

theorem toyCutOutput_wellFormed (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) (side : Bool) :
    (data.toyCutOutput hdata A side).WellFormed :=
  data.incidence.toyCutOutputData_wellFormed A (data.toyCutLayers hdata A)
    (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A) side

/-- The actual first-output atom map, with the exact original side predicate. -/
abbrev toyCutOutputAtoms (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) (side : Bool) :
    (data.toyCutOutput hdata A side).incidence.Atom ≃
      {a : data.incidence.Atom // decide (a ∈ A) = side} :=
  data.incidence.toyCutOutputAtomEquiv A (data.toyCutLayers hdata A)
    (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A) side

theorem toyCutOutput_isCMolecule (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) (side : Bool) (hC : data.IsCMolecule) :
    (data.toyCutOutput hdata A side).IsCMolecule := by
  intro a
  rw [RawIncidence.toyCutOutput_atomKind]
  exact hC _

/-- Pull the next original cut set into the actual fixed remainder. -/
def toyCutRemainingSelection (data : MoleculeData) (hdata : data.WellFormed)
    (A B : Finset data.incidence.Atom) :
    Finset (data.toyCutOutput hdata A false).incidence.Atom :=
  Finset.univ.filter fun a => (data.toyCutOutputAtoms hdata A false a).1 ∈ B

@[simp] theorem mem_toyCutRemainingSelection (data : MoleculeData)
    (hdata : data.WellFormed) (A B : Finset data.incidence.Atom)
    (a : (data.toyCutOutput hdata A false).incidence.Atom) :
    a ∈ data.toyCutRemainingSelection hdata A B ↔
      (data.toyCutOutputAtoms hdata A false a).1 ∈ B := by
  simp [toyCutRemainingSelection]

/-- A second actual output, obtained by cutting only the first fixed
remainder. The first free output is a separate retained value. -/
abbrev toyCutSecondOutput (data : MoleculeData) (hdata : data.WellFormed)
    (A B : Finset data.incidence.Atom) (side : Bool) : MoleculeData :=
  (data.toyCutOutput hdata A false).toyCutOutput
    (data.toyCutOutput_wellFormed hdata A false)
    (data.toyCutRemainingSelection hdata A B) side

theorem toyCutSecondOutput_wellFormed (data : MoleculeData) (hdata : data.WellFormed)
    (A B : Finset data.incidence.Atom) (side : Bool) :
    (data.toyCutSecondOutput hdata A B side).WellFormed :=
  (data.toyCutOutput hdata A false).toyCutOutput_wellFormed
    (data.toyCutOutput_wellFormed hdata A false)
    (data.toyCutRemainingSelection hdata A B) side

/-- The two emitted free molecules followed by the actual fixed remainder.
This list records the original operation order and keeps the first output. -/
def toyCutTwoOutputs (data : MoleculeData) (hdata : data.WellFormed)
    (A B : Finset data.incidence.Atom) : List MoleculeData :=
  [data.toyCutOutput hdata A true,
    data.toyCutSecondOutput hdata A B true,
    data.toyCutSecondOutput hdata A B false]

theorem toyCutTwoOutputs_wellFormed (data : MoleculeData) (hdata : data.WellFormed)
    (A B : Finset data.incidence.Atom) :
    ∀ output ∈ data.toyCutTwoOutputs hdata A B, output.WellFormed := by
  intro output h
  simp only [toyCutTwoOutputs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact data.toyCutOutput_wellFormed hdata A true
  · exact data.toyCutSecondOutput_wellFormed hdata A B true
  · exact data.toyCutSecondOutput_wellFormed hdata A B false

/-- The first emitted molecule is retained literally by residual-only
composition, including all its empty edges, layers and internal links. -/
theorem toyCutTwoOutputs_first (data : MoleculeData) (hdata : data.WellFormed)
    (A B : Finset data.incidence.Atom) :
    (data.toyCutTwoOutputs hdata A B).head? = some (data.toyCutOutput hdata A true) := rfl

end
end Boltzmann.Molecule.MoleculeData

module

public import Boltzmann.HardSphere.Equation587ExactRegularRepresentativeSequence

/-!
# Literal first, last and adjacent indices for the complete counting code

The physical index carrier is exactly [1:ell]. Adjacent interfaces use
[1:ell-1], with lower k and upper k+1. Their lower injection and coverage
of every actual adjacent pair are proved, including the empty interface
carrier when ell=1. No molecule-specific index renumbering is counted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

/-- Literal first physical piece. -/
def proposition72FirstLayer {L : ℕ} (ell : PositiveCumulantLayerIndex L) :
    PositiveCumulantLayerIndex ell.1 :=
  ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, (Finset.mem_Icc.mp ell.2).1⟩⟩

/-- Exactly the original adjacent interface positions [1:ell-1]. -/
abbrev Proposition72CodeInterface {L : ℕ} (ell : PositiveCumulantLayerIndex L) :=
  PositiveCumulantLayerIndex (ell.1 - 1)

/-- The lower original layer of an actual adjacent interface. -/
def proposition72InterfaceLower {L : ℕ} (ell : PositiveCumulantLayerIndex L)
    (boundary : Proposition72CodeInterface ell) : PositiveCumulantLayerIndex ell.1 :=
  ⟨boundary.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp boundary.2).1,
    (Finset.mem_Icc.mp boundary.2).2.trans (Nat.sub_le _ _)⟩⟩

/-- The upper original layer is its exact successor. -/
def proposition72InterfaceUpper {L : ℕ} (ell : PositiveCumulantLayerIndex L)
    (boundary : Proposition72CodeInterface ell) : PositiveCumulantLayerIndex ell.1 := by
  have first := (Finset.mem_Icc.mp ell.2).1
  have member := Finset.mem_Icc.mp boundary.2
  exact ⟨boundary.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

/-- The actual two piece indices are adjacent, with no gap or endpoint shift. -/
theorem proposition72Interface_adjacent {L : ℕ} (ell : PositiveCumulantLayerIndex L)
    (boundary : Proposition72CodeInterface ell) :
    (proposition72InterfaceLower ell boundary).1 + 1 =
      (proposition72InterfaceUpper ell boundary).1 := rfl

/-- Different actual interfaces retain different original lower indices. -/
theorem proposition72InterfaceLower_injective {L : ℕ} (ell : PositiveCumulantLayerIndex L) :
    Function.Injective (proposition72InterfaceLower ell) := by
  intro first second same
  exact Subtype.ext (congrArg (fun k : PositiveCumulantLayerIndex ell.1 => k.1) same)

/-- Every original adjacent pair appears in the counted interface carrier. -/
theorem proposition72Interface_covers {L : ℕ} (ell : PositiveCumulantLayerIndex L)
    (current next : PositiveCumulantLayerIndex ell.1) (adjacent : current.1 + 1 = next.1) :
    ∃ boundary : Proposition72CodeInterface ell,
      proposition72InterfaceLower ell boundary = current ∧
        proposition72InterfaceUpper ell boundary = next := by
  have first := (Finset.mem_Icc.mp current.2).1
  have last := (Finset.mem_Icc.mp next.2).2
  let boundary : Proposition72CodeInterface ell := ⟨current.1, Finset.mem_Icc.mpr ⟨first, by omega⟩⟩
  exact ⟨boundary, Subtype.ext rfl, Subtype.ext adjacent⟩

end Boltzmann.HardSphere

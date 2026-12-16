module

public import Boltzmann.Molecule.Section14GraftMolecule
public import Boltzmann.Molecule.Section14GraftDescendants

/-! # Proposition 14.4: zero original recollision number of the graft -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14Graft
open Classical
noncomputable section

variable (branches : Fin 2 → Section14TreeBranchClass) (kind : AtomKind)

private theorem path_component {first last : (incidence branches kind).Atom}
    (path : Relation.ReflTransGen (incidence branches kind).Parent first last) :
    (incidence branches kind).SameBondComponentWithin Finset.univ
      ⟨first, Finset.mem_univ _⟩ ⟨last, Finset.mem_univ _⟩ := by
  induction path with
  | refl => exact Relation.EqvGen.refl _
  | tail path step ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ (Or.inl step))

/-- The full original bond-component quotient has exactly one component,
as every atom descends from the actual new root. -/
theorem bondComponentNumber_one : (incidence branches kind).bondComponentNumber Finset.univ = 1 := by
  have fromRoot (atom : (incidence branches kind).Atom) := path_component branches kind
    (((incidence branches kind).mem_descendantsOf (newRootAtom branches kind) atom).mp
      (show atom ∈ (incidence branches kind).descendantsOf (newRootAtom branches kind) by
        rw [allDescendants]; exact Finset.mem_univ _))
  letI : Subsingleton ((incidence branches kind).BondComponent Finset.univ) := ⟨by
    intro first second
    refine Quotient.inductionOn₂ first second ?_
    intro first second
    apply Quotient.sound
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (fromRoot first.val)) (fromRoot second.val)⟩
  letI : Unique ((incidence branches kind).BondComponent Finset.univ) :=
    { default := Quotient.mk ((incidence branches kind).bondComponentSetoid Finset.univ)
        ⟨newRootAtom branches kind, Finset.mem_univ _⟩
      uniq := fun _ => Subsingleton.elim _ _ }
  exact Fintype.card_unique

/-- The original rho of the whole graft is zero. The original port/path
count and the produced n+1 particle count give exactly n-1 bonds, while
actual descendant connectivity gives one original bond component. -/
theorem recollisionZero : (incidence branches kind).recollisionNumber (linePath branches kind).bondOrientation Finset.univ = 0 := by
  have emptyEdges : (incidence branches kind).emptyEndEdges = ∅ := by
    ext edge
    simp only [RawIncidence.mem_emptyEndEdges, Finset.notMem_empty, iff_false]
    exact edge_ne_empty branches kind edge
  have counts := (incidence branches kind).card_bondEdges_add_card_line
    (linePath branches kind) (atomsHaveTwoTopPorts branches kind) (atomsHaveTwoBottomPorts branches kind)
  rw [Identity.card, Identity.card, emptyEdges, Finset.card_empty, Nat.add_zero] at counts
  have particles := lineCount branches kind
  have bonds : (incidence branches kind).bondEdges.card + 1 = (incidence branches kind).atomCount := by omega
  have within : (incidence branches kind).bondsWithin (linePath branches kind).bondOrientation Finset.univ = Finset.univ := by
    ext bond
    simp only [RawIncidence.mem_bondsWithin, Finset.mem_univ, and_self]
  have bondNumber : (incidence branches kind).bondNumberWithin (linePath branches kind).bondOrientation Finset.univ =
      (incidence branches kind).bondEdges.card := by
    rw [RawIncidence.bondNumberWithin, within, Finset.card_univ, RawIncidence.card_bondEdge]
  unfold RawIncidence.recollisionNumber
  rw [bondNumber, Finset.card_univ, Identity.card, bondComponentNumber_one]
  omega

end
end Boltzmann.Molecule.Section14Graft

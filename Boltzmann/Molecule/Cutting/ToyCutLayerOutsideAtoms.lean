module

public import Boltzmann.Molecule.Cutting.ToyLayerSelection
public import Boltzmann.Molecule.Cutting.ToyCutOperationCarriers

/-!
# Actual atom identities outside the selected layer window

After saving the free output on the closed selected window, the second
cut extracts all atoms strictly above that window from its fixed remainder.
Its final fixed output contains precisely the original atoms strictly below
the window. The correspondences below compose the actual cut decoders;
they neither change the physical layer bounds nor infer maps from counts.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace LayerData

variable {M : RawIncidence}

/-- The closed layer window and the strict upper outside carrier are disjoint. -/
theorem toySelectedAtoms_disjoint_above (data : LayerData M)
    (lower upper : AtomLayer data.bounds) :
    Disjoint (data.toySelectedAtoms lower upper)
      (data.toyUpperAtoms upper data.bounds.top) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  exact (not_lt_of_ge ((data.mem_toySelectedAtoms lower upper a).mp ha).2)
    ((data.mem_toyUpperAtoms upper data.bounds.top a).mp hb).1

/-- Removing the closed window and all higher atoms leaves exactly the
strict lower outside carrier, with the original atom identities. -/
theorem toySelectedAtoms_union_above_compl (data : LayerData M)
    (lower upper : AtomLayer data.bounds) (horder : lower.val ≤ upper.val) :
    (data.toySelectedAtoms lower upper ∪
      data.toyUpperAtoms upper data.bounds.top)ᶜ =
        Finset.univ.filter (fun a => (data.atomLayer a).val < lower.val) := by
  classical
  ext a
  have htop := AtomLayer.le_upper (data.atomLayer a)
  simp only [Finset.mem_compl, Finset.mem_union, mem_toySelectedAtoms,
    mem_toyUpperAtoms, Finset.mem_filter, Finset.mem_univ, true_and]
  change ¬ (lower.val ≤ (data.atomLayer a).val ∧
      (data.atomLayer a).val ≤ upper.val ∨
    upper.val < (data.atomLayer a).val ∧
      (data.atomLayer a).val ≤ data.bounds.ellHi) ↔ _
  omega

end LayerData

namespace MoleculeData

noncomputable section
attribute [local instance] Classical.propDecidable

/-- The actual second fixed output is decoded to its original lower atom,
by composing the existing two-cut decoder with the proved set identity. -/
def toyCutLayerOutsideFixedAtoms (data : MoleculeData) (hdata : data.WellFormed)
    (lower upper : AtomLayer data.layers.bounds) (horder : lower.val ≤ upper.val) :
    (data.toyCutSecondOutput hdata (data.layers.toySelectedAtoms lower upper)
      (data.layers.toyUpperAtoms upper data.layers.bounds.top) false).incidence.Atom ≃
        {a : data.incidence.Atom // (data.layers.atomLayer a).val < lower.val} :=
  (data.toyCutSecondFixedAtoms hdata (data.layers.toySelectedAtoms lower upper)
    (data.layers.toyUpperAtoms upper data.layers.bounds.top)).trans
      (Equiv.subtypeEquivRight fun a => by
        rw [data.layers.toySelectedAtoms_union_above_compl lower upper horder]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and])

/-- The lower-atom map retains exactly the actual composed original identity. -/
theorem toyCutLayerOutsideFixedAtoms_decode (data : MoleculeData)
    (hdata : data.WellFormed) (lower upper : AtomLayer data.layers.bounds)
    (horder : lower.val ≤ upper.val)
    (a : (data.toyCutSecondOutput hdata (data.layers.toySelectedAtoms lower upper)
      (data.layers.toyUpperAtoms upper data.layers.bounds.top) false).incidence.Atom) :
    (data.toyCutLayerOutsideFixedAtoms hdata lower upper horder a).val =
      (data.toyCutSecondOutputAtoms hdata (data.layers.toySelectedAtoms lower upper)
        (data.layers.toyUpperAtoms upper data.layers.bounds.top) false a).val := rfl

/-- Every actual second free atom lies strictly above the saved window. -/
theorem toyCutLayerOutside_free_atomLayer (data : MoleculeData)
    (hdata : data.WellFormed) (lower upper : AtomLayer data.layers.bounds)
    (a : (data.toyCutSecondOutput hdata (data.layers.toySelectedAtoms lower upper)
      (data.layers.toyUpperAtoms upper data.layers.bounds.top) true).incidence.Atom) :
    upper.val < ((data.toyCutSecondOutput hdata
      (data.layers.toySelectedAtoms lower upper)
      (data.layers.toyUpperAtoms upper data.layers.bounds.top) true).layers.atomLayer a).val := by
  rw [data.toyCutSecondOutput_atomLayer]
  have ha := (data.toyCutSecondFreeAtoms_of_disjoint hdata
    (data.layers.toySelectedAtoms lower upper)
    (data.layers.toyUpperAtoms upper data.layers.bounds.top)
    (data.layers.toySelectedAtoms_disjoint_above lower upper) a).property
  exact ((data.layers.mem_toyUpperAtoms upper data.layers.bounds.top _).mp ha).1

/-- Every actual final fixed atom lies strictly below the saved window. -/
theorem toyCutLayerOutside_fixed_atomLayer (data : MoleculeData)
    (hdata : data.WellFormed) (lower upper : AtomLayer data.layers.bounds)
    (horder : lower.val ≤ upper.val)
    (a : (data.toyCutSecondOutput hdata (data.layers.toySelectedAtoms lower upper)
      (data.layers.toyUpperAtoms upper data.layers.bounds.top) false).incidence.Atom) :
    ((data.toyCutSecondOutput hdata (data.layers.toySelectedAtoms lower upper)
      (data.layers.toyUpperAtoms upper data.layers.bounds.top) false).layers.atomLayer a).val <
        lower.val := by
  rw [data.toyCutSecondOutput_atomLayer]
  exact (data.toyCutLayerOutsideFixedAtoms hdata lower upper horder a).property

end
end MoleculeData
end Boltzmann.Molecule

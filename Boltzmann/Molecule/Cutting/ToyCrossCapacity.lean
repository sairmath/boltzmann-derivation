module

public import Boltzmann.Molecule.Cutting.ToyLayerBonds

/-!
# Original cross bonds and the fixed upper set X

The observation on printed page 100 that X has size comparable to the
cross-bond count follows from the two actual bottom ports at each upper
atom. Each original bond is mapped to its actual bottom port before any
cardinality is taken. Parallel bond identities remain distinct.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section

/-- The two bottom ports at each member of the original fixed X bound all
original cross bonds. No tree, connectivity, or NoTwo premise is needed. -/
theorem toy_cross_card_le_twice_X_card (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (hbottom : M.AtomsHaveTwoBottomPorts)
    (U D : Finset M.Atom) :
    (M.toyCrossBonds orientation U D).card ≤ 2 * (M.toyX orientation U D).card := by
  classical
  let bonds := M.toyCrossBonds orientation U D
  let X := M.toyX orientation U D
  have hinj : Function.Injective (fun e : M.BondEdge => orientation.portOnSide e .bottom) := by
    intro e f heq
    apply Subtype.ext
    have he := congrArg M.portEdge heq
    simpa only [orientation.portEdge_portOnSide] using he
  have hports : bonds.image (fun e => orientation.portOnSide e .bottom) ⊆
      X.biUnion M.bottomPortsAt := by
    intro port hport
    obtain ⟨bond, hbond, rfl⟩ := Finset.mem_image.mp hport
    have hX : orientation.parentAtom bond ∈ X :=
      (M.mem_toyX orientation U D _).mpr
        ⟨((M.mem_toyCrossBonds orientation U D bond).mp hbond).1,
          bond, (M.mem_toyCrossAt orientation U D _ bond).mpr ⟨hbond, rfl⟩⟩
    exact Finset.mem_biUnion.mpr ⟨orientation.parentAtom bond, hX,
      (M.mem_bottomPortsAt _ _).mpr ⟨rfl, orientation.portSide_portOnSide bond .bottom⟩⟩
  calc
    bonds.card = (bonds.image (fun e => orientation.portOnSide e .bottom)).card :=
      (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (X.biUnion M.bottomPortsAt).card := Finset.card_le_card hports
    _ ≤ ∑ atom ∈ X, (M.bottomPortsAt atom).card := Finset.card_biUnion_le
    _ = 2 * X.card := by simp [M.card_bottomPortsAt hbottom, Nat.mul_comm]

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.LayerData

noncomputable section

/-- The unchanged paired-bond filter obeys the same two-port capacity on
the original upper X; its partner property is not weakened. -/
theorem toyPairedCrossBonds_card_le_twice_X_card {M : RawIncidence} (data : LayerData M)
    (orientation : M.BondOrientationWellFormed) (hbottom : M.AtomsHaveTwoBottomPorts)
    (lower upper : AtomLayer data.bounds) :
    (data.toyPairedCrossBonds orientation lower upper).card ≤
      2 * (M.toyX orientation (data.toyUpperAtoms lower upper) (data.atomsAt lower)).card := by
  classical
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans
    (M.toy_cross_card_le_twice_X_card orientation hbottom
      (data.toyUpperAtoms lower upper) (data.atomsAt lower))

end
end Boltzmann.Molecule.LayerData

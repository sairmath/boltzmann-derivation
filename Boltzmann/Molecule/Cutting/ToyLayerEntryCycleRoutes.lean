module

public import Boltzmann.Molecule.Cutting.ToyLayerEntryConnections

/-!
# Concrete continuation paths for the cycle branch

Two literal cross bonds attached to one lower component supply an avoiding
continuation. A connection from the originating middle component to a
different middle component supplies a first entry and an avoiding tail.
These are path constructions on the original selected carriers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LayerData

noncomputable section
attribute [local instance] Classical.propDecidable

variable {M : RawIncidence}

/-- Two distinct actual cross bonds attached to one lower component yield
the required continuation: an actual lower-component path followed by the
second bond. Every step differs from the first bond. -/
theorem toy_avoiding_continuation_of_paired_cross_bonds (data : LayerData M)
    (orientation : M.BondOrientationWellFormed)
    (lower upper : AtomLayer data.bounds) (entry exit : M.BondEdge) (hne : exit ≠ entry)
    (hentryU : orientation.parentAtom entry ∈ data.toyUpperAtoms lower upper)
    (hexitU : orientation.parentAtom exit ∈ data.toyUpperAtoms lower upper)
    (hentryD : orientation.childAtom entry ∈ data.atomsAt lower)
    (hexitD : orientation.childAtom exit ∈ data.atomsAt lower)
    (hconnected : M.SameBondComponentWithin (data.atomsAt lower)
      ⟨orientation.childAtom entry, hentryD⟩ ⟨orientation.childAtom exit, hexitD⟩) :
    ∃ last : M.AtomIn (data.toyUpperAtoms lower upper),
      Relation.ReflTransGen
        (fun a b : M.AtomIn (data.toyUpperAtoms lower upper ∪ data.atomsAt lower) =>
          ∃ bond : M.BondIn orientation (data.toyUpperAtoms lower upper ∪ data.atomsAt lower),
            bond.1 ≠ entry ∧ M.BondConnectsWithin orientation
              (data.toyUpperAtoms lower upper ∪ data.atomsAt lower) bond a b)
        ⟨orientation.childAtom entry, Finset.mem_union_right _ hentryD⟩
        ⟨last.1, Finset.mem_union_left _ last.2⟩ := by
  let U := data.toyUpperAtoms lower upper
  let D := data.atomsAt lower
  have hnotD : entry ∉ M.bondsWithin orientation D := by
    intro hmem
    exact Finset.disjoint_left.mp (data.toyUpperAtoms_disjoint_lower lower upper)
      hentryU ((M.mem_bondsWithin orientation D entry).mp hmem).1
  have hwalkD := M.toy_avoiding_walk_of_noninternal orientation D entry hnotD hconnected
  have hwalk := M.toy_avoiding_walk_mono orientation (Finset.subset_union_right (s₁ := U)) entry hwalkD
  let actualExit : M.BondIn orientation (U ∪ D) := ⟨exit,
    (M.mem_bondsWithin orientation (U ∪ D) exit).mpr
      ⟨Finset.mem_union_left D hexitU, Finset.mem_union_right U hexitD⟩⟩
  exact ⟨⟨orientation.parentAtom exit, hexitU⟩,
    Relation.ReflTransGen.tail hwalk ⟨actualExit, hne, Or.inr ⟨rfl, rfl⟩⟩⟩

/-- Reaching a different actual middle component forces a first entry into
the lower layer, with a continuation avoiding that entry. -/
theorem toy_entry_route_of_different_middle_components (data : LayerData M)
    (hdata : data.WellFormed) (orientation : M.BondOrientationWellFormed)
    (lower upper : AtomLayer data.bounds) (horder : lower.1 < upper.1)
    (line : M.Line)
    (anchor finish : M.AtomIn (data.toyMiddleAtoms lower upper))
    (hanchor : M.AtomOnLine anchor.1 line)
    (hconnected : M.SameBondComponentWithin (data.toyConnectionAtoms lower upper)
      ⟨anchor.1, (data.mem_toyConnectionAtoms _ _ _).mpr
        ⟨((data.mem_toyMiddleAtoms _ _ _).mp anchor.2).1.le,
          ((data.mem_toyMiddleAtoms _ _ _).mp anchor.2).2⟩⟩
      ⟨finish.1, (data.mem_toyConnectionAtoms _ _ _).mpr
        ⟨((data.mem_toyMiddleAtoms _ _ _).mp finish.2).1.le,
          ((data.mem_toyMiddleAtoms _ _ _).mp finish.2).2⟩⟩)
    (hseparate : ¬ M.SameBondComponentWithin (data.toyMiddleAtoms lower upper) anchor finish) :
    ∃ entry : M.BondEdge,
      entry ∈ M.toyCrossBonds orientation (data.toyUpperAtoms lower upper) (data.atomsAt lower) ∧
      data.ToyEntryFromCrossing orientation lower upper line entry ∧
      ∃ hentryD : orientation.childAtom entry ∈ data.atomsAt lower,
        ∃ last : M.AtomIn (data.toyUpperAtoms lower upper),
          Relation.ReflTransGen
            (fun a b : M.AtomIn (data.toyUpperAtoms lower upper ∪ data.atomsAt lower) =>
              ∃ bond : M.BondIn orientation (data.toyUpperAtoms lower upper ∪ data.atomsAt lower),
                bond.1 ≠ entry ∧ M.BondConnectsWithin orientation
                  (data.toyUpperAtoms lower upper ∪ data.atomsAt lower) bond a b)
            ⟨orientation.childAtom entry, Finset.mem_union_right _ hentryD⟩
            ⟨last.1, Finset.mem_union_left _ last.2⟩ := by
  let middle := data.toyMiddleAtoms lower upper
  let D := data.atomsAt lower
  let U := data.toyUpperAtoms lower upper
  have hmiddleU : middle ⊆ U := by
    intro atom hatom
    have h := (data.mem_toyMiddleAtoms _ _ _).mp hatom
    exact (data.mem_toyUpperAtoms _ _ _).mpr ⟨h.1, h.2.le⟩
  have hAeq := data.toyConnectionAtoms_eq_middle_union_lower lower upper horder
  have hconn : M.SameBondComponentWithin (middle ∪ D)
      ⟨anchor.1, Finset.mem_union_left D anchor.2⟩ ⟨finish.1, Finset.mem_union_left D finish.2⟩ :=
    RawIncidence.toy_sameBondComponent_mono hAeq.subset hconnected
  obtain ⟨walk, hwalk⟩ := ((M.bondSimpleGraph_reachable_iff _ _ _).mpr hconn).exists_isPath
  obtain ⟨entry, hp, hc, horiginPath, htail⟩ := M.toy_first_entry_of_path orientation middle D
    ((data.toyUpperAtoms_disjoint_lower lower upper).mono_left hmiddleU)
    (fun parent hp child hc => data.toyLower_not_parent_upper hdata.parentLayersMonotone lower upper hp (hmiddleU hc))
    _ _ anchor.2 walk hwalk (fun _ hconn => hseparate hconn)
  have horigin : data.ToyEntryFromCrossing orientation lower upper line entry :=
    Or.inr ⟨hp, anchor, ((M.inducedBondMultigraph orientation middle).componentOf_eq_iff _ _).mpr
      ((M.inducedBondMultigraph_sameComponent_iff orientation middle _ _).mpr horiginPath), hanchor⟩
  exact ⟨entry, (M.mem_toyCrossBonds _ _ _ _).mpr ⟨hmiddleU hp, hc⟩, horigin,
    hc, ⟨finish.1, hmiddleU finish.2⟩,
    M.toy_avoiding_walk_mono orientation (Finset.union_subset_union hmiddleU (fun _ h => h)) entry htail⟩

end
end Boltzmann.Molecule.LayerData

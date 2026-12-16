module

public import Boltzmann.Molecule.Cutting.ToyLayerEntryCycle

/-!
# Actual entry-route extraction and the paired-bond count

Definition 11.23's connection-or-cycle witness is now used to construct the
entry and continuation required by Proposition 11.24. Actual upper atom
coverage is required only for the original lines that are counted by `v*`.
The middle forest follows from zero exceptional components. No route,
paired-bond count, or desired output structure is supplied as a premise.

Deriving this explicit upper-incidence coverage from the full source family
is a separate obligation: an original root crossing may have no upper atom.
The count and its crossing-line carrier are not changed to remove that case.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LayerData

noncomputable section
attribute [local instance] Classical.propDecidable

variable {M : RawIncidence}

/-- Every actually counted crossing gives an original entry bond and an
edge-avoiding continuation. In the distinct-line case the other line is
itself counted, so the same quantified upper-incidence premise applies to
it; uncounted crossings need no upper atom. -/
theorem toy_entry_routes_of_upper_atom_coverage (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    (orientation : M.BondOrientationWellFormed)
    (lower previous upper : AtomLayer data.bounds) (horder : lower.1 < upper.1)
    (hzero : data.toyExceptionalComponents orientation (data.toyMiddleAtoms lower upper)
      (data.linesCrossingAt previous) = ∅)
    (hDforest : (M.inducedBondMultigraph orientation (data.atomsAt lower)).IsForest)
    (hcoverage : ∀ line ∈ data.toyConnectedCrossings orientation
        (data.toyConnectionAtoms lower upper) (data.linesCrossingAt previous),
      ∃ atom : M.AtomIn (data.toyUpperAtoms lower upper), M.AtomOnLine atom.1 line) :
    ∀ line ∈ data.toyConnectedCrossings orientation
        (data.toyConnectionAtoms lower upper) (data.linesCrossingAt previous),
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
  intro line hcounted
  obtain ⟨upperAtom, hupperAtom⟩ := hcoverage line hcounted
  obtain ⟨hcrossing, component, hmeets, hother | hcycle⟩ :=
    (data.mem_toyConnectedCrossings orientation _ _ _).mp hcounted
  · obtain ⟨other, hotherCrossing, hne, hotherMeets⟩ := hother
    have hotherCounted : other ∈ data.toyConnectedCrossings orientation
        (data.toyConnectionAtoms lower upper) (data.linesCrossingAt previous) :=
      (data.mem_toyConnectedCrossings orientation _ _ _).mpr
        ⟨hotherCrossing, component, hotherMeets, Or.inl ⟨line, hcrossing, hne.symm, hmeets⟩⟩
    obtain ⟨otherUpper, hotherUpper⟩ := hcoverage other hotherCounted
    obtain ⟨a, ha, haLine⟩ := hmeets
    obtain ⟨b, hb, hbLine⟩ := hotherMeets
    have hconnected : M.LinesConnectedVia (data.toyConnectionAtoms lower upper) line other :=
      ⟨a.1, b.1, a.2, b.2, haLine, hbLine,
        (M.inducedBondMultigraph_sameComponent_iff orientation _ _ _).mp
          (((M.inducedBondMultigraph orientation _).componentOf_eq_iff _ _).mp (ha.trans hb.symm))⟩
    exact data.toy_entry_route_of_connected_crossings hdata hpath orientation lower previous upper horder hzero
      line other hcrossing hotherCrossing hne.symm hconnected upperAtom otherUpper hupperAtom hotherUpper
  · exact data.toy_entry_route_of_cyclic_component hdata hpath orientation lower upper horder
      (data.forest_of_no_toyExceptionalComponents orientation _ _ hzero) hDforest
      line component hmeets hcycle upperAtom hupperAtom

/-- The literal paired-cross-bond count of Proposition 11.24 dominates
`v*`. The entry/exit routes are proved from the counted connection/cycle
witnesses and the explicit actual upper-atom coverage assumption. -/
theorem toyPairedCrossBonds_count_of_upper_atom_coverage (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    (orientation : M.BondOrientationWellFormed)
    (lower previous upper : AtomLayer data.bounds) (horder : lower.1 < upper.1)
    (hzero : data.toyExceptionalComponents orientation (data.toyMiddleAtoms lower upper)
      (data.linesCrossingAt previous) = ∅)
    (hDforest : (M.inducedBondMultigraph orientation (data.atomsAt lower)).IsForest)
    (hcoverage : ∀ line ∈ data.toyConnectedCrossings orientation
        (data.toyConnectionAtoms lower upper) (data.linesCrossingAt previous),
      ∃ atom : M.AtomIn (data.toyUpperAtoms lower upper), M.AtomOnLine atom.1 line) :
    data.toyConnectionCount orientation previous upper lower ≤
      (data.toyPairedCrossBonds orientation lower upper).card := by
  exact data.toyPairedCrossBonds_count_of_entry_routes hdata orientation lower previous upper hzero
    (data.toy_entry_routes_of_upper_atom_coverage hdata hpath orientation lower previous upper horder
      hzero hDforest hcoverage)

end
end Boltzmann.Molecule.LayerData

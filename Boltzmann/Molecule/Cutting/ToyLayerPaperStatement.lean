module

public import Boltzmann.Molecule.Cutting.ToyLayerBonds

/-!
# The literal bond-subset conclusion of Proposition 11.24

Counting all original paired cross bonds is equivalent to the existence
of a sufficiently large subset of original cross bonds in which every
bond has a different partner in that same subset, connected through the
original lower atom set. Partners need not form a disjoint matching.

This only calibrates the conclusion's statement. It supplies no lower
bound for the paired count and assumes no crossing-line route or upper
atom coverage.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LayerData

noncomputable section

variable {M : RawIncidence}

/-- The original paired count and the paper's existence of a collection of
cross bonds with partners in that same collection are equivalent, on the
same literal bond and lower-component carriers. -/
theorem toy_pairedCrossBonds_card_iff_exists_subset
    (data : LayerData M) (orientation : M.BondOrientationWellFormed)
    (lower upper : AtomLayer data.bounds) (n : ℕ) :
    n ≤ (data.toyPairedCrossBonds orientation lower upper).card ↔
      ∃ bonds : Finset M.BondEdge,
        bonds ⊆ M.toyCrossBonds orientation (data.toyUpperAtoms lower upper)
          (data.atomsAt lower) ∧
        n ≤ bonds.card ∧
        ∀ entry ∈ bonds, ∃ exit ∈ bonds, exit ≠ entry ∧
          ∃ hentryD : orientation.childAtom entry ∈ data.atomsAt lower,
            ∃ hexitD : orientation.childAtom exit ∈ data.atomsAt lower,
              M.SameBondComponentWithin (data.atomsAt lower)
                ⟨orientation.childAtom entry, hentryD⟩
                ⟨orientation.childAtom exit, hexitD⟩ := by
  classical
  constructor
  · intro hcount
    refine ⟨data.toyPairedCrossBonds orientation lower upper,
      Finset.filter_subset _ _, hcount, ?_⟩
    intro entry hentry
    obtain ⟨hentryCross, hentryD, exit, hexitCross, hne, hexitD, hsame⟩ :=
      Finset.mem_filter.mp hentry
    have hexit : exit ∈ data.toyPairedCrossBonds orientation lower upper :=
      Finset.mem_filter.mpr ⟨hexitCross, hexitD, entry, hentryCross,
        hne.symm, hentryD, hsame.symm⟩
    exact ⟨exit, hexit, hne, hentryD, hexitD, hsame⟩
  · rintro ⟨bonds, hsubset, hcount, hpartners⟩
    apply hcount.trans (Finset.card_le_card ?_)
    intro entry hentry
    obtain ⟨exit, hexit, hne, hentryD, hexitD, hsame⟩ := hpartners entry hentry
    exact Finset.mem_filter.mpr ⟨hsubset hentry, hentryD, exit,
      hsubset hexit, hne, hexitD, hsame⟩

end
end Boltzmann.Molecule.LayerData

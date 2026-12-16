module

public import Boltzmann.Molecule.Cutting.ToyLayerForest
public import Boltzmann.Molecule.Cutting.ToyBasic

/-!
# Section 11.6: extracting a distinct exit bond from an actual path

This is the first-entry/first-exit step in the last paragraph of the proof of
Proposition 11.24 (printed page 123). The input path retains each literal bond
identity and avoids the entry bond. The exit and the path connecting its
lower endpoint to the entry endpoint are constructed by path induction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section

variable {M : RawIncidence}

/-- A path in `U ∪ D` starting in `D` and ending in `U` must have a first exit
from `D`. If every path edge differs from `entry`, that exit is a distinct
literal bond. The generated connectivity remains entirely within `D`. -/
theorem toy_exit_bond_of_avoiding_walk
    (orientation : M.BondOrientationWellFormed) (U D : Finset M.Atom)
    (hdisjoint : Disjoint U D) (entry : M.BondEdge)
    (first last : M.AtomIn (U ∪ D))
    (hfirst : first.1 ∈ D) (hlast : last.1 ∈ U)
    (walk : Relation.ReflTransGen
      (fun a b : M.AtomIn (U ∪ D) =>
        ∃ bond : M.BondIn orientation (U ∪ D), bond.1 ≠ entry ∧
          M.BondConnectsWithin orientation (U ∪ D) bond a b) first last) :
    ∃ exit : M.BondIn orientation (U ∪ D), exit.1 ≠ entry ∧
      ∃ lower : M.AtomIn D, ∃ upper : M.AtomIn U,
        M.BondConnectsWithin orientation (U ∪ D) exit
          ⟨lower.1, Finset.mem_union_right U lower.2⟩
          ⟨upper.1, Finset.mem_union_left D upper.2⟩ ∧
        M.SameBondComponentWithin D ⟨first.1, hfirst⟩ lower := by
  induction walk using Relation.ReflTransGen.head_induction_on with
  | refl =>
      exact False.elim (Finset.disjoint_left.mp hdisjoint hlast hfirst)
  | @head first next step tail ih =>
      rcases step with ⟨bond, hne, hconnect⟩
      rcases Finset.mem_union.mp next.2 with hnextU | hnextD
      · refine ⟨bond, hne, ⟨first.1, hfirst⟩, ⟨next.1, hnextU⟩, hconnect, ?_⟩
        exact Relation.EqvGen.refl _
      · obtain ⟨exit, hexit, lower, upper, hcross, hsame⟩ := ih hnextD
        refine ⟨exit, hexit, lower, upper, hcross, ?_⟩
        have hadj : M.BondAdjacent first.1 next.1 :=
          (M.bondAdjacent_iff_exists_bondIn_connects orientation (U ∪ D) first next).mpr
            ⟨bond, hconnect⟩
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hadj) hsame

/-- First-entry/first-exit produces a partner for an actual oriented upper to
lower bond. The direction hypothesis is the existing layer ordering; no
bond equality is inferred from cardinalities. -/
theorem toy_paired_bond_of_avoiding_walk
    (orientation : M.BondOrientationWellFormed) (U D : Finset M.Atom)
    (hdisjoint : Disjoint U D)
    (hdirection : ∀ parent ∈ D, ∀ child ∈ U, ¬ M.Parent parent child)
    (entry : M.BondEdge)
    (_hentryU : orientation.parentAtom entry ∈ U)
    (hentryD : orientation.childAtom entry ∈ D)
    (last : M.AtomIn U)
    (walk : Relation.ReflTransGen
      (fun a b : M.AtomIn (U ∪ D) =>
        ∃ bond : M.BondIn orientation (U ∪ D), bond.1 ≠ entry ∧
          M.BondConnectsWithin orientation (U ∪ D) bond a b)
      ⟨orientation.childAtom entry, Finset.mem_union_right U hentryD⟩
      ⟨last.1, Finset.mem_union_left D last.2⟩) :
    ∃ exit : M.BondEdge, exit ≠ entry ∧
      orientation.parentAtom exit ∈ U ∧
      ∃ hexitD : orientation.childAtom exit ∈ D,
        M.SameBondComponentWithin D
          ⟨orientation.childAtom entry, hentryD⟩
          ⟨orientation.childAtom exit, hexitD⟩ := by
  obtain ⟨exit, hne, lower, upper, hconnect, hsame⟩ :=
    M.toy_exit_bond_of_avoiding_walk orientation U D hdisjoint entry
      ⟨orientation.childAtom entry, Finset.mem_union_right U hentryD⟩
      ⟨last.1, Finset.mem_union_left D last.2⟩ hentryD last.2 walk
  rcases hconnect with hforward | hbackward
  · have hparent := orientation.parentVia_endpoints exit.1
    have hparentD : orientation.parentAtom exit.1 ∈ D := hforward.1 ▸ lower.2
    have hchildU : orientation.childAtom exit.1 ∈ U := hforward.2 ▸ upper.2
    exact False.elim (hdirection _ hparentD _ hchildU ⟨exit.1.1, hparent⟩)
  · refine ⟨exit.1, hne, hbackward.1 ▸ upper.2, hbackward.2 ▸ lower.2, ?_⟩
    have heq : (⟨orientation.childAtom exit.1, hbackward.2 ▸ lower.2⟩ : M.AtomIn D) = lower :=
      Subtype.ext hbackward.2
    simpa only [heq] using hsame

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.LayerData

noncomputable section

variable {M : RawIncidence}

/-- The incidence/path relation between an original crossing line and a
candidate entry bond. The crossing either owns the entry bond itself, or
meets its upper endpoint's actual middle component. -/
def ToyEntryFromCrossing (data : LayerData M)
    (orientation : M.BondOrientationWellFormed)
    (lower upper : AtomLayer data.bounds) (line : M.Line) (entry : M.BondEdge) : Prop :=
  line = M.lineOfEdge entry.1 ∨
    ∃ hparent : orientation.parentAtom entry ∈ data.toyMiddleAtoms lower upper,
      data.LineMeetsToyComponent orientation (data.toyMiddleAtoms lower upper)
        ((M.inducedBondMultigraph orientation (data.toyMiddleAtoms lower upper)).componentOf
          ⟨orientation.parentAtom entry, hparent⟩) line

/-- Under zero exceptions one entry bond can originate from at most one of
the original crossing-line identities. This is a carrier-level uniqueness
proof, not a consequence of an equality of counts. -/
theorem toyEntryFromCrossing_unique (data : LayerData M)
    (orientation : M.BondOrientationWellFormed)
    (lower previous upper : AtomLayer data.bounds)
    (hzero : data.toyExceptionalComponents orientation (data.toyMiddleAtoms lower upper)
      (data.linesCrossingAt previous) = ∅)
    {first second : M.Line} {entry : M.BondEdge}
    (hfirst : first ∈ data.linesCrossingAt previous)
    (hsecond : second ∈ data.linesCrossingAt previous)
    (hfirstEntry : data.ToyEntryFromCrossing orientation lower upper first entry)
    (hsecondEntry : data.ToyEntryFromCrossing orientation lower upper second entry) :
    first = second := by
  have hparentLine := (M.parentVia_atomsOnLine (orientation.parentVia_endpoints entry)).1
  rcases hfirstEntry with hfirstOwn | ⟨hfparent, hfirstMeet⟩
  · rcases hsecondEntry with hsecondOwn | ⟨hsparent, hsecondMeet⟩
    · exact hfirstOwn.trans hsecondOwn.symm
    · apply data.crossing_unique_of_no_toyExceptionalComponents orientation _ _ hzero
        hfirst hsecond
      · exact ⟨⟨orientation.parentAtom entry, hsparent⟩, rfl, hfirstOwn ▸ hparentLine⟩
      · exact hsecondMeet
  · rcases hsecondEntry with hsecondOwn | ⟨hsparent, hsecondMeet⟩
    · apply data.crossing_unique_of_no_toyExceptionalComponents orientation _ _ hzero
        hfirst hsecond hfirstMeet
      exact ⟨⟨orientation.parentAtom entry, hfparent⟩, rfl, hsecondOwn ▸ hparentLine⟩
    · exact data.crossing_unique_of_no_toyExceptionalComponents orientation _ _ hzero
        hfirst hsecond hfirstMeet hsecondMeet

/-- Actual upper/lower bonds that have a distinct partner connected through
`MD`. The original `toyCrossBonds` carrier is filtered, never reconstructed. -/
def toyPairedCrossBonds (data : LayerData M)
    (orientation : M.BondOrientationWellFormed)
    (lower upper : AtomLayer data.bounds) : Finset M.BondEdge := by
  classical
  exact (M.toyCrossBonds orientation (data.toyUpperAtoms lower upper) (data.atomsAt lower)).filter
    fun entry => ∃ hentryD : orientation.childAtom entry ∈ data.atomsAt lower,
      ∃ exit ∈ M.toyCrossBonds orientation (data.toyUpperAtoms lower upper) (data.atomsAt lower),
        exit ≠ entry ∧ ∃ hexitD : orientation.childAtom exit ∈ data.atomsAt lower,
          M.SameBondComponentWithin (data.atomsAt lower)
            ⟨orientation.childAtom entry, hentryD⟩ ⟨orientation.childAtom exit, hexitD⟩

/-- Conditional first-entry/first-exit count for Proposition 11.24. The
remaining input is an actual entry and edge-avoiding continuation path for
each line counted by `v*`. This precisely exposes the still-required route
extraction from its connection/cycle predicate; it is not claimed here as an
unconditional consequence of Definition 11.23. Once such paths are available,
the distinct partner and the injection are proved, retaining actual carriers. -/
theorem toyPairedCrossBonds_count_of_entry_routes (data : LayerData M)
    (hdata : data.WellFormed) (orientation : M.BondOrientationWellFormed)
    (lower previous upper : AtomLayer data.bounds)
    (hzero : data.toyExceptionalComponents orientation (data.toyMiddleAtoms lower upper)
      (data.linesCrossingAt previous) = ∅)
    (hroutes : ∀ line ∈ data.toyConnectedCrossings orientation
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
              ⟨last.1, Finset.mem_union_left _ last.2⟩) :
    data.toyConnectionCount orientation previous upper lower ≤
      (data.toyPairedCrossBonds orientation lower upper).card := by
  classical
  let counted := data.toyConnectedCrossings orientation
    (data.toyConnectionAtoms lower upper) (data.linesCrossingAt previous)
  let chosen : ↥counted → M.BondEdge := fun line => Classical.choose (hroutes line.1 line.2)
  have chosen_mem (line : ↥counted) : chosen line ∈ data.toyPairedCrossBonds orientation lower upper := by
    obtain ⟨hentry, _horigin, hentryD, last, walk⟩ := Classical.choose_spec (hroutes line.1 line.2)
    have hentryEnds := (M.mem_toyCrossBonds orientation _ _ _).mp hentry
    obtain ⟨exit, hne, hexitU, hexitD, hsame⟩ := M.toy_paired_bond_of_avoiding_walk orientation
      (data.toyUpperAtoms lower upper) (data.atomsAt lower)
      (data.toyUpperAtoms_disjoint_lower lower upper)
      (fun parent hp child hc => data.toyLower_not_parent_upper hdata.parentLayersMonotone
        lower upper hp hc)
      (chosen line) hentryEnds.1 hentryD last walk
    exact Finset.mem_filter.mpr ⟨hentry, hentryD, exit,
      (M.mem_toyCrossBonds orientation _ _ _).mpr ⟨hexitU, hexitD⟩,
      hne, hexitD, hsame⟩
  let injection : ↥counted → ↥(data.toyPairedCrossBonds orientation lower upper) :=
    fun line => ⟨chosen line, chosen_mem line⟩
  have hinj : Function.Injective injection := by
    intro first second heq
    have hchosen : chosen first = chosen second := congrArg Subtype.val heq
    have hfirstCounted := (data.mem_toyConnectedCrossings orientation _ _ _).mp first.2
    have hsecondCounted := (data.mem_toyConnectedCrossings orientation _ _ _).mp second.2
    have hfirstOrigin : data.ToyEntryFromCrossing orientation lower upper first.1 (chosen first) :=
      (Classical.choose_spec (hroutes first.1 first.2)).2.1
    have hsecondOrigin : data.ToyEntryFromCrossing orientation lower upper second.1 (chosen second) :=
      (Classical.choose_spec (hroutes second.1 second.2)).2.1
    rw [← hchosen] at hsecondOrigin
    apply Subtype.ext
    exact data.toyEntryFromCrossing_unique orientation lower previous upper hzero
      hfirstCounted.1 hsecondCounted.1 hfirstOrigin hsecondOrigin
  change counted.card ≤ _
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective injection hinj

end
end Boltzmann.Molecule.LayerData

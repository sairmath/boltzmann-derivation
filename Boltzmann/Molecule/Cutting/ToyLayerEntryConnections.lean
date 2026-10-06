module

public import Boltzmann.Molecule.Cutting.ToyLayerEntryBoundary

/-!
# Entry routes from an actual connection to another crossing line

The source's connection witness supplies a path in `M_[D:U)`. Absence of
exceptional middle components forces a first entry into `MD`. The other
crossing line's actual upper atom supplies an edge-avoiding continuation.
Upper atom incidence remains an explicit input; occurrence across a layer
boundary alone is not used as a substitute.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LayerData

noncomputable section
attribute [local instance] Classical.propDecidable

variable {M : RawIncidence}

/-- An entry associated to one crossing cannot be owned by a distinct
crossing: ownership would give a second instance of the existing entry
relation, contradicting its proved uniqueness. -/
theorem toyEntryFromCrossing_owner_ne (data : LayerData M)
    (orientation : M.BondOrientationWellFormed)
    (lower previous upper : AtomLayer data.bounds)
    (hzero : data.toyExceptionalComponents orientation (data.toyMiddleAtoms lower upper)
      (data.linesCrossingAt previous) = ∅)
    (first second : M.Line) (hfirst : first ∈ data.linesCrossingAt previous)
    (hsecond : second ∈ data.linesCrossingAt previous) (hne : first ≠ second)
    (entry : M.BondEdge) (horigin : data.ToyEntryFromCrossing orientation lower upper first entry) :
    M.lineOfEdge entry.1 ≠ second := by
  intro heq
  exact hne (data.toyEntryFromCrossing_unique orientation lower previous upper hzero
    hfirst hsecond horigin (Or.inl heq.symm))

/-- The other crossing line reaches its actual upper atom using only its
own original bonds, hence avoiding an entry associated to the first line. -/
theorem toy_other_crossing_continuation (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    (orientation : M.BondOrientationWellFormed)
    (lower previous upper : AtomLayer data.bounds) (horder : lower.1 ≤ upper.1)
    (hzero : data.toyExceptionalComponents orientation (data.toyMiddleAtoms lower upper)
      (data.linesCrossingAt previous) = ∅)
    (first second : M.Line) (hfirst : first ∈ data.linesCrossingAt previous)
    (hsecond : second ∈ data.linesCrossingAt previous) (hne : first ≠ second)
    (entry : M.BondEdge) (horigin : data.ToyEntryFromCrossing orientation lower upper first entry)
    (start : M.AtomIn (data.toyUpperAtoms lower upper ∪ data.atomsAt lower))
    (finish : M.AtomIn (data.toyUpperAtoms lower upper))
    (hstart : M.AtomOnLine start.1 second) (hfinish : M.AtomOnLine finish.1 second) :
    Relation.ReflTransGen
      (fun a b : M.AtomIn (data.toyUpperAtoms lower upper ∪ data.atomsAt lower) =>
        ∃ bond : M.BondIn orientation (data.toyUpperAtoms lower upper ∪ data.atomsAt lower),
          bond.1 ≠ entry ∧ M.BondConnectsWithin orientation
            (data.toyUpperAtoms lower upper ∪ data.atomsAt lower) bond a b)
      start ⟨finish.1, Finset.mem_union_left _ finish.2⟩ := by
  let A := data.toyUpperAtoms lower upper ∪ data.atomsAt lower
  let kept : Finset (M.BondIn orientation A) := Finset.univ.filter fun bond => bond.1 ≠ entry
  apply M.toy_avoiding_walk_of_kept_connected orientation A entry kept
    (fun edge hmem => (Finset.mem_filter.mp hmem).2)
  apply data.toy_sameLine_kept_connected_of_layer_convex hdata hpath orientation A ?_
    second kept ?_ start _ hstart hfinish
  · intro a b c ha hb hlo hhi
    have hcarrier := data.toySelectedAtoms_eq_upper_union_lower lower upper horder
    dsimp only [A] at ha hb
    change c ∈ data.toyUpperAtoms lower upper ∪ data.atomsAt lower
    rw [← hcarrier] at ha hb ⊢
    have hla := (data.mem_toySelectedAtoms _ _ _).mp ha
    have hlb := (data.mem_toySelectedAtoms _ _ _).mp hb
    exact (data.mem_toySelectedAtoms _ _ _).mpr ⟨hla.1.trans hlo, hhi.trans hlb.2⟩
  · intro bond howner
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro heq
    exact data.toyEntryFromCrossing_owner_ne orientation lower previous upper hzero
      first second hfirst hsecond hne entry horigin (by simpa only [heq] using howner)

/-- An actual connection to a distinct crossing line yields the complete
first-entry/avoiding-continuation input of Proposition 11.24. The two actual
upper atom witnesses are the explicit structural coverage premise. -/
theorem toy_entry_route_of_connected_crossings (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    (orientation : M.BondOrientationWellFormed)
    (lower previous upper : AtomLayer data.bounds) (horder : lower.1 < upper.1)
    (hzero : data.toyExceptionalComponents orientation (data.toyMiddleAtoms lower upper)
      (data.linesCrossingAt previous) = ∅)
    (first second : M.Line) (hfirst : first ∈ data.linesCrossingAt previous)
    (hsecond : second ∈ data.linesCrossingAt previous) (hne : first ≠ second)
    (hconnected : M.LinesConnectedVia (data.toyConnectionAtoms lower upper) first second)
    (firstUpper secondUpper : M.AtomIn (data.toyUpperAtoms lower upper))
    (hfirstUpper : M.AtomOnLine firstUpper.1 first) (hsecondUpper : M.AtomOnLine secondUpper.1 second) :
    ∃ entry : M.BondEdge,
      entry ∈ M.toyCrossBonds orientation (data.toyUpperAtoms lower upper) (data.atomsAt lower) ∧
      data.ToyEntryFromCrossing orientation lower upper first entry ∧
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
  let A := data.toyConnectionAtoms lower upper
  let W := U ∪ D
  have hmiddleU : middle ⊆ U := by
    intro atom hatom
    have h := (data.mem_toyMiddleAtoms _ _ _).mp hatom
    exact (data.mem_toyUpperAtoms _ _ _).mpr ⟨h.1, h.2.le⟩
  have hAeq : A = middle ∪ D :=
    data.toyConnectionAtoms_eq_middle_union_lower lower upper horder
  have hAW : A ⊆ W := by
    rw [hAeq]
    exact Finset.union_subset_union hmiddleU (fun _ h => h)
  have hmiddleA : middle ⊆ A := by rw [hAeq]; exact Finset.subset_union_left
  have hDA : D ⊆ A := by rw [hAeq]; exact Finset.subset_union_right
  obtain ⟨a, b, ha, hb, haLine, hbLine, hab⟩ := hconnected
  change a ∈ A at ha
  change b ∈ A at hb
  have hfinish (entry : M.BondEdge) (horigin : data.ToyEntryFromCrossing orientation lower upper first entry) :=
    data.toy_other_crossing_continuation hdata hpath orientation lower previous upper horder.le hzero
      first second hfirst hsecond hne entry horigin ⟨b, hAW hb⟩ secondUpper hbLine hsecondUpper
  by_cases hmiddleFirst : ∃ atom : M.AtomIn middle, M.AtomOnLine atom.1 first
  · obtain ⟨anchor, hanchor⟩ := hmiddleFirst
    have hanchorA : M.SameBondComponentWithin A ⟨anchor.1, hmiddleA anchor.2⟩ ⟨a, ha⟩ :=
      data.toyConnection_sameLine_connected hdata hpath lower upper first _ _ hanchor haLine
    have hpathA := Relation.EqvGen.trans _ _ _ hanchorA hab
    have hconn : M.SameBondComponentWithin (middle ∪ D)
        ⟨anchor.1, Finset.mem_union_left D anchor.2⟩ ⟨b, hAeq ▸ hb⟩ := by
      exact RawIncidence.toy_sameBondComponent_mono hAeq.subset hpathA
    obtain ⟨walk, hwalk⟩ := ((M.bondSimpleGraph_reachable_iff _ _ _).mpr hconn).exists_isPath
    have hsep : ∀ hbm : b ∈ middle,
        ¬ M.SameBondComponentWithin middle anchor ⟨b, hbm⟩ := by
      intro hbm hsame
      apply hne
      apply data.crossing_unique_of_no_toyExceptionalComponents orientation _ _ hzero hfirst hsecond
        (component := (M.inducedBondMultigraph orientation middle).componentOf anchor)
      · exact ⟨anchor, rfl, hanchor⟩
      · exact ⟨⟨b, hbm⟩, ((M.inducedBondMultigraph orientation middle).componentOf_eq_iff _ _).mpr
          ((M.inducedBondMultigraph_sameComponent_iff orientation middle _ _).mpr
            (Relation.EqvGen.symm _ _ hsame)), hbLine⟩
    obtain ⟨entry, hp, hc, horiginPath, htail⟩ := M.toy_first_entry_of_path orientation middle D
      ((data.toyUpperAtoms_disjoint_lower lower upper).mono_left hmiddleU)
      (fun parent hp child hc => data.toyLower_not_parent_upper hdata.parentLayersMonotone lower upper hp (hmiddleU hc))
      _ _ anchor.2 walk hwalk hsep
    have horigin : data.ToyEntryFromCrossing orientation lower upper first entry :=
      Or.inr ⟨hp, anchor, ((M.inducedBondMultigraph orientation middle).componentOf_eq_iff _ _).mpr
        ((M.inducedBondMultigraph_sameComponent_iff orientation middle _ _).mpr horiginPath), hanchor⟩
    refine ⟨entry, (M.mem_toyCrossBonds _ _ _ _).mpr ⟨hmiddleU hp, hc⟩, horigin,
      hc, secondUpper, ?_⟩
    have htailW := M.toy_avoiding_walk_mono orientation
      (Finset.union_subset_union hmiddleU (fun _ h => h)) entry htail
    exact htailW.trans (hfinish entry horigin)
  · have hnoMiddle : ∀ atom ∈ middle, ¬ M.AtomOnLine atom first := by
      intro atom hatom hline
      exact hmiddleFirst ⟨⟨atom, hatom⟩, hline⟩
    have haD : a ∈ D := by
      rcases Finset.mem_union.mp (hAeq ▸ ha) with ham | had
      · exact False.elim (hnoMiddle a ham haLine)
      · exact had
    obtain ⟨entry, howner, hpLayer, hcLayer⟩ :=
      data.toy_direct_top_lower_bond_of_no_middle_atoms hdata hpath orientation lower upper horder first
        hnoMiddle ⟨a, haD⟩ haLine firstUpper hfirstUpper
    have hpU : orientation.parentAtom entry ∈ U :=
      (data.mem_toyUpperAtoms _ _ _).mpr (by rw [hpLayer]; exact ⟨horder, le_rfl⟩)
    have hcD : orientation.childAtom entry ∈ D := (data.mem_atomsAt _ _).mpr hcLayer
    have hentryNotA : entry ∉ M.bondsWithin orientation A := by
      intro hmem
      have hlt := ((data.mem_toyConnectionAtoms _ _ _).mp ((M.mem_bondsWithin _ _ _).mp hmem).1).2
      rw [hpLayer] at hlt
      exact (lt_irrefl _) hlt
    have hchildLine : M.AtomOnLine (orientation.childAtom entry) first :=
      howner ▸ (M.parentVia_atomsOnLine (orientation.parentVia_endpoints entry)).2
    have hchildA := data.toyConnection_sameLine_connected hdata hpath lower upper first
      ⟨orientation.childAtom entry, hDA hcD⟩ ⟨a, ha⟩ hchildLine haLine
    have havoids := M.toy_avoiding_walk_of_noninternal orientation A entry hentryNotA
      (Relation.EqvGen.trans _ _ _ hchildA hab)
    have horigin : data.ToyEntryFromCrossing orientation lower upper first entry := Or.inl howner.symm
    exact ⟨entry, (M.mem_toyCrossBonds _ _ _ _).mpr ⟨hpU, hcD⟩, horigin,
      hcD, secondUpper, (M.toy_avoiding_walk_mono orientation hAW entry havoids).trans (hfinish entry horigin)⟩

end
end Boltzmann.Molecule.LayerData

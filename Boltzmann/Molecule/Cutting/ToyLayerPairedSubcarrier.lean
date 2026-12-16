module

public import Boltzmann.Molecule.Cutting.ToyLayerEntryComplete

/-!
# Actual paired entries for an auxiliary upper-bearing line subset

The input `G` is a subset of the original crossing lines at `previous`.
Only its lines with a connection or cycle in the original connection slab
are embedded into actual paired cross bonds. Both entry ownership and its
uniqueness retain the original crossing carrier and zero-exception premise.

This auxiliary construction does not change `toyConnectionCount`, the
selected layers, or the original `rho''` of Definition 11.23. It is not an
unconditional proof of the exact final bound in Proposition 11.24.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LayerData

noncomputable section
attribute [local instance] Classical.propDecidable

variable {M : RawIncidence}

/-- A connection or cycle for a line of the auxiliary upper-bearing subset
produces an actual paired entry with its original line-incidence witness. -/
theorem toy_paired_entry_of_upper_subcarrier (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    (orientation : M.BondOrientationWellFormed)
    (lower previous upper : AtomLayer data.bounds) (horder : lower.1 < upper.1)
    (hzero : data.toyExceptionalComponents orientation (data.toyMiddleAtoms lower upper)
      (data.linesCrossingAt previous) = ∅)
    (hDforest : (M.inducedBondMultigraph orientation (data.atomsAt lower)).IsForest)
    (G : Finset M.Line) (hG : G ⊆ data.linesCrossingAt previous)
    (hcoverage : ∀ line ∈ G,
      ∃ atom : M.AtomIn (data.toyUpperAtoms lower upper), M.AtomOnLine atom.1 line)
    (line : M.Line)
    (hline : line ∈ data.toyConnectedCrossings orientation
      (data.toyConnectionAtoms lower upper) G) :
    ∃ entry : ↥(data.toyPairedCrossBonds orientation lower upper),
      data.ToyEntryFromCrossing orientation lower upper line entry.1 := by
  obtain ⟨hlineG, component, hmeets, hconnection⟩ :=
    (data.mem_toyConnectedCrossings orientation _ _ _).mp hline
  obtain ⟨upperAtom, hupperAtom⟩ := hcoverage line hlineG
  have hroute : ∃ entry : M.BondEdge,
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
    rcases hconnection with hother | hcycle
    · obtain ⟨other, hotherG, hne, hotherMeets⟩ := hother
      obtain ⟨otherUpper, hotherUpper⟩ := hcoverage other hotherG
      obtain ⟨a, ha, haLine⟩ := hmeets
      obtain ⟨b, hb, hbLine⟩ := hotherMeets
      have hconnected : M.LinesConnectedVia (data.toyConnectionAtoms lower upper) line other :=
        ⟨a.1, b.1, a.2, b.2, haLine, hbLine,
          (M.inducedBondMultigraph_sameComponent_iff orientation _ _ _).mp
            (((M.inducedBondMultigraph orientation _).componentOf_eq_iff _ _).mp
              (ha.trans hb.symm))⟩
      exact data.toy_entry_route_of_connected_crossings hdata hpath orientation
        lower previous upper horder hzero line other (hG hlineG) (hG hotherG)
        hne.symm hconnected upperAtom otherUpper hupperAtom hotherUpper
    · exact data.toy_entry_route_of_cyclic_component hdata hpath orientation lower upper horder
        (data.forest_of_no_toyExceptionalComponents orientation _ _ hzero) hDforest
        line component hmeets hcycle upperAtom hupperAtom
  obtain ⟨entry, hentry, horigin, hentryD, last, walk⟩ := hroute
  have hentryEnds := (M.mem_toyCrossBonds orientation _ _ _).mp hentry
  obtain ⟨exit, hne, hexitU, hexitD, hsame⟩ := M.toy_paired_bond_of_avoiding_walk orientation
    (data.toyUpperAtoms lower upper) (data.atomsAt lower)
    (data.toyUpperAtoms_disjoint_lower lower upper)
    (fun parent hp child hc => data.toyLower_not_parent_upper hdata.parentLayersMonotone
      lower upper hp hc)
    entry hentryEnds.1 hentryD last walk
  refine ⟨⟨entry, ?_⟩, horigin⟩
  exact Finset.mem_filter.mpr ⟨hentry, hentryD, exit,
    (M.mem_toyCrossBonds orientation _ _ _).mpr ⟨hexitU, hexitD⟩,
    hne, hexitD, hsame⟩

/-- Select the actual paired entry constructed from one auxiliary counted
line. Its endpoint and original line identities remain unchanged. -/
def toyPairedSubcarrierEntry (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    (orientation : M.BondOrientationWellFormed)
    (lower previous upper : AtomLayer data.bounds) (horder : lower.1 < upper.1)
    (hzero : data.toyExceptionalComponents orientation (data.toyMiddleAtoms lower upper)
      (data.linesCrossingAt previous) = ∅)
    (hDforest : (M.inducedBondMultigraph orientation (data.atomsAt lower)).IsForest)
    (G : Finset M.Line) (hG : G ⊆ data.linesCrossingAt previous)
    (hcoverage : ∀ line ∈ G,
      ∃ atom : M.AtomIn (data.toyUpperAtoms lower upper), M.AtomOnLine atom.1 line)
    (line : ↥(data.toyConnectedCrossings orientation (data.toyConnectionAtoms lower upper) G)) :
    ↥(data.toyPairedCrossBonds orientation lower upper) :=
  Classical.choose (data.toy_paired_entry_of_upper_subcarrier hdata hpath orientation
    lower previous upper horder hzero hDforest G hG hcoverage line.1 line.2)

/-- The chosen entry has the original counted line as its actual owner or
as the line meeting its upper endpoint's middle component. -/
theorem toyPairedSubcarrierEntry_origin (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    (orientation : M.BondOrientationWellFormed)
    (lower previous upper : AtomLayer data.bounds) (horder : lower.1 < upper.1)
    (hzero : data.toyExceptionalComponents orientation (data.toyMiddleAtoms lower upper)
      (data.linesCrossingAt previous) = ∅)
    (hDforest : (M.inducedBondMultigraph orientation (data.atomsAt lower)).IsForest)
    (G : Finset M.Line) (hG : G ⊆ data.linesCrossingAt previous)
    (hcoverage : ∀ line ∈ G,
      ∃ atom : M.AtomIn (data.toyUpperAtoms lower upper), M.AtomOnLine atom.1 line)
    (line : ↥(data.toyConnectedCrossings orientation (data.toyConnectionAtoms lower upper) G)) :
    data.ToyEntryFromCrossing orientation lower upper line.1
      (data.toyPairedSubcarrierEntry hdata hpath orientation
        lower previous upper horder hzero hDforest G hG hcoverage line).1 :=
  Classical.choose_spec (data.toy_paired_entry_of_upper_subcarrier hdata hpath orientation
    lower previous upper horder hzero hDforest G hG hcoverage line.1 line.2)

/-- The actual paired entries embed the auxiliary connected-line subtype.
Injectivity follows from original entry ownership under the original
zero-exception premise, before taking any cardinality. -/
def toyPairedSubcarrierEmbedding (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    (orientation : M.BondOrientationWellFormed)
    (lower previous upper : AtomLayer data.bounds) (horder : lower.1 < upper.1)
    (hzero : data.toyExceptionalComponents orientation (data.toyMiddleAtoms lower upper)
      (data.linesCrossingAt previous) = ∅)
    (hDforest : (M.inducedBondMultigraph orientation (data.atomsAt lower)).IsForest)
    (G : Finset M.Line) (hG : G ⊆ data.linesCrossingAt previous)
    (hcoverage : ∀ line ∈ G,
      ∃ atom : M.AtomIn (data.toyUpperAtoms lower upper), M.AtomOnLine atom.1 line) :
    ↥(data.toyConnectedCrossings orientation (data.toyConnectionAtoms lower upper) G) ↪
      ↥(data.toyPairedCrossBonds orientation lower upper) where
  toFun := data.toyPairedSubcarrierEntry hdata hpath orientation
    lower previous upper horder hzero hDforest G hG hcoverage
  inj' := by
    intro first second heq
    have hfirstOrigin := data.toyPairedSubcarrierEntry_origin hdata hpath orientation
      lower previous upper horder hzero hDforest G hG hcoverage first
    have hsecondOrigin := data.toyPairedSubcarrierEntry_origin hdata hpath orientation
      lower previous upper horder hzero hDforest G hG hcoverage second
    rw [← heq] at hsecondOrigin
    apply Subtype.ext
    exact data.toyEntryFromCrossing_unique orientation lower previous upper hzero
      (hG ((data.mem_toyConnectedCrossings orientation _ _ _).mp first.2).1)
      (hG ((data.mem_toyConnectedCrossings orientation _ _ _).mp second.2).1)
      hfirstOrigin hsecondOrigin

/-- Evaluating the embedding preserves the actual original line-to-entry
incidence relation used to establish its injectivity. -/
theorem toyPairedSubcarrierEmbedding_origin (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    (orientation : M.BondOrientationWellFormed)
    (lower previous upper : AtomLayer data.bounds) (horder : lower.1 < upper.1)
    (hzero : data.toyExceptionalComponents orientation (data.toyMiddleAtoms lower upper)
      (data.linesCrossingAt previous) = ∅)
    (hDforest : (M.inducedBondMultigraph orientation (data.atomsAt lower)).IsForest)
    (G : Finset M.Line) (hG : G ⊆ data.linesCrossingAt previous)
    (hcoverage : ∀ line ∈ G,
      ∃ atom : M.AtomIn (data.toyUpperAtoms lower upper), M.AtomOnLine atom.1 line)
    (line : ↥(data.toyConnectedCrossings orientation (data.toyConnectionAtoms lower upper) G)) :
    data.ToyEntryFromCrossing orientation lower upper line.1
      (data.toyPairedSubcarrierEmbedding hdata hpath orientation
        lower previous upper horder hzero hDforest G hG hcoverage line).1 :=
  data.toyPairedSubcarrierEntry_origin hdata hpath orientation
    lower previous upper horder hzero hDforest G hG hcoverage line

/-- The cardinal inequality is a consequence of the actual embedding. Its
left side is the auxiliary subset count, not a redefinition of `rho''`. -/
theorem toyConnectedCrossings_card_le_paired_of_upper_subcarrier (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    (orientation : M.BondOrientationWellFormed)
    (lower previous upper : AtomLayer data.bounds) (horder : lower.1 < upper.1)
    (hzero : data.toyExceptionalComponents orientation (data.toyMiddleAtoms lower upper)
      (data.linesCrossingAt previous) = ∅)
    (hDforest : (M.inducedBondMultigraph orientation (data.atomsAt lower)).IsForest)
    (G : Finset M.Line) (hG : G ⊆ data.linesCrossingAt previous)
    (hcoverage : ∀ line ∈ G,
      ∃ atom : M.AtomIn (data.toyUpperAtoms lower upper), M.AtomOnLine atom.1 line) :
    (data.toyConnectedCrossings orientation (data.toyConnectionAtoms lower upper) G).card ≤
      (data.toyPairedCrossBonds orientation lower upper).card := by
  let embedding := data.toyPairedSubcarrierEmbedding hdata hpath orientation
    lower previous upper horder hzero hDforest G hG hcoverage
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective embedding embedding.injective

end
end Boltzmann.Molecule.LayerData

module

public import Boltzmann.Molecule.Cutting.Prop123Count
public import Boltzmann.Molecule.Section10.InitialGainConnectionAlternative
public import Boltzmann.Estimates.ActualOriginalLinkEndpoints
public import Boltzmann.Molecule.AssociatedIntegralNaturality

/-!
# Proposition 12.3, large root: Proposition 10.4(9) at the top with initial gains

Locked source: arXiv:2408.07818v3, Part 2 of the proof of Proposition 12.3
(printed pages 130–131):

> "by Proposition 10.4 (9), each particle line `p` in `H` either (i) belongs
> to the `X` particle lines listed above, or (ii) is not connected to other
> particle lines in `H` but is connected to a cycle, or (iii) does not belong
> to (i) or (ii) but forms an initial link."

Proposition 10.4(9) (printed page 97) at `ℓ′ = ℓ`, with `M_{[1:ℓ]} = M` and
`r(M_ℓ) = H`. The author's initial-gain correction
(`tmp/C1729_AUTHOR_INITIAL_GAIN_CORRECTION.md`, items 1 and 5) extends the
bottom support of Definition 3.20(1d) and Proposition 10.4(8): an `H₀` bottom
end either is involved in an initial link or belongs to the selected initial
gain set. Alternative (iii) accordingly reads "is supported by a link or by a
gain".

`LargeRootNineTop` is that corrected top-layer alternative, stated with the
whole-molecule components used by `Prop123Count`. It is derived here for
every actual corrected regular source (`ExactIsFRepresentative`) from the
existing closed-prefix theorem `exactF_closedPrefix_initialSupport_alternative`;
no new premise is used. For `F^err` it is not claimed: by Proposition 10.4 the
error class satisfies (9) only for `ℓ′ ≤ ℓ − 1`.

The loop-freeness of the initial links (Definition 3.20(1c), used in the
proof of Proposition 12.3 through "each particle line is involved in at most
2 initial links") is derived from the bottom initial-link forest.

Nonclaims: Proposition 10.4(8) (`AtMostTwoLinksPerEnd`) is not derived here;
it holds for the replacement links of Proposition 10.1 (Remark 10.2, printed
page 96), not for an arbitrary forest. Nothing about Proposition 9.7 or the
large-root producer is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

variable (data : MoleculeData)

attribute [local instance] Classical.propDecidable

/-! ## The corrected alternative (iii) -/

/-- Alternative (iii) through a link: the line itself, or a line connected to
it via `M`, has its bottom end involved in an initial link. -/
def LargeRootLinkSupported (hpath : data.incidence.LinePathWellFormed)
    (p : data.incidence.Line) : Prop :=
  ∃ p' : data.incidence.Line,
    (p' = p ∨ ∃ W : data.incidence.BondComponent Finset.univ,
      data.LineMeetsUnivComponent W p ∧ data.LineMeetsUnivComponent W p') ∧
    ∃ L : data.incidence.Link, hpath.lineEnds.bottomEndOf p' ∈ data.links.linkEnds L

/-- Alternative (iii) through a selected initial gain: the line itself, or a
line connected to it via `M`, has its bottom end in the selected gain set. -/
def LargeRootGainSupported (gain : InitialGainSet data)
    (hpath : data.incidence.LinePathWellFormed) (p : data.incidence.Line) : Prop :=
  ∃ p' : data.incidence.Line,
    (p' = p ∨ ∃ W : data.incidence.BondComponent Finset.univ,
      data.LineMeetsUnivComponent W p ∧ data.LineMeetsUnivComponent W p') ∧
    hpath.lineEnds.bottomEndOf p' ∈ gain.ends

/-- **Proposition 10.4(9) at the top layer, author-corrected.** Each root
particle line is connected to another root particle line via `M`, or is
connected to a cycle within `M`, or is supported by an initial link or by a
selected initial gain within `M`. -/
def LargeRootNineTop (gain : InitialGainSet data)
    (hpath : data.incidence.LinePathWellFormed) : Prop :=
  ∀ p ∈ data.rootLines,
    data.ConnectedToAnotherRoot p ∨
    (∃ W : data.incidence.BondComponent Finset.univ,
      data.LineMeetsUnivComponent W p ∧ data.Cyclic hpath W) ∨
    data.LargeRootLinkSupported hpath p ∨ data.LargeRootGainSupported gain hpath p

/-! ## Initial links have two distinct ends -/

/-- **Definition 3.20(1c).** The bottom initial-link forest has no loop, so no
initial link joins a bottom end to itself. -/
theorem largeRoot_linksLoopless_of_forest (wf : data.WellFormed)
    (forest : data.BottomInitialLinkGraphIsForest wf) : data.LinksLoopless := by
  intro L hdiag
  obtain ⟨first, second, hpair, hne, _⟩ :=
    Boltzmann.Estimates.ActualOriginalLinkEndpoints.exists_distinct_normalized_original_link_endpoints
      wf forest (MoleculeDataIso.canonicalNormalizedLineLabeling data) L
  rw [hpair, Sym2.mk_isDiag_iff] at hdiag
  exact hne hdiag

/-! ## From the closed-prefix alternative to the component form -/

/-- On the whole molecule, the induced component of an atom is the
whole-molecule component of `Prop123Count`. -/
theorem largeRoot_connectedComponentAtomsAt_eq_atomsOf {A : Finset data.incidence.Atom}
    (hA : A = Finset.univ) (anchor : data.incidence.AtomIn A) :
    data.incidence.connectedComponentAtomsAt A anchor = data.atomsOf (data.compOf anchor.1) := by
  subst hA
  ext x
  rw [data.mem_atomsOf_iff, data.incidence.mem_connectedComponentAtomsAt]
  constructor
  · rintro ⟨hx, hsame⟩
    change data.incidence.atomBondComponent Finset.univ ⟨x, Finset.mem_univ x⟩ =
      data.incidence.atomBondComponent Finset.univ ⟨anchor.1, Finset.mem_univ anchor.1⟩
    exact (data.incidence.bondComponentMk_eq_iff Finset.univ _ _).mpr
      (Relation.EqvGen.symm _ _ hsame)
  · intro hcomp
    refine ⟨Finset.mem_univ x, ?_⟩
    exact Relation.EqvGen.symm _ _ ((data.incidence.bondComponentMk_eq_iff Finset.univ _ _).mp hcomp)

/-- A connection via any atom set gives a common whole-molecule component. -/
theorem largeRoot_meets_of_connectedVia (h : data.WellFormed) {A : Finset data.incidence.Atom}
    {p q : data.incidence.Line} (hconn : data.incidence.LinesConnectedVia A p q) :
    ∃ W : data.incidence.BondComponent Finset.univ,
      data.LineMeetsUnivComponent W p ∧ data.LineMeetsUnivComponent W q := by
  obtain ⟨x, y, hx, hy, hxp, hyq, hxy⟩ := hconn
  refine ⟨data.compOf x, data.lineMeetsUnivComponent_compOf hxp, ?_⟩
  exact data.lineMeetsUnivComponent_of_connected h A ⟨x, y, hx, hy, hxp, hyq, hxy⟩
    (data.lineMeetsUnivComponent_compOf hxp)

end Boltzmann.Molecule.MoleculeData

namespace Boltzmann.Molecule.InitialGainMolecule

open Boltzmann.Molecule.MoleculeData

attribute [local instance] Classical.propDecidable

/-- **The corrected Proposition 10.4(9) at the top for an actual regular
corrected source.** It is read from the existing closed-prefix theorem at
the top layer, whose closed prefix is the whole molecule. -/
theorem largeRoot_nineTop_of_exactF (source : InitialGainMolecule)
    {parameters : MoleculeData.Definition320Parameters}
    (member : source.ExactIsFRepresentative parameters) :
    source.molecule.data.LargeRootNineTop source.gain
      source.molecule.wellFormed.linePathWellFormed := by
  intro p hp
  have crossing : p ∈ source.molecule.data.layers.linesCrossingAt
      source.molecule.data.layers.bounds.top := by
    rw [source.molecule.data.layers.linesCrossingAt_top_eq_rootLines]
    exact hp
  have hA : source.molecule.data.layers.regularClosedPrefixAtoms
      source.molecule.data.layers.bounds.top = Finset.univ := by
    rw [source.molecule.data.layers.regularClosedPrefixAtoms_top]
    rfl
  rcases source.exactF_closedPrefix_initialSupport_alternative member
      source.molecule.data.layers.bounds.top p crossing with
    ⟨other, hother, hne, hconn⟩ | ⟨anchor, honLine, hrec⟩ | ⟨supported, hsame, hsupport⟩
  · left
    obtain ⟨W, hWp, hWo⟩ := source.molecule.data.largeRoot_meets_of_connectedVia source.molecule.wellFormed hconn
    refine ⟨other, ?_, hne, W, hWp, hWo⟩
    show other ∈ source.molecule.data.layers.rootLines
    rw [← source.molecule.data.layers.linesCrossingAt_top_eq_rootLines]
    exact hother
  · right; left
    refine ⟨source.molecule.data.compOf anchor.1,
      source.molecule.data.lineMeetsUnivComponent_compOf honLine, ?_⟩
    unfold MoleculeData.Cyclic
    rw [← source.molecule.data.largeRoot_connectedComponentAtomsAt_eq_atomsOf hA anchor]
    exact hrec
  · right; right
    have hrel : supported = p ∨ ∃ W : source.molecule.data.incidence.BondComponent Finset.univ,
        source.molecule.data.LineMeetsUnivComponent W p ∧
          source.molecule.data.LineMeetsUnivComponent W supported := by
      rcases hsame with heq | hconn
      · exact Or.inl heq
      · exact Or.inr (source.molecule.data.largeRoot_meets_of_connectedVia source.molecule.wellFormed hconn)
    rcases hsupport with ⟨link, incident⟩ | gained
    · left
      obtain ⟨edge, atEdge, owner⟩ :=
        (source.molecule.data.links.lineIncident_iff_exists_end
          source.molecule.wellFormed.lineEndWellFormed link supported).mp incident
      have same : edge = source.molecule.wellFormed.lineEndWellFormed.bottomEndOf supported := by
        apply source.molecule.wellFormed.lineEndWellFormed.lineEquivBottomEnd.symm.injective
        exact owner.trans
          (source.molecule.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf supported).symm
      refine ⟨supported, hrel, link, ?_⟩
      change source.molecule.wellFormed.lineEndWellFormed.bottomEndOf supported ∈ _
      rw [← same]
      exact atEdge
    · right
      exact ⟨supported, hrel, gained⟩

end Boltzmann.Molecule.InitialGainMolecule

module

public import Boltzmann.Molecule.Cutting.Prop1218StageOneSeeds

/-!
# Section 13, Stage 1: the two distinct lower witnesses in the source set

Source: arXiv:2408.07818v3, Definition 13.1, printed pages 151--152, its
upper-layer dual in Proposition 13.3, and Proposition 10.4(2), pages 96--97.
The source describes two atoms in the opposite layer on different particle
lines.  The literal source predicate below uses only membership in intact
maximal ov-segments; it does not assume bottom-port or `SeesAtom` directions.
Line-path well-formedness and the UD prohibition on lower-to-upper parents
give the required downward orientation.  `NoTwoOvSegments` identifies the
resulting port segment with the original source segment and also rules out
coincident lower witnesses in the general seed predicate.

The equivalence uses line-path well-formedness, `NoTwoOvSegments`, and the
UD no-reverse condition.  It does not require regularity, acyclicity or any
cardinality certificate.  Existing physical producers of `NoTwoOvSegments`
include
`AssociatedTopologicalReduction.noTwoOvSegments_of_regularContact` and
`MoleculeData.WellFormed.noTwoOvSegments_of_definition73_regularHistory`;
the actual regular-measure version is
`MoleculeData.WellFormed.noTwoOvSegments_of_definition73ScheduledRegularJointMeasure_restrict_ne_zero`.
Their respective realization, regular-history or nonzero-measure hypotheses
remain the inputs to those producers; no unconditional no-repeat property
of arbitrary incidence carriers is claimed here.

This file transports a supplied source-set smallness bound through a proved
set equality.  It does not prove that smallness bound or Proposition 12.18.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- A lower witness seen from one line at an upper atom differs from every
witness seen from another line there, by Proposition 10.4(2). Intactness
is not needed for this ambient uniqueness argument. -/
theorem p1218_lower_witnesses_ne_of_noTwoOvSegments
    (hnoTwo : M.NoTwoOvSegments) {U : M.proposition1217UD}
    {n : M.Atom} (hn : n ∈ U.upper) {p q : M.Port}
    (hp : p ∈ M.bottomPortsAt n) (hq : q ∈ M.bottomPortsAt n)
    (hline : M.lineOfEdge (M.portEdge p) ≠ M.lineOfEdge (M.portEdge q))
    {b c : M.Atom} (hb : b ∈ U.lower)
    (hpSees : M.SeesAtom p b) (hqSees : M.SeesAtom q c) : b ≠ c := by
  intro hbc
  have hnb : n ≠ b := by
    intro hnb
    exact Finset.disjoint_left.mp U.disjoint_parts (hnb ▸ hn) hb
  have hnp : n ∈ M.segmentAtoms (M.portEdge p) :=
    ((M.mem_bottomPortsAt n p).mp hp).1 ▸ M.portAtom_mem_segmentAtoms p
  have hnq : n ∈ M.segmentAtoms (M.portEdge q) :=
    ((M.mem_bottomPortsAt n q).mp hq).1 ▸ M.portAtom_mem_segmentAtoms q
  have hbp : b ∈ M.segmentAtoms (M.portEdge p) := M.mem_segmentAtoms_of_seesAtom hpSees
  have hbq : b ∈ M.segmentAtoms (M.portEdge q) :=
    hbc.symm ▸ M.mem_segmentAtoms_of_seesAtom hqSees
  exact hline (M.lineOfEdge_eq_of_sameMaximalOvSegment
    (hnoTwo n b hnb _ _ hnp hbp hnq hbq))

/-- An intact ov-segment between the two layers is read downward from an
upper bottom port.  The no-reverse condition rules out the other direction;
no-repeat identifies the chosen port's segment with the specified one. -/
theorem p1218_bottomPort_to_lower_of_common_segment
    (hpath : M.LinePathWellFormed) (hnoTwo : M.NoTwoOvSegments)
    {U : M.proposition1217UD}
    (hnoReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {n b : M.Atom} {e : M.Edge} (hn : n ∈ U.upper) (hb : b ∈ U.lower)
    (hintact : M.SegmentIntact U.state e)
    (hnSegment : n ∈ M.segmentAtoms e) (hbSegment : b ∈ M.segmentAtoms e) :
    ∃ p ∈ M.bottomPortsAt n, M.SameMaximalOvSegment e (M.portEdge p) ∧
      M.SegmentIntact U.state (M.portEdge p) ∧ M.SeesAtom p b := by
  have hnb : n ≠ b := by
    intro hnb
    exact Finset.disjoint_left.mp U.disjoint_parts (hnb ▸ hn) hb
  have hparent : M.OvParentIn U.state n b :=
    (M.ovParentIn_or_of_common_segment hpath hintact hnSegment hbSegment hnb).resolve_right
      (p1218_not_ovParentIn_lower_upper hpath hnoReverse hb hn)
  obtain ⟨p, hpAtom, hpSide, hpIntact, _, hpSees⟩ := hparent
  have hnPortSegment : n ∈ M.segmentAtoms (M.portEdge p) :=
    hpAtom ▸ M.portAtom_mem_segmentAtoms p
  exact ⟨p, (M.mem_bottomPortsAt n p).mpr ⟨hpAtom, hpSide⟩,
    hnoTwo n b hnb _ _ hnSegment hbSegment hnPortSegment
      (M.mem_segmentAtoms_of_seesAtom hpSees), hpIntact, hpSees⟩

/-- The source selection is unoriented: two distinct lower atoms share
intact ov-segments with the upper atom, on two different particle lines.
The downward bottom-port interpretation is a theorem, not part of this
definition. -/
def proposition1218SourceUpperTwoConnection (M : RawIncidence)
    (U : M.proposition1217UD) (n : M.Atom) : Prop :=
  n ∈ U.upper ∧ ∃ e f : M.Edge, M.lineOfEdge e ≠ M.lineOfEdge f ∧
      ∃ b ∈ U.lower, ∃ c ∈ U.lower, b ≠ c ∧
        M.SegmentIntact U.state e ∧ M.SegmentIntact U.state f ∧
        n ∈ M.segmentAtoms e ∧ b ∈ M.segmentAtoms e ∧
        n ∈ M.segmentAtoms f ∧ c ∈ M.segmentAtoms f

/-- An implemented seed has the literal source's two distinct ov-neighbors.
Only no-repeat is needed in this direction: port directions are forgotten. -/
theorem proposition1218_sourceUpperTwoConnection_of_general
    (hnoTwo : M.NoTwoOvSegments) {U : M.proposition1217UD} {n : M.Atom}
    (hseed : M.proposition1218UpperTwoConnection U n) :
    M.proposition1218SourceUpperTwoConnection U n := by
  obtain ⟨hn, p, hp, q, hq, hline, ⟨hpIntact, b, hb, hpSees⟩,
    ⟨hqIntact, c, hc, hqSees⟩⟩ := hseed
  refine ⟨hn, M.portEdge p, M.portEdge q, hline, b, hb, c, hc,
    p1218_lower_witnesses_ne_of_noTwoOvSegments hnoTwo hn hp hq hline hb hpSees hqSees,
    hpIntact, hqIntact, ?_, M.mem_segmentAtoms_of_seesAtom hpSees,
    ?_, M.mem_segmentAtoms_of_seesAtom hqSees⟩
  · exact ((M.mem_bottomPortsAt n p).mp hp).1 ▸ M.portAtom_mem_segmentAtoms p
  · exact ((M.mem_bottomPortsAt n q).mp hq).1 ▸ M.portAtom_mem_segmentAtoms q

/-- The distinct-witness source predicate and the general seed predicate
agree, with the source segments' particle-line identities preserved. -/
theorem proposition1218_sourceUpperTwoConnection_iff
    (hpath : M.LinePathWellFormed) (hnoTwo : M.NoTwoOvSegments)
    (U : M.proposition1217UD)
    (hnoReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b) (n : M.Atom) :
    M.proposition1218SourceUpperTwoConnection U n ↔
      M.proposition1218UpperTwoConnection U n := by
  constructor
  · rintro ⟨hn, e, f, hline, b, hb, c, hc, _, heIntact, hfIntact,
      hne, hbe, hnf, hcf⟩
    obtain ⟨p, hp, heSame, hpIntact, hpSees⟩ :=
      p1218_bottomPort_to_lower_of_common_segment hpath hnoTwo hnoReverse
        hn hb heIntact hne hbe
    obtain ⟨q, hq, hfSame, hqIntact, hqSees⟩ :=
      p1218_bottomPort_to_lower_of_common_segment hpath hnoTwo hnoReverse
        hn hc hfIntact hnf hcf
    have hpqLine : M.lineOfEdge (M.portEdge p) ≠ M.lineOfEdge (M.portEdge q) := by
      intro hpqLine
      exact hline ((M.lineOfEdge_eq_of_sameMaximalOvSegment heSame).trans
        (hpqLine.trans (M.lineOfEdge_eq_of_sameMaximalOvSegment hfSame).symm))
    exact ⟨hn, p, hp, q, hq, hpqLine, ⟨hpIntact, b, hb, hpSees⟩,
      ⟨hqIntact, c, hc, hqSees⟩⟩
  · exact proposition1218_sourceUpperTwoConnection_of_general hnoTwo

/-- The literal distinct-witness atom set used to state source smallness. -/
noncomputable def proposition1218SourceUpperTwoConnections (M : RawIncidence)
    (U : M.proposition1217UD) : Finset M.Atom := by
  classical
  exact U.upper.filter (M.proposition1218SourceUpperTwoConnection U)

/-- Source and implemented seed sets agree as sets of original atom
identities, so their cardinalities are not merely comparable surrogates. -/
theorem proposition1218_sourceUpperTwoConnections_eq
    (hpath : M.LinePathWellFormed) (hnoTwo : M.NoTwoOvSegments)
    (U : M.proposition1217UD)
    (hnoReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b) :
    M.proposition1218SourceUpperTwoConnections U = M.proposition1218UpperTwoConnections U := by
  classical
  ext n
  constructor
  · intro hn
    exact (p1218_mem_upperTwoConnections U n).mpr
      ((proposition1218_sourceUpperTwoConnection_iff hpath hnoTwo U hnoReverse n).mp
        (Finset.mem_filter.mp hn).2)
  · intro hn
    have hseed := (p1218_mem_upperTwoConnections U n).mp hn
    exact Finset.mem_filter.mpr ⟨hseed.1,
      (proposition1218_sourceUpperTwoConnection_iff hpath hnoTwo U hnoReverse n).mpr hseed⟩

/-- Reduction 3 smallness for the literal source set is the smallness needed
by the general Stage 1 executor, through the proved identity of atom sets. -/
theorem proposition1218_upperTwoConnections_bound_of_source
    (hpath : M.LinePathWellFormed) (hnoTwo : M.NoTwoOvSegments)
    (U : M.proposition1217UD)
    (hnoReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b) {cTwo rho3 : ℝ}
    (hsource : ((M.proposition1218SourceUpperTwoConnections U).card : ℝ) ≤
      cTwo⁻¹ * rho3) :
    ((M.proposition1218UpperTwoConnections U).card : ℝ) ≤ cTwo⁻¹ * rho3 := by
  rw [← proposition1218_sourceUpperTwoConnections_eq hpath hnoTwo U hnoReverse]
  exact hsource

end Boltzmann.Molecule.RawIncidence

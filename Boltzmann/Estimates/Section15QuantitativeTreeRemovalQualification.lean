module

public import Boltzmann.Estimates.Section15QuantitativeTreeRemovalLayers
public import Boltzmann.Estimates.Section15QuantitativeTreeArtificialRootStatement

/-!
# Section 15 tree, file 9: the two source qualifications on `M°`

Locked source: arXiv:2408.07818v3, Definition 3.1(4) (maximal ov-segments,
printed page 25), Proposition 10.4(8) (printed page 112) and the removal on
printed page 178.

`NoTwoOvSegments` and the regular link qualification of GAIN's qualified
Proposition 9.7 interface are not consequences of Definition 3.20. They are
supplied on `M` (HUB's zero-measure bridge, Proposition 10.1 normalization)
and are inherited by `M°` (target A4):
* maximal ov-segments of `M°` are read back exactly: a serial O-passage of
  `M` starting at a retained edge stays on retained edges, so two retained
  edges lie in one maximal ov-segment of `M°` exactly when they do in `M`;
* every initial link and every gain end is retained, so the links at a
  retained bottom end and its gain mark are the original ones.

Nonclaims: neither qualification is produced for `M` here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTreeRemoval

open Classical Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction
open Boltzmann.Estimates.Section15QuantitativeCount

noncomputable section

variable (source : InitialGainMolecule)

/-! ## Maximal ov-segments -/

theorem removal_serialAt_iff (atom : (removal source).molecule.data.incidence.Atom)
    (bottom top : (removal source).molecule.data.incidence.Edge) :
    (removal source).molecule.data.incidence.SerialAt atom bottom top ↔
      source.molecule.data.incidence.SerialAt (removalAtomOf source atom)
        (removalEdgeOf source bottom) (removalEdgeOf source top) := by
  rw [RawIncidence.serialAt_iff, RawIncidence.serialAt_iff,
    removal_edgeAtAtomOnSide_iff, removal_edgeAtAtomOnSide_iff]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro equal
    have mapped := congrArg (removalLineOf source) equal
    rwa [removalLineOf_lineOfEdge, removalLineOf_lineOfEdge] at mapped
  · intro equal
    apply removalLineOf_injective source
    rw [removalLineOf_lineOfEdge, removalLineOf_lineOfEdge]
    exact equal

theorem removal_oSerialNext_iff (lower upper : (removal source).molecule.data.incidence.Edge) :
    (removal source).molecule.data.incidence.OSerialNext lower upper ↔
      source.molecule.data.incidence.OSerialNext (removalEdgeOf source lower)
        (removalEdgeOf source upper) := by
  constructor
  · rintro ⟨atom, kind, serial⟩
    exact ⟨removalAtomOf source atom, kind, (removal_serialAt_iff source atom lower upper).mp serial⟩
  · rintro ⟨atom, kind, serial⟩
    refine ⟨removalAtomFor source atom, ?_, ?_⟩
    · rw [removal_atomKind, removalAtomOf_removalAtomFor]
      exact kind
    · rw [removal_serialAt_iff, removalAtomOf_removalAtomFor]
      exact serial

theorem removal_oSerialAdjacent_iff (first second : (removal source).molecule.data.incidence.Edge) :
    (removal source).molecule.data.incidence.OSerialAdjacent first second ↔
      source.molecule.data.incidence.OSerialAdjacent (removalEdgeOf source first)
        (removalEdgeOf source second) := by
  unfold RawIncidence.OSerialAdjacent
  rw [removal_oSerialNext_iff, removal_oSerialNext_iff]

theorem removal_sameMaximalOvSegment_map {first second : (removal source).molecule.data.incidence.Edge}
    (same : (removal source).molecule.data.incidence.SameMaximalOvSegment first second) :
    source.molecule.data.incidence.SameMaximalOvSegment (removalEdgeOf source first)
      (removalEdgeOf source second) := by
  induction same with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ step ih => exact ih.tail ((removal_oSerialAdjacent_iff source _ _).mp step)

/-- A serial O-passage from a retained edge reaches a retained edge. -/
theorem not_isolated_of_oSerialAdjacent {first second : source.molecule.data.incidence.Edge}
    (adjacent : source.molecule.data.incidence.OSerialAdjacent first second) :
    ¬ IsIsolatedTopRootLine source (source.molecule.data.incidence.lineOfEdge second) := by
  rcases adjacent with ⟨_, _, serial⟩ | ⟨_, _, serial⟩
  · exact not_isolated_of_edgeAtAtomOnSide source serial.2.1
  · exact not_isolated_of_edgeAtAtomOnSide source serial.1

theorem removal_sameMaximalOvSegment_lift (first : (removal source).molecule.data.incidence.Edge)
    {second : source.molecule.data.incidence.Edge}
    (same : source.molecule.data.incidence.SameMaximalOvSegment (removalEdgeOf source first) second) :
    ∃ kept, removalEdgeOf source kept = second ∧
      (removal source).molecule.data.incidence.SameMaximalOvSegment first kept := by
  induction same with
  | refl => exact ⟨first, rfl, Relation.ReflTransGen.refl⟩
  | @tail middle last _ step ih =>
      obtain ⟨keptMiddle, rfl, sameMiddle⟩ := ih
      have notIsolated := not_isolated_of_oSerialAdjacent source step
      refine ⟨removalEdgeFor source last notIsolated, removalEdgeOf_removalEdgeFor _ _ _,
        sameMiddle.tail ?_⟩
      rw [removal_oSerialAdjacent_iff, removalEdgeOf_removalEdgeFor]
      exact step

theorem removal_sameMaximalOvSegment_iff (first second : (removal source).molecule.data.incidence.Edge) :
    (removal source).molecule.data.incidence.SameMaximalOvSegment first second ↔
      source.molecule.data.incidence.SameMaximalOvSegment (removalEdgeOf source first)
        (removalEdgeOf source second) := by
  refine ⟨removal_sameMaximalOvSegment_map source, fun same => ?_⟩
  obtain ⟨kept, equal, keptSame⟩ := removal_sameMaximalOvSegment_lift source first same
  rw [removalEdgeOf_injective source equal] at keptSame
  exact keptSame

theorem removal_mem_segmentAtoms (atom : (removal source).molecule.data.incidence.Atom)
    (edge : (removal source).molecule.data.incidence.Edge)
    (member : atom ∈ (removal source).molecule.data.incidence.segmentAtoms edge) :
    removalAtomOf source atom ∈
      source.molecule.data.incidence.segmentAtoms (removalEdgeOf source edge) := by
  obtain ⟨port, atAtom, same⟩ :=
    ((removal source).molecule.data.incidence.mem_segmentAtoms _ _).mp member
  refine (source.molecule.data.incidence.mem_segmentAtoms _ _).mpr
    ⟨removalPortOf source port, ?_, ?_⟩
  · rw [← removalAtomOf_portAtom, atAtom]
  · rw [← removalEdgeOf_portEdge]
    exact removal_sameMaximalOvSegment_map source same

theorem removal_noTwoOvSegments (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    (removal source).molecule.data.incidence.NoTwoOvSegments := by
  intro first second distinct firstEdge secondEdge firstOn secondOn firstOn' secondOn'
  apply (removal_sameMaximalOvSegment_iff source firstEdge secondEdge).mpr
  apply noTwo (removalAtomOf source first) (removalAtomOf source second)
  · intro equal
    exact distinct (removalAtomOf_injective source equal)
  · exact removal_mem_segmentAtoms source first firstEdge firstOn
  · exact removal_mem_segmentAtoms source second firstEdge secondOn
  · exact removal_mem_segmentAtoms source first secondEdge firstOn'
  · exact removal_mem_segmentAtoms source second secondEdge secondOn'

/-! ## Bottom ends, links and gains -/

/-- The original identity of a bottom end of `M°`. -/
def removalBottomEndOf (bottom : (removal source).molecule.data.incidence.BottomEnd) :
    source.molecule.data.incidence.BottomEnd :=
  ((bottomEndNaming source.molecule.wellFormed (keptComponents source)).symm bottom).1

theorem removalBottomEndOf_injective : Function.Injective (removalBottomEndOf source) :=
  fun _ _ same => (bottomEndNaming source.molecule.wellFormed (keptComponents source)).symm.injective
    (Subtype.ext same)

theorem removal_mem_linkEnds_iff (link : (removal source).molecule.data.incidence.Link)
    (bottom : (removal source).molecule.data.incidence.BottomEnd) :
    bottom ∈ (removal source).molecule.data.links.linkEnds link ↔
      removalBottomEndOf source bottom ∈
        source.molecule.data.links.linkEnds (removalLinkOf source link) := by
  let naming := bottomEndNaming source.molecule.wellFormed (keptComponents source)
  let retained := (componentRestrictionLinkNaming source.molecule.data (keptComponents source)).symm
    link
  have ends : (removal source).molecule.data.links.linkEnds link =
      Sym2.map naming retained.linkEnds := rfl
  have original : source.molecule.data.links.linkEnds (removalLinkOf source link) = Sym2.map
      (fun endEdge : ComponentRestrictionBottomEnd source.molecule.data (keptComponents source) =>
        endEdge.1) retained.linkEnds :=
    (ComponentRestrictionLink.linkEnds_map_val retained).symm
  rw [original, Sym2.mem_map]
  constructor
  · intro member
    rw [ends] at member
    obtain ⟨endEdge, endMember, equal⟩ := Sym2.mem_map.mp member
    refine ⟨endEdge, endMember, ?_⟩
    rw [← equal]
    unfold removalBottomEndOf
    rw [Equiv.symm_apply_apply]
  · rintro ⟨endEdge, member, equal⟩
    have named : endEdge = naming.symm bottom := Subtype.ext equal
    have mapped : naming endEdge ∈ Sym2.map naming retained.linkEnds :=
      Sym2.mem_map.mpr ⟨endEdge, member, rfl⟩
    rw [named, Equiv.apply_symm_apply] at mapped
    rw [ends]
    exact mapped

/-- Every link is retained, so the links at a retained bottom end are the
original ones. -/
theorem removal_card_linksAt (bottom : (removal source).molecule.data.incidence.BottomEnd) :
    ((removal source).molecule.data.linksAt bottom).card =
      (source.molecule.data.linksAt (removalBottomEndOf source bottom)).card := by
  rw [← Finset.card_map ⟨removalLinkOf source, removalLinkOf_injective source⟩]
  congr 1
  ext link
  simp only [MoleculeData.linksAt, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨kept, member, rfl⟩
    exact (removal_mem_linkEnds_iff source kept bottom).mp member
  · intro member
    refine ⟨removalLinkFor source link, ?_, removalLinkOf_removalLinkFor source link⟩
    rw [removal_mem_linkEnds_iff, removalLinkOf_removalLinkFor]
    exact member

theorem removal_mem_gainEnds_iff (bottom : (removal source).molecule.data.incidence.BottomEnd) :
    bottom ∈ (removal source).gain.ends ↔ removalBottomEndOf source bottom ∈ source.gain.ends := by
  let realization := canonicalComponentRestrictionRealization source.molecule.wellFormed
    (keptComponents source)
  have named : realization.bottomEndEquiv
      ((bottomEndNaming source.molecule.wellFormed (keptComponents source)).symm bottom) = bottom :=
    (bottomEndNaming source.molecule.wellFormed (keptComponents source)).apply_symm_apply bottom
  have key := realization.mem_restrictInitialGain source.gain
    ((bottomEndNaming source.molecule.wellFormed (keptComponents source)).symm bottom)
  rw [named] at key
  exact key

theorem removalBottomEndOf_edge (bottom : (removal source).molecule.data.incidence.BottomEnd) :
    (removalBottomEndOf source bottom).1 = removalEdgeOf source bottom.1 := rfl

theorem removal_regularLinkQualification
    (qualification : Boltzmann.HardSphere.Proposition97Qualified.RegularLinkQualification source) :
    Boltzmann.HardSphere.Proposition97Qualified.RegularLinkQualification (removal source) := by
  refine ⟨?_, ?_⟩
  · intro bottom
    rw [removal_card_linksAt]
    exact qualification.atMostTwo _
  · intro bottom supported
    have original := qualification.gainOrLinks (removalBottomEndOf source bottom) (by
      rw [removalBottomEndOf_edge, ← removalLineOf_lineOfEdge]
      exact (removal_lineHasInitialSupport_iff source _).mp supported)
    rw [removal_mem_gainEnds_iff, removal_card_linksAt]
    exact original

/-- Target A4. -/
theorem removalSourceQualification :
    Section15QuantitativeTreeArtificialRoot.RemovalSourceQualification := fun source =>
  ⟨removal_noTwoOvSegments source, removal_regularLinkQualification source⟩

end

end Boltzmann.Estimates.Section15QuantitativeTreeRemoval

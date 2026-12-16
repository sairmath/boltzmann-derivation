module

public import Boltzmann.HardSphere.Definition514CanonicalComponentDecomposition
public import Boltzmann.Molecule.ComponentRestrictionCanonicalRealization
public import Boltzmann.Molecule.ComponentRestrictionDeletedClusters
public import Boltzmann.Molecule.DisjointUnionComponents

/-!
# Exact structural transport for the actual Definition 5.14 components

The residual slot and every singled-out root slot used in Definition 5.14 are
not abstract submolecules: they are the canonical whole-component
restrictions of the original exact F-molecule. This file exposes that
realization publicly and proves the source identities needed to restrict an
ambient topological-reduction certificate.

Atom and line names, atom layers, parent relations, same-line relations of
maximal ov-segments, and atom/line incidences are transported through the
canonical realization. Singleton maximal segments of atom-free lines are
retained. No trajectory-event correspondence, equation (5.59), equation
(5.60), or Proposition 5.16 is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction
open Classical

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

/-- The literal finite set of original molecule components represented by one
Definition-5.14 slot. -/
def definition514ActualComponentSet :
    Option (Definition514SingleRoot M Hprev) →
      Finset M.1.data.incidence.MoleculeComponent
  | none => definition514CanonicalResidualComponents M.1 Hprev
  | some root => {definition57ExactComponentOfLine M.1 root.1}

/-- The actual Definition-5.14 component is canonically realized as a
whole-component restriction of the original molecule. -/
def definition514ActualComponentRestriction
    (part : Option (Definition514SingleRoot M Hprev)) :
    ComponentRestrictionRealization M.1.data
      (definition514ComponentPart M Hprev part).data
      (definition514ActualComponentSet M Hprev part) := by
  cases part with
  | none => exact canonicalComponentRestrictionRealization M.1.wellFormed _
  | some root => exact canonicalComponentRestrictionRealization M.1.wellFormed _

/-- Decoding a canonical local atom through the realization is exactly the
frozen Definition-5.14 atom embedding. -/
@[simp]
theorem definition514ActualComponentRestriction_atom_source
    (part : Option (Definition514SingleRoot M Hprev))
    (atom : (definition514ComponentPart M Hprev part).data.incidence.Atom) :
    ((definition514ActualComponentRestriction M Hprev part).atomEquiv.symm
      atom).1 = definition514ComponentAtomEmbedding M Hprev part atom := by
  cases part <;> rfl

/-- Decoding a canonical local line through the realization is exactly the
frozen Definition-5.14 line embedding. -/
@[simp]
theorem definition514ActualComponentRestriction_line_source
    (part : Option (Definition514SingleRoot M Hprev))
    (line : (definition514ComponentPart M Hprev part).data.incidence.Line) :
    ((definition514ActualComponentRestriction M Hprev part).lineEquiv.symm
      line).1 = definition514ComponentLineEmbedding M Hprev part line := by
  cases part <;> rfl

/-- Atom layers are unchanged by the actual component restriction. -/
theorem definition514ActualComponentRestriction_atomLayer
    (part : Option (Definition514SingleRoot M Hprev))
    (atom : (definition514ComponentPart M Hprev part).data.incidence.Atom) :
    ((definition514ComponentPart M Hprev part).data.layers.atomLayer atom).1 =
      (M.1.data.layers.atomLayer
        (definition514ComponentAtomEmbedding M Hprev part atom)).1 := by
  let restriction := definition514ActualComponentRestriction M Hprev part
  have hmap := restriction.atomLayer_map (restriction.atomEquiv.symm atom)
  rw [restriction.atomEquiv.apply_symm_apply] at hmap
  have hvalue := congrArg Subtype.val hmap
  rw [definition514ActualComponentRestriction_atom_source M Hprev part atom]
    at hvalue
  simpa only [AtomLayer.val_cast] using hvalue

/-- A local parent edge decodes to the same parent edge in the original
molecule. -/
theorem definition514ActualComponentRestriction_parent_source
    (part : Option (Definition514SingleRoot M Hprev))
    {parent child :
      (definition514ComponentPart M Hprev part).data.incidence.Atom}
    (hparent : (definition514ComponentPart M Hprev part).data.incidence.Parent
      parent child) :
    M.1.data.incidence.Parent
      (definition514ComponentAtomEmbedding M Hprev part parent)
      (definition514ComponentAtomEmbedding M Hprev part child) := by
  let restriction := definition514ActualComponentRestriction M Hprev part
  rcases hparent with ⟨edge, hedge⟩
  let sourceEdge := restriction.edgeEquiv.symm edge
  let sourceParent := restriction.atomEquiv.symm parent
  let sourceChild := restriction.atomEquiv.symm child
  have hsource : M.1.data.incidence.Parent sourceParent.1 sourceChild.1 := by
    refine ⟨sourceEdge.1, ?_⟩
    apply (restriction.parentVia_iff sourceEdge sourceParent sourceChild).mp
    simpa [sourceEdge, sourceParent, sourceChild] using hedge
  rw [definition514ActualComponentRestriction_atom_source M Hprev part parent,
    definition514ActualComponentRestriction_atom_source M Hprev part child]
    at hsource
  exact hsource

/-- Same-line local maximal segments decode to same-line original maximal
segments. The statement includes singleton segments of atom-free lines. -/
theorem definition514ActualComponentRestriction_segments_sameLine_source
    (part : Option (Definition514SingleRoot M Hprev))
    (first second :
      (definition514ComponentPart M Hprev part).data.incidence.MaximalOvSegment)
    (hsame : first.BelongToSameLine second) :
    ((definition514ActualComponentRestriction M Hprev part
      ).cSkeletonEdgeEquivSelectedSource first).1.BelongToSameLine
      ((definition514ActualComponentRestriction M Hprev part
        ).cSkeletonEdgeEquivSelectedSource second).1 := by
  let restriction := definition514ActualComponentRestriction M Hprev part
  rcases hsame with ⟨firstEdge, hfirst, secondEdge, hsecond, hline⟩
  let sourceFirst := restriction.edgeEquiv.symm firstEdge
  let sourceSecond := restriction.edgeEquiv.symm secondEdge
  have hfirstSource : sourceFirst.1 ∈
      (restriction.cSkeletonEdgeEquivSelectedSource first).1.1 := by
    rw [restriction.cSkeletonEdgeEquivSelectedSource_apply,
      restriction.cSkeletonEdgeMapSelectedSource_eq_maximalOvSegmentOf_of_mem
        first hfirst]
    exact M.1.data.incidence.mem_maximalOvSegmentOf sourceFirst.1
  have hsecondSource : sourceSecond.1 ∈
      (restriction.cSkeletonEdgeEquivSelectedSource second).1.1 := by
    rw [restriction.cSkeletonEdgeEquivSelectedSource_apply,
      restriction.cSkeletonEdgeMapSelectedSource_eq_maximalOvSegmentOf_of_mem
        second hsecond]
    exact M.1.data.incidence.mem_maximalOvSegmentOf sourceSecond.1
  have htarget :
      (definition514ComponentPart M Hprev part).data.incidence.lineOfEdge
          (restriction.edgeEquiv sourceFirst) =
        (definition514ComponentPart M Hprev part).data.incidence.lineOfEdge
          (restriction.edgeEquiv sourceSecond) := by
    simpa [sourceFirst, sourceSecond] using hline
  rw [restriction.lineOfEdge_map, restriction.lineOfEdge_map] at htarget
  have hsource : M.1.data.incidence.lineOfEdge sourceFirst.1 =
      M.1.data.incidence.lineOfEdge sourceSecond.1 :=
    congrArg Subtype.val (restriction.lineEquiv.injective htarget)
  exact ⟨sourceFirst.1, hfirstSource, sourceSecond.1, hsecondSource, hsource⟩

/-- Raw ambient lines in the component support are exactly the lines retained
by the canonical whole-component restriction. -/
theorem definition514ComponentLine_mem_support_iff_retained
    (part : Option (Definition514SingleRoot M Hprev))
    (line : M.1.data.incidence.Line) :
    line ∈ definition514ComponentLineSupport M Hprev part ↔
      line ∈ M.1.data.linesInMoleculeComponents
        M.1.wellFormed.lineEndWellFormed
        (definition514ActualComponentSet M Hprev part) := by
  let restriction := definition514ActualComponentRestriction M Hprev part
  constructor
  · rintro ⟨localLine, rfl⟩
    rw [← definition514ActualComponentRestriction_line_source M Hprev]
    exact (restriction.lineEquiv.symm localLine).2
  · intro hline
    let retainedLine : ComponentRestrictionLine M.1.data
        M.1.wellFormed.lineEndWellFormed
        (definition514ActualComponentSet M Hprev part) := ⟨line, hline⟩
    let localLine := restriction.lineEquiv retainedLine
    refine ⟨localLine, ?_⟩
    rw [← definition514ActualComponentRestriction_line_source M Hprev]
    exact congrArg Subtype.val
      (restriction.lineEquiv.symm_apply_apply retainedLine)

private theorem atom_mem_iff_incident_line (source : LabeledMolecule)
    (components : Finset source.data.incidence.MoleculeComponent)
    (atom : source.data.incidence.Atom) (line : source.data.incidence.Line)
    (hinc : source.data.incidence.AtomOnLine atom line) :
    atom ∈ source.data.atomsInMoleculeComponents components ↔
      line ∈ source.data.linesInMoleculeComponents
        source.wellFormed.lineEndWellFormed components := by
  obtain ⟨port, hatom, hline⟩ := hinc
  have hport := (source.data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
    ⟨port, hatom, rfl, rfl⟩
  have howner :=
    source.data.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
      source.wellFormed.linePathWellFormed line
        (source.data.incidence.portEdge port) hline
  have hatomowner :=
    source.data.incidence.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
      source.wellFormed.atomsHaveTwoBottomPorts atom
        (source.data.incidence.portSide port)
        (source.data.incidence.portEdge port) hport
  rw [source.data.mem_atomsInMoleculeComponents_iff,
    source.data.mem_linesInMoleculeComponents_iff]
  constructor
  · rintro ⟨edge, side, hmem, hedge⟩
    change source.data.incidence.moleculeComponentOfEdge edge ∈ components at hmem
    change source.data.incidence.moleculeComponentOfLine
      source.wellFormed.lineEndWellFormed line ∈ components
    rw [source.data.incidence.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
      source.wellFormed.atomsHaveTwoBottomPorts atom side edge hedge,
      ← hatomowner, howner] at hmem
    exact hmem
  · intro hmem
    refine ⟨source.data.incidence.portEdge port,
      source.data.incidence.portSide port, ?_, hport⟩
    change source.data.incidence.moleculeComponentOfEdge _ ∈ components
    rwa [howner]

private theorem inverse_subtype_range_iff {A B : Type*} {predicate : A → Prop}
    (equiv : {a // predicate a} ≃ B) (a : A) :
    a ∈ Set.range (fun b => (equiv.symm b).1) ↔ predicate a := by
  constructor
  · rintro ⟨b, rfl⟩
    exact (equiv.symm b).2
  · intro ha
    exact ⟨equiv ⟨a, ha⟩,
      congrArg Subtype.val (equiv.symm_apply_apply ⟨a, ha⟩)⟩

private theorem restriction_atom_range_iff_line_range (source : LabeledMolecule)
    (components : Finset source.data.incidence.MoleculeComponent)
    (atom : source.data.incidence.Atom) (line : source.data.incidence.Line)
    (hinc : source.data.incidence.AtomOnLine atom line) :
    atom ∈ Set.range (fun a =>
      ((componentRestrictionAtomNaming source.data components).symm a).1) ↔
      line ∈ Set.range (fun l =>
        ((componentRestrictionLineNaming
          source.data source.wellFormed components).symm l).1) := by
  rw [inverse_subtype_range_iff, inverse_subtype_range_iff]
  exact atom_mem_iff_incident_line source components atom line hinc

/-- Any true incidence identifies exactly the same canonical component
support on the ambient atom and ambient line carriers. Empty component slots
are retained; no atom incidence is invented for an atom-free line. -/
theorem definition514AtomRange_iff_incident_lineSupport
    (part : Option (Definition514SingleRoot M Hprev))
    (atom : M.1.data.incidence.Atom) (line : M.1.data.incidence.Line)
    (hinc : M.1.data.incidence.AtomOnLine atom line) :
    atom ∈ Set.range (definition514ComponentAtomEmbedding M Hprev part) ↔
      line ∈ definition514ComponentLineSupport M Hprev part := by
  cases part with
  | none => exact restriction_atom_range_iff_line_range M.1 _ atom line hinc
  | some root => exact restriction_atom_range_iff_line_range M.1 _ atom line hinc

/-- For an actual source atom, membership in the canonical atom decoder range
is exactly membership in the retained whole-component atom carrier. -/
theorem definition514AmbientAtom_mem_componentRange_iff_retained
    (part : Option (Definition514SingleRoot M Hprev))
    (atom : M.1.data.incidence.Atom) :
    atom ∈ Set.range (definition514ComponentAtomEmbedding M Hprev part) ↔
      atom ∈ M.1.data.atomsInMoleculeComponents
        (definition514ActualComponentSet M Hprev part) := by
  let restriction := definition514ActualComponentRestriction M Hprev part
  constructor
  · rintro ⟨localAtom, rfl⟩
    rw [← definition514ActualComponentRestriction_atom_source M Hprev]
    exact (restriction.atomEquiv.symm localAtom).2
  · intro hatom
    let retainedAtom : ComponentRestrictionAtom M.1.data
        (definition514ActualComponentSet M Hprev part) := ⟨atom, hatom⟩
    let localAtom := restriction.atomEquiv retainedAtom
    refine ⟨localAtom, ?_⟩
    rw [← definition514ActualComponentRestriction_atom_source M Hprev]
    exact congrArg Subtype.val
      (restriction.atomEquiv.symm_apply_apply retainedAtom)

/-- Side incidence of a local maximal segment at a local O-atom transports to
the exact selected source carriers. -/
theorem definition514ActualComponentRestriction_oSegment_incident_source
    (part : Option (Definition514SingleRoot M Hprev))
    (segment :
      (definition514ComponentPart M Hprev part).data.incidence.MaximalOvSegment)
    (atom : (definition514ComponentPart M Hprev part).data.incidence.OverlapAtom)
    (side : Side) (hincidence : segment.IncidentAtOnSide atom.1 side) :
    ((definition514ActualComponentRestriction M Hprev part
      ).cSkeletonEdgeEquivSelectedSource segment).1.IncidentAtOnSide
      ((definition514ActualComponentRestriction M Hprev part
        ).oAtomEquivSelectedSource atom).1.1 side := by
  let restriction := definition514ActualComponentRestriction M Hprev part
  rcases hincidence with ⟨targetEdge, htargetEdge, htargetIncidence⟩
  let retainedEdge := restriction.edgeEquiv.symm targetEdge
  let retainedAtom := restriction.atomEquiv.symm atom.1
  have hsourceEdge : retainedEdge.1 ∈
      (restriction.cSkeletonEdgeEquivSelectedSource segment).1.1 := by
    have hmap := restriction
      |>.cSkeletonEdgeMapSelectedSource_eq_maximalOvSegmentOf_of_mem
        segment htargetEdge
    rw [restriction.cSkeletonEdgeEquivSelectedSource_apply, hmap]
    exact M.1.data.incidence.mem_maximalOvSegmentOf _
  have htargetMap :
      (definition514ComponentPart M Hprev part).data.incidence.EdgeAtAtomOnSide
        (restriction.atomEquiv retainedAtom) side
        (restriction.edgeEquiv retainedEdge) := by
    simpa [retainedAtom, retainedEdge] using htargetIncidence
  have hsourceIncidence : M.1.data.incidence.EdgeAtAtomOnSide
      retainedAtom.1 side retainedEdge.1 :=
    (restriction.edgeAtAtomOnSide_iff retainedAtom side retainedEdge).mp
      htargetMap
  exact ⟨retainedEdge.1, hsourceEdge, by
    have hatomSource :
        (restriction.oAtomEquivSelectedSource atom).1.1 = retainedAtom.1 := rfl
    rw [hatomSource]
    exact hsourceIncidence⟩

end

end Boltzmann.HardSphere

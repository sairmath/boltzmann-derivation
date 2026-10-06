module

public import Boltzmann.Molecule.OCreationDeletedClusters
public import Boltzmann.Molecule.ODeletionOverlappingSiteClassification
public import Boltzmann.Molecule.Definition73EdgeTimeCells

/-!
# Literal atom clocks and edge-time cells under an actual O-deletion

Locked source: arXiv:2408.07818v3, Definitions 3.1(2), 3.7--3.8,
3.10(1) and Remark 7.4(1), printed pages 26--28 and 64--65.
The target clock reads the unique actual retained source atom. Every
original edge time cell is contained in that of its actual edge image.
The strict lower and weak upper boundaries retain incoming event values.

On a spliced strand, a retained top-side incidence can only come from
the original lower edge, and a retained bottom-side incidence only from
the original upper edge. The extra comparison is the actual parent-time
inequality through the deleted atom. This derives the cell inclusion;
no target-time order, target phase alignment or incidence matching is
assumed. Empty target edges are included without inventing incidences.

These are exact clock and incidence-cell statements. They do not assert
target regularity, equality of measures, shortened layers, prescribed
dynamics or Proposition 7.5. All real atom times remain literal; no
nonnegative-time, injectivity, contact or diameter premise is required.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical Set
open scoped NNReal

noncomputable section

private theorem retained_top_time_lt_on_spliced_cell
    {M : RawIncidence} (hpath : M.LinePathWellFormed)
    (times : Definition73RealAtomTimes M)
    (horder : ∀ parent child, M.Parent parent child → times child < times parent)
    {siteAtom atom : M.Atom} (strand : OStrandAt M siteAtom)
    (retained : atom ≠ siteAtom) {lift edge : M.Edge}
    (incidence : M.EdgeAtAtomOnSide atom .top lift)
    (liftMember : lift ∈ strand.edges) (edgeMember : edge ∈ strand.edges)
    {query : ℝ≥0} (cell : query ∈ definition73EdgeTimeCell times edge) :
    times atom < (query : ℝ) := by
  have liftEq : lift = strand.lower := by
    have cases : lift = strand.lower ∨ lift = strand.upper := by
      simpa only [OStrandAt.edges, Finset.mem_insert, Finset.mem_singleton]
        using liftMember
    rcases cases with same | same
    · exact same
    · exact False.elim (retained (hpath.eq_atom_of_edgeAtAtomOnSide
        incidence (by simpa only [same] using strand.serial.2.1)))
  subst lift
  have cases : edge = strand.lower ∨ edge = strand.upper := by
    simpa only [OStrandAt.edges, Finset.mem_insert, Finset.mem_singleton]
      using edgeMember
  rcases cases with same | same
  · subst edge
    exact cell.1 atom incidence
  · subst edge
    have parent : M.Parent siteAtom atom :=
      ⟨strand.lower,
        hpath.edgeForm_eq_bond_of_bottom_top_incidence strand.serial.1 incidence,
        strand.serial.1, incidence⟩
    exact (horder siteAtom atom parent).trans (cell.1 siteAtom strand.serial.2.1)

private theorem retained_bottom_time_ge_on_spliced_cell
    {M : RawIncidence} (hpath : M.LinePathWellFormed)
    (times : Definition73RealAtomTimes M)
    (horder : ∀ parent child, M.Parent parent child → times child < times parent)
    {siteAtom atom : M.Atom} (strand : OStrandAt M siteAtom)
    (retained : atom ≠ siteAtom) {lift edge : M.Edge}
    (incidence : M.EdgeAtAtomOnSide atom .bottom lift)
    (liftMember : lift ∈ strand.edges) (edgeMember : edge ∈ strand.edges)
    {query : ℝ≥0} (cell : query ∈ definition73EdgeTimeCell times edge) :
    (query : ℝ) ≤ times atom := by
  have liftEq : lift = strand.upper := by
    have cases : lift = strand.lower ∨ lift = strand.upper := by
      simpa only [OStrandAt.edges, Finset.mem_insert, Finset.mem_singleton]
        using liftMember
    rcases cases with same | same
    · exact False.elim (retained (hpath.eq_atom_of_edgeAtAtomOnSide
        incidence (by simpa only [same] using strand.serial.1)))
    · exact same
  subst lift
  have cases : edge = strand.lower ∨ edge = strand.upper := by
    simpa only [OStrandAt.edges, Finset.mem_insert, Finset.mem_singleton]
      using edgeMember
  rcases cases with same | same
  · subst edge
    have parent : M.Parent atom siteAtom :=
      ⟨strand.upper,
        hpath.edgeForm_eq_bond_of_bottom_top_incidence incidence strand.serial.2.1,
        incidence, strand.serial.2.1⟩
    exact (cell.2 siteAtom strand.serial.1).trans (horder atom siteAtom parent).le
  · subst edge
    exact cell.2 atom incidence

namespace ODeletion

variable {source target : MoleculeData}

/-- The literal real time of the unique retained source atom. -/
def definition73RealAtomTimesTransport (deletion : ODeletion source target)
    (times : Definition73RealAtomTimes source.incidence) :
    Definition73RealAtomTimes target.incidence :=
  fun atom ↦ times (deletion.atomEquiv.symm atom).1

/-- No atom clock changes under the actual retained-atom naming. -/
theorem definition73RealAtomTimesTransport_atomEquiv
    (deletion : ODeletion source target)
    (times : Definition73RealAtomTimes source.incidence)
    (atom : RetainedODeletionAtom deletion.site) :
    deletion.definition73RealAtomTimesTransport times (deletion.atomEquiv atom) =
      times atom.1 := by
  simp only [definition73RealAtomTimesTransport, Equiv.symm_apply_apply]

/-- Every actual original incidence cell lies in the cell of its exact
deletion edge image. The original strict parent order derives both bounds. -/
theorem definition73EdgeTimeCell_subset_edgeMap
    (deletion : ODeletion source target)
    (times : Definition73RealAtomTimes source.incidence)
    (horder : ∀ parent child, source.incidence.Parent parent child →
      times child < times parent)
    (edge : source.incidence.Edge) :
    definition73EdgeTimeCell times edge ⊆
      definition73EdgeTimeCell (deletion.definition73RealAtomTimesTransport times)
        (deletion.edgeMap edge) := by
  intro query cell
  have hpath := deletion.sourceWellFormed.linePathWellFormed
  constructor
  · intro atom incidence
    obtain ⟨lift, lifted, mapEq⟩ := deletion.exists_edgeAtAtomOnSide_of_target
      atom .top (deletion.edgeMap edge) incidence
    change times (deletion.atomEquiv.symm atom).1 < (query : ℝ)
    rcases (deletion.edgeMap_eq_iff lift edge).mp mapEq with same | first | second
    · subst lift
      exact cell.1 _ lifted
    · exact retained_top_time_lt_on_spliced_cell hpath times horder
        deletion.site.first (deletion.atomEquiv.symm atom).2 lifted first.1 first.2 cell
    · exact retained_top_time_lt_on_spliced_cell hpath times horder
        deletion.site.second (deletion.atomEquiv.symm atom).2 lifted second.1 second.2 cell
  · intro atom incidence
    obtain ⟨lift, lifted, mapEq⟩ := deletion.exists_edgeAtAtomOnSide_of_target
      atom .bottom (deletion.edgeMap edge) incidence
    change (query : ℝ) ≤ times (deletion.atomEquiv.symm atom).1
    rcases (deletion.edgeMap_eq_iff lift edge).mp mapEq with same | first | second
    · subst lift
      exact cell.2 _ lifted
    · exact retained_bottom_time_ge_on_spliced_cell hpath times horder
        deletion.site.first (deletion.atomEquiv.symm atom).2 lifted first.1 first.2 cell
    · exact retained_bottom_time_ge_on_spliced_cell hpath times horder
        deletion.site.second (deletion.atomEquiv.symm atom).2 lifted second.1 second.2 cell

end ODeletion

end

end Boltzmann.Molecule

module

public import Boltzmann.Molecule.OCreationDeletedClusters
public import Boltzmann.Molecule.ODeletionOverlappingSiteClassification

/-!
# Actual O-deletion reflects parents and preserves strict time order

Locked source: arXiv:2408.07818v3, Definitions 3.5 and 3.10,
Definition 7.3(3), equation (7.5), and Remark 7.4(3), printed
pages 27--28 and 64--65. A target parent bond is either an unchanged
source bond or the splice of two source bonds through the deleted O-atom.
Its parent-to-child relation therefore reflects to a nonempty source
parent path, not necessarily a single source parent step.

The proof adapts the private canonical-raw argument in
ODeletionTargetStructuralWellFormed to an actual ODeletion, using the
public inverse incidence reader. On either spliced strand, retained-atom
inequality and same-side uniqueness determine the genuine upper/lower
incidences. Their opposite sides establish the actual source bond forms.
No target parent-path or ordering premise is introduced.

The transported times are literally the source times at the inverse
retained-atom names. They may be any real numbers; no layer, positivity,
injectivity, phase, regular-contact, fullness or horizon premise is used.
This does not yet prove time-cell inclusion, trajectory preservation,
prescribed dynamics, a measure identity or Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletion

open Classical

noncomputable section

variable {source target : MoleculeData}

/-- Every actual target parent step reflects to a nonempty original
parent path under the certified inverse retained-atom map. -/
theorem parent_transGen_source (deletion : ODeletion source target)
    {parent child : target.incidence.Atom}
    (hparent : target.incidence.Parent parent child) :
    Relation.TransGen source.incidence.Parent
      (deletion.atomEquiv.symm parent).1
      (deletion.atomEquiv.symm child).1 := by
  have hpath := deletion.sourceWellFormed.linePathWellFormed
  rcases hparent with ⟨targetEdge, targetVia⟩
  obtain ⟨bottomLift, bottom, bottomMap⟩ :=
    deletion.exists_edgeAtAtomOnSide_of_target parent .bottom targetEdge targetVia.2.1
  obtain ⟨topLift, top, topMap⟩ :=
    deletion.exists_edgeAtAtomOnSide_of_target child .top targetEdge targetVia.2.2
  have strandPath (strand : OStrandAt source.incidence deletion.site.atom)
      (bottomMember : bottomLift ∈ strand.edges)
      (topMember : topLift ∈ strand.edges) :
      Relation.TransGen source.incidence.Parent
        (deletion.atomEquiv.symm parent).1
        (deletion.atomEquiv.symm child).1 := by
    have bottomCases : bottomLift = strand.lower ∨ bottomLift = strand.upper := by
      simpa only [OStrandAt.edges, Finset.mem_insert, Finset.mem_singleton] using bottomMember
    have topCases : topLift = strand.lower ∨ topLift = strand.upper := by
      simpa only [OStrandAt.edges, Finset.mem_insert, Finset.mem_singleton] using topMember
    have bottomEq : bottomLift = strand.upper := by
      rcases bottomCases with equal | equal
      · exfalso
        have atomEq : (deletion.atomEquiv.symm parent).1 = deletion.site.atom :=
          hpath.eq_atom_of_edgeAtAtomOnSide bottom (by
            simpa only [equal] using strand.serial.1)
        exact (deletion.atomEquiv.symm parent).2 atomEq
      · exact equal
    have topEq : topLift = strand.lower := by
      rcases topCases with equal | equal
      · exact equal
      · exfalso
        have atomEq : (deletion.atomEquiv.symm child).1 = deletion.site.atom :=
          hpath.eq_atom_of_edgeAtAtomOnSide top (by
            simpa only [equal] using strand.serial.2.1)
        exact (deletion.atomEquiv.symm child).2 atomEq
    have upperBottom : source.incidence.EdgeAtAtomOnSide
        (deletion.atomEquiv.symm parent).1 .bottom strand.upper := by
      simpa only [bottomEq] using bottom
    have lowerTop : source.incidence.EdgeAtAtomOnSide
        (deletion.atomEquiv.symm child).1 .top strand.lower := by
      simpa only [topEq] using top
    have parentToSite : source.incidence.Parent
        (deletion.atomEquiv.symm parent).1 deletion.site.atom :=
      ⟨strand.upper,
        hpath.edgeForm_eq_bond_of_bottom_top_incidence upperBottom strand.serial.2.1,
        upperBottom, strand.serial.2.1⟩
    have siteToChild : source.incidence.Parent
        deletion.site.atom (deletion.atomEquiv.symm child).1 :=
      ⟨strand.lower,
        hpath.edgeForm_eq_bond_of_bottom_top_incidence strand.serial.1 lowerTop,
        strand.serial.1, lowerTop⟩
    exact (Relation.TransGen.single parentToSite).trans
      (Relation.TransGen.single siteToChild)
  rcases (deletion.edgeMap_eq_iff bottomLift topLift).mp
      (bottomMap.trans topMap.symm) with same | first | second
  · subst topLift
    exact Relation.TransGen.single
      ⟨bottomLift, hpath.edgeForm_eq_bond_of_bottom_top_incidence bottom top, bottom, top⟩
  · exact strandPath deletion.site.first first.1 first.2
  · exact strandPath deletion.site.second second.1 second.2

/-- Strict original parent-time order gives strict target order for the
literal inverse-atom time reader; a splice uses transitivity of strict order. -/
theorem strictParentOrder_atomEquiv_symm (deletion : ODeletion source target)
    (times : source.incidence.Atom → ℝ)
    (horder : ∀ parent child, source.incidence.Parent parent child →
      times child < times parent) :
    ∀ parent child, target.incidence.Parent parent child →
      times (deletion.atomEquiv.symm child).1 <
        times (deletion.atomEquiv.symm parent).1 := by
  intro parent child hparent
  have pathOrder : ∀ {upper lower : source.incidence.Atom},
      Relation.TransGen source.incidence.Parent upper lower → times lower < times upper := by
    intro upper lower path
    induction path using Relation.TransGen.trans_induction_on with
    | single step => exact horder _ _ step
    | trans _ _ first second => exact lt_trans second first
  exact pathOrder (deletion.parent_transGen_source hparent)

end

end Boltzmann.Molecule.ODeletion

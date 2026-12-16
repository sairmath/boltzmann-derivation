module

public import Boltzmann.Molecule.ComponentRestrictionCanonicalRealization
public import Boltzmann.Molecule.ComponentRestrictionDeletedClusters

/-!
# An actual selected O-deletion site in a component restriction

A whole-component restriction retaining a specified O-atom retains every
edge incident to it. The supplied O-deletion site's two oriented strands,
exhaustive side fibers, four distinct edge identities, and distinct particle
lines therefore transport through the actual restriction realization.

The canonical specialization constructs the site from only the original
well-formed molecule, the selected complete-component union, the supplied
site, and its actual atom membership. The original site is not replaced by
an independently chosen automatic site. Literal inverse readers recover its
atom and all four edges, and the full removed-edge finset is recovered.

This is the source-site leg of the inside-site branch. It does not claim
that any supplied global deletion target restricts to the local deletion
target, and it neither adds splice admissibility nor asserts the full
surgery/restriction square. The restriction remains one complete union,
with its existing exact internal initial-link carrier unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical
open ComponentRestrictionConstruction

noncomputable section

variable {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}

/-- Transport one actual oriented strand at a selected atom. Its two edges
are retained by proved whole-component incidence closure; seriality uses
the exact port, edge and line commuting laws of the realization. -/
def OStrandAt.mapOfComponentRestriction
    (realization : ComponentRestrictionRealization source target components)
    {atom : source.incidence.Atom} (strand : OStrandAt source.incidence atom)
    (hatom : atom ∈ source.atomsInMoleculeComponents components) :
    OStrandAt target.incidence (realization.atomEquiv ⟨atom, hatom⟩) where
  lower := realization.edgeEquiv
    ⟨strand.lower, realization.edge_mem_of_atom_mem hatom strand.serial.1⟩
  upper := realization.edgeEquiv
    ⟨strand.upper, realization.edge_mem_of_atom_mem hatom strand.serial.2.1⟩
  serial := (realization.serialAt_iff ⟨atom, hatom⟩
    ⟨strand.lower, realization.edge_mem_of_atom_mem hatom strand.serial.1⟩
    ⟨strand.upper, realization.edge_mem_of_atom_mem hatom strand.serial.2.1⟩).mpr
      strand.serial

/-- A supplied selected O-site induces an exact site in the actual component
restriction, with the same ordered pair of oriented strands. -/
def ODeletionSite.mapOfComponentRestriction
    (realization : ComponentRestrictionRealization source target components)
    (site : ODeletionSite source.incidence)
    (hselected : site.atom ∈ source.atomsInMoleculeComponents components) :
    ODeletionSite target.incidence := by
  let firstStrand := site.first.mapOfComponentRestriction realization hselected
  let secondStrand := site.second.mapOfComponentRestriction realization hselected
  have firstLower_ne_firstUpper : firstStrand.lower ≠ firstStrand.upper := by
    intro heq
    apply site.first_lower_ne_first_upper
    exact congrArg Subtype.val (realization.edgeEquiv.injective heq)
  have firstLower_ne_secondLower : firstStrand.lower ≠ secondStrand.lower := by
    intro heq
    apply site.first_lower_ne_second_lower
    exact congrArg Subtype.val (realization.edgeEquiv.injective heq)
  have firstLower_ne_secondUpper : firstStrand.lower ≠ secondStrand.upper := by
    intro heq
    apply site.first_lower_ne_second_upper
    exact congrArg Subtype.val (realization.edgeEquiv.injective heq)
  have firstUpper_ne_secondLower : firstStrand.upper ≠ secondStrand.lower := by
    intro heq
    apply site.first_upper_ne_second_lower
    exact congrArg Subtype.val (realization.edgeEquiv.injective heq)
  have firstUpper_ne_secondUpper : firstStrand.upper ≠ secondStrand.upper := by
    intro heq
    apply site.first_upper_ne_second_upper
    exact congrArg Subtype.val (realization.edgeEquiv.injective heq)
  have secondLower_ne_secondUpper : secondStrand.lower ≠ secondStrand.upper := by
    intro heq
    apply site.second_lower_ne_second_upper
    exact congrArg Subtype.val (realization.edgeEquiv.injective heq)
  exact {
    atom := realization.atomEquiv ⟨site.atom, hselected⟩
    isO := (realization.atomKind_map ⟨site.atom, hselected⟩).trans site.isO
    first := firstStrand
    second := secondStrand
    bottom_edges := by
      intro edge
      constructor
      · intro hincidence
        let sourceEdge := realization.edgeEquiv.symm edge
        have hsource : source.incidence.EdgeAtAtomOnSide
            site.atom .bottom sourceEdge.1 := by
          apply (realization.edgeAtAtomOnSide_iff
            ⟨site.atom, hselected⟩ .bottom sourceEdge).mp
          simpa only [sourceEdge, Equiv.apply_symm_apply] using hincidence
        rcases (site.bottom_edges sourceEdge.1).mp hsource with hfirst | hsecond
        · have heq : sourceEdge =
              (⟨site.first.lower, realization.edge_mem_of_atom_mem
                hselected site.first.serial.1⟩ : ComponentRestrictionEdge source components) :=
            Subtype.ext hfirst
          exact Or.inl ((realization.edgeEquiv.apply_symm_apply edge).symm.trans
            (congrArg realization.edgeEquiv heq))
        · have heq : sourceEdge =
              (⟨site.second.lower, realization.edge_mem_of_atom_mem
                hselected site.second.serial.1⟩ : ComponentRestrictionEdge source components) :=
            Subtype.ext hsecond
          exact Or.inr ((realization.edgeEquiv.apply_symm_apply edge).symm.trans
            (congrArg realization.edgeEquiv heq))
      · rintro (rfl | rfl)
        · exact firstStrand.serial.1
        · exact secondStrand.serial.1
    top_edges := by
      intro edge
      constructor
      · intro hincidence
        let sourceEdge := realization.edgeEquiv.symm edge
        have hsource : source.incidence.EdgeAtAtomOnSide
            site.atom .top sourceEdge.1 := by
          apply (realization.edgeAtAtomOnSide_iff
            ⟨site.atom, hselected⟩ .top sourceEdge).mp
          simpa only [sourceEdge, Equiv.apply_symm_apply] using hincidence
        rcases (site.top_edges sourceEdge.1).mp hsource with hfirst | hsecond
        · have heq : sourceEdge =
              (⟨site.first.upper, realization.edge_mem_of_atom_mem
                hselected site.first.serial.2.1⟩ : ComponentRestrictionEdge source components) :=
            Subtype.ext hfirst
          exact Or.inl ((realization.edgeEquiv.apply_symm_apply edge).symm.trans
            (congrArg realization.edgeEquiv heq))
        · have heq : sourceEdge =
              (⟨site.second.upper, realization.edge_mem_of_atom_mem
                hselected site.second.serial.2.1⟩ : ComponentRestrictionEdge source components) :=
            Subtype.ext hsecond
          exact Or.inr ((realization.edgeEquiv.apply_symm_apply edge).symm.trans
            (congrArg realization.edgeEquiv heq))
      · rintro (rfl | rfl)
        · exact firstStrand.serial.2.1
        · exact secondStrand.serial.2.1
    four_edges := by
      simp [firstLower_ne_firstUpper, firstLower_ne_secondLower,
        firstLower_ne_secondUpper, firstUpper_ne_secondLower,
        firstUpper_ne_secondUpper, secondLower_ne_secondUpper]
    distinct_lines := by
      intro heq
      apply site.distinct_lines
      change target.incidence.lineOfEdge (realization.edgeEquiv
          ⟨site.first.lower, realization.edge_mem_of_atom_mem
            hselected site.first.serial.1⟩) =
        target.incidence.lineOfEdge (realization.edgeEquiv
          ⟨site.second.lower, realization.edge_mem_of_atom_mem
            hselected site.second.serial.1⟩) at heq
      rw [realization.lineOfEdge_map, realization.lineOfEdge_map] at heq
      exact congrArg Subtype.val (realization.lineEquiv.injective heq)
  }

/-- The transported atom decodes to the literal original site atom. -/
@[simp]
theorem ODeletionSite.mapOfComponentRestriction_atom_source
    (realization : ComponentRestrictionRealization source target components)
    (site : ODeletionSite source.incidence)
    (hselected : site.atom ∈ source.atomsInMoleculeComponents components) :
    (realization.atomEquiv.symm
      (site.mapOfComponentRestriction realization hselected).atom).1 = site.atom := by
  change (realization.atomEquiv.symm
    (realization.atomEquiv ⟨site.atom, hselected⟩)).1 = site.atom
  rw [realization.atomEquiv.symm_apply_apply]

/-- The first lower edge decodes to its literal original identity. -/
@[simp]
theorem ODeletionSite.mapOfComponentRestriction_first_lower_source
    (realization : ComponentRestrictionRealization source target components)
    (site : ODeletionSite source.incidence)
    (hselected : site.atom ∈ source.atomsInMoleculeComponents components) :
    (realization.edgeEquiv.symm
      (site.mapOfComponentRestriction realization hselected).first.lower).1 =
      site.first.lower := by
  change (realization.edgeEquiv.symm (realization.edgeEquiv
    ⟨site.first.lower, realization.edge_mem_of_atom_mem
      hselected site.first.serial.1⟩)).1 = site.first.lower
  rw [realization.edgeEquiv.symm_apply_apply]

/-- The first upper edge decodes to its literal original identity. -/
@[simp]
theorem ODeletionSite.mapOfComponentRestriction_first_upper_source
    (realization : ComponentRestrictionRealization source target components)
    (site : ODeletionSite source.incidence)
    (hselected : site.atom ∈ source.atomsInMoleculeComponents components) :
    (realization.edgeEquiv.symm
      (site.mapOfComponentRestriction realization hselected).first.upper).1 =
      site.first.upper := by
  change (realization.edgeEquiv.symm (realization.edgeEquiv
    ⟨site.first.upper, realization.edge_mem_of_atom_mem
      hselected site.first.serial.2.1⟩)).1 = site.first.upper
  rw [realization.edgeEquiv.symm_apply_apply]

/-- The second lower edge decodes to its literal original identity. -/
@[simp]
theorem ODeletionSite.mapOfComponentRestriction_second_lower_source
    (realization : ComponentRestrictionRealization source target components)
    (site : ODeletionSite source.incidence)
    (hselected : site.atom ∈ source.atomsInMoleculeComponents components) :
    (realization.edgeEquiv.symm
      (site.mapOfComponentRestriction realization hselected).second.lower).1 =
      site.second.lower := by
  change (realization.edgeEquiv.symm (realization.edgeEquiv
    ⟨site.second.lower, realization.edge_mem_of_atom_mem
      hselected site.second.serial.1⟩)).1 = site.second.lower
  rw [realization.edgeEquiv.symm_apply_apply]

/-- The second upper edge decodes to its literal original identity. -/
@[simp]
theorem ODeletionSite.mapOfComponentRestriction_second_upper_source
    (realization : ComponentRestrictionRealization source target components)
    (site : ODeletionSite source.incidence)
    (hselected : site.atom ∈ source.atomsInMoleculeComponents components) :
    (realization.edgeEquiv.symm
      (site.mapOfComponentRestriction realization hselected).second.upper).1 =
      site.second.upper := by
  change (realization.edgeEquiv.symm (realization.edgeEquiv
    ⟨site.second.upper, realization.edge_mem_of_atom_mem
      hselected site.second.serial.2.1⟩)).1 = site.second.upper
  rw [realization.edgeEquiv.symm_apply_apply]

/-- The complete four-edge removed set is recovered by the actual inverse
edge reader, not merely by its cardinality. -/
theorem ODeletionSite.mapOfComponentRestriction_removedEdges_source
    (realization : ComponentRestrictionRealization source target components)
    (site : ODeletionSite source.incidence)
    (hselected : site.atom ∈ source.atomsInMoleculeComponents components) :
    (site.mapOfComponentRestriction realization hselected).removedEdges.image
        (fun edge => (realization.edgeEquiv.symm edge).1) = site.removedEdges := by
  simp only [ODeletionSite.removedEdges, Finset.image_insert, Finset.image_singleton,
    site.mapOfComponentRestriction_first_lower_source realization hselected,
    site.mapOfComponentRestriction_first_upper_source realization hselected,
    site.mapOfComponentRestriction_second_lower_source realization hselected,
    site.mapOfComponentRestriction_second_upper_source realization hselected]

/-- The actual canonical component restriction has the transported supplied
site whenever that atom lies in the selected original union. No target
restriction realization or new abstract deletion-site premise is assumed. -/
def ODeletionSite.canonicalComponentRestriction
    {source : MoleculeData} (site : ODeletionSite source.incidence)
    (hsource : source.WellFormed)
    (components : Finset source.incidence.MoleculeComponent)
    (hselected : source.AtomInMoleculeComponents components site.atom) :
    ODeletionSite
      (componentRestrictionData source hsource components).incidence :=
  site.mapOfComponentRestriction
    (canonicalComponentRestrictionRealization hsource components)
    ((source.mem_atomsInMoleculeComponents_iff components site.atom).mpr hselected)

end

end Boltzmann.Molecule

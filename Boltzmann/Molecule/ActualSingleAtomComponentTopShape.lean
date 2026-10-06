module

public import Boltzmann.Molecule.ActualSingleAtomComponentBottomShape

/-!
# The original top carrier of a complete singleton component


Locked Definition8.11(1), printed71, and Proposition9.1(1), printed75--77.
This is the top-side carrier required by the already proved actual
retained-top source and its native ALL-fixed chart. The canonical complete
component inherits well-formedness. Its sole actual atom rules out bonds
by parent acyclicity and excludes empty spectators through the existing
atom-bearing component theorem. Thus ANY genuine presentation exhausts
the original top ends by its two top slots, without a top-shape premise.

No reversal of the graph, flags, labels, phases or clocks is performed.
Unselected source components, including isolated empty edges, remain
unchanged. This is a finite-carrier theorem, not a new source law,
source symmetry, physical Delta identity or whole Proposition9.1 claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSingleAtomComponentTopShape

open Classical

noncomputable section

/-- Every original top end of the actual singleton component is one of
the two literal top slots, with all structural hypotheses derived. -/
theorem canonical_singleton_top_shape
    (source : MoleculeData) (wellFormed : source.WellFormed)
    (component : source.incidence.MoleculeComponent)
    (one : (componentRestrictionData source wellFormed {component}).incidence.atomCount = 1)
    (atom : (componentRestrictionData source wellFormed {component}).incidence.Atom)
    (presentation :
      (componentRestrictionData source wellFormed {component}).incidence.Definition73AtomBranchPresentation atom)
    (edge : (componentRestrictionData source wellFormed {component}).incidence.Edge) :
    (componentRestrictionData source wellFormed {component}).incidence.IsTopEnd edge ↔
      edge = presentation.topEdgeAtSlot 0 ∨ edge = presentation.topEdgeAtSlot 1 := by
  let target := componentRestrictionData source wellFormed {component}
  have targetWellFormed : target.WellFormed :=
    ComponentRestrictionConstruction.canonicalRestrictionWellFormed wellFormed {component}
  have hasAtom : (source.incidence.moleculeComponentAtoms component).Nonempty := by
    let realization :=
      ComponentRestrictionConstruction.canonicalComponentRestrictionRealization
        wellFormed {component}
    let retained := realization.atomEquiv.symm atom
    obtain ⟨anchor, side, selected, incidence⟩ :=
      (source.mem_atomsInMoleculeComponents_iff {component} retained.1).mp retained.2
    refine ⟨retained.1, (source.incidence.mem_moleculeComponentAtoms component retained.1).mpr
      ⟨anchor, side, ?_, incidence⟩⟩
    change source.incidence.moleculeComponentOfEdge anchor ∈ {component} at selected
    exact Finset.mem_singleton.mp selected
  have noEmpty := AtomBearingComponentNoEmpty.canonical_singleton_has_no_empty_edge
    source wellFormed component hasAtom
  have cardinal : Fintype.card target.incidence.Atom = 1 := by
    simpa only [Identity.card] using one
  obtain ⟨_chosen, unique⟩ := Fintype.card_eq_one_iff.mp cardinal
  have onlyAtom (other : target.incidence.Atom) : other = atom :=
    (unique other).trans (unique atom).symm
  have notBond (other : target.incidence.Edge) : target.incidence.edgeForm other ≠ .bond := by
    intro form
    let bond : target.incidence.BondEdge := ⟨other, form⟩
    have parent : target.incidence.Parent
        (targetWellFormed.linePathWellFormed.bondOrientation.parentAtom bond)
        (targetWellFormed.linePathWellFormed.bondOrientation.childAtom bond) :=
      ⟨other, targetWellFormed.linePathWellFormed.bondOrientation.parentVia_endpoints bond⟩
    exact targetWellFormed.parentAcyclic.parent_ne parent
      ((onlyAtom _).trans (onlyAtom _).symm)
  have endMember (other : target.incidence.Edge) : other ∈ target.incidence.endEdges := by
    rw [target.incidence.mem_endEdges]
    cases form : target.incidence.edgeForm other with
    | bond => exact False.elim (notBond other form)
    | nonemptyEnd status => cases status <;> simp
    | emptyEnd => simp
  constructor
  · intro top
    rcases ((target.incidence.isTopEnd_iff edge).mp top).2 with empty | ⟨port, member, side⟩
    · exact False.elim (noEmpty edge empty)
    · have portMember := (target.incidence.mem_topPortsAt atom port).mpr ⟨onlyAtom _, side⟩
      have incident := (target.incidence.mem_portsOfEdge edge port).mp member
      rcases presentation.top_exhaustive port portMember with first | second
      · exact Or.inl (incident.symm.trans (congrArg target.incidence.portEdge first))
      · exact Or.inr (incident.symm.trans (congrArg target.incidence.portEdge second))
  · rintro (rfl | rfl)
    · exact (target.incidence.isTopEnd_iff _).mpr
        ⟨endMember _, Or.inr ⟨presentation.topPortAtSlot 0,
          (target.incidence.mem_portsOfEdge _ _).mpr rfl,
          ((target.incidence.mem_topPortsAt atom _).mp (presentation.topPortAtSlot_mem 0)).2⟩⟩
    · exact (target.incidence.isTopEnd_iff _).mpr
        ⟨endMember _, Or.inr ⟨presentation.topPortAtSlot 1,
          (target.incidence.mem_portsOfEdge _ _).mpr rfl,
          ((target.incidence.mem_topPortsAt atom _).mp (presentation.topPortAtSlot_mem 1)).2⟩⟩

end

end Boltzmann.Molecule.ActualSingleAtomComponentTopShape

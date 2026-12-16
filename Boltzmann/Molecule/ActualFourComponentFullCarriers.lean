module

public import Boltzmann.Molecule.ActualSingleAtomComponentBottomShape
public import Boltzmann.Molecule.ActualSingleAtomComponentTopShape
public import Boltzmann.Molecule.Cutting.Elementary
public import Boltzmann.Molecule.Definition73AtomLinearization

/-!
# Fullness and literal end carriers of an actual whole-{4} component


Locked Definition8.11(3), printed71, and Proposition9.1(3), (9.6)--(9.7),
printed75--77. The whole-{4} predicate gives one atom of degree four.
Original degree plus fixed-port cardinality equals four, hence there
are no fixed ports. Nonempty-end arity then excludes every fixed edge.
Fullness is therefore PROVED from the original predicate, not added as
an assumption or obtained by changing any fixed flag.

An actual presentation family comes from inherited well-formedness;
both original end carriers come from the singleton complete-component
theorems. Only this actual atom-bearing component has no empty spectators.
Other original components, including isolated empty edges, are retained.
This supplies the structural premises of the existing full one-atom
angular integral, without asserting its analytic bound or physical Delta.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFourComponentFullCarriers

open Classical

noncomputable section

/-- Fullness, singleton count and both original end carriers follow from
the actual complete component's whole-{4} shape; none is a premise. -/
theorem exists_full_family_and_original_carriers
    (source : MoleculeData) (wellFormed : source.WellFormed)
    (component : source.incidence.MoleculeComponent)
    (schedule :
      (componentRestrictionData source wellFormed {component}).incidence.Definition73AtomLinearization)
    (shape : (componentRestrictionData source wellFormed {component}).incidence.PieceIsFour
      Finset.univ Finset.univ) :
    let target := componentRestrictionData source wellFormed {component}
    target.incidence.IsFull ∧
      ∃ one : target.incidence.atomCount = 1,
        let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
        ∃ presentations : target.incidence.Definition73AtomBranchPresentationFamily,
          (∀ edge : target.incidence.Edge, target.incidence.IsBottomEnd edge ↔
            edge = (presentations atom).bottomEdgeAtSlot 0 ∨
              edge = (presentations atom).bottomEdgeAtSlot 1) ∧
          (∀ edge : target.incidence.Edge, target.incidence.IsTopEnd edge ↔
            edge = (presentations atom).topEdgeAtSlot 0 ∨
              edge = (presentations atom).topEdgeAtSlot 1) := by
  classical
  let target := componentRestrictionData source wellFormed {component}
  have targetWellFormed : target.WellFormed :=
    ComponentRestrictionConstruction.canonicalRestrictionWellFormed wellFormed {component}
  obtain ⟨chosen, allAtoms, degree⟩ := shape
  have cardinal : Fintype.card target.incidence.Atom = 1 := by
    rw [← Finset.card_univ, allAtoms, Finset.card_singleton]
  have one : target.incidence.atomCount = 1 := by
    simpa only [Identity.card] using cardinal
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  obtain ⟨_chosen, unique⟩ := Fintype.card_eq_one_iff.mp cardinal
  have onlyAtom (other : target.incidence.Atom) : other = atom :=
    (unique other).trans (unique atom).symm
  have actualDegree : target.incidence.pieceDegree Finset.univ Finset.univ atom = 4 := by
    simpa only [onlyAtom chosen] using degree
  have balance := target.incidence.pieceDegree_add_card_fixedPiecePortsAt
    targetWellFormed.atomsHaveTwoTopPorts targetWellFormed.atomsHaveTwoBottomPorts
    Finset.univ Finset.univ atom
  have emptyFixedPorts :
      target.incidence.fixedPiecePortsAt Finset.univ Finset.univ atom = ∅ := by
    apply Finset.card_eq_zero.mp
    omega
  have full : target.incidence.IsFull := by
    apply target.incidence.isFull_iff_no_fixedEnd.mpr
    intro edge fixed
    have arity := targetWellFormed.linePathWellFormed.nonemptyEndArity edge .fixed fixed
    obtain ⟨port, member⟩ := Finset.card_pos.mp
      (by omega : 0 < (target.incidence.portsOfEdge edge).card)
    have edgeRead := (target.incidence.mem_portsOfEdge edge port).mp member
    have portFixed : port ∈ target.incidence.fixedPiecePortsAt Finset.univ Finset.univ atom := by
      rw [target.incidence.mem_fixedPiecePortsAt,
        target.incidence.piecePortForm_of_inside (target.incidence.segmentIntact_univ _)
          (target.incidence.segmentIntact_univ _)]
      exact ⟨onlyAtom _, by rw [edgeRead]; exact fixed⟩
    rw [emptyFixedPorts] at portFixed
    exact Finset.notMem_empty port portFixed
  let presentations : target.incidence.Definition73AtomBranchPresentationFamily := fun other =>
    (RawIncidence.Definition73AtomBranchPresentation.nonempty target.incidence
      targetWellFormed.linePathWellFormed targetWellFormed.atomsHaveTwoBottomPorts other).some
  refine ⟨full, one, presentations, ?_, ?_⟩
  · intro edge
    exact ActualSingleAtomComponentBottomShape.canonical_singleton_bottom_shape
      source wellFormed component one atom (presentations atom) edge
  · intro edge
    exact ActualSingleAtomComponentTopShape.canonical_singleton_top_shape
      source wellFormed component one atom (presentations atom) edge

end

end Boltzmann.Molecule.ActualFourComponentFullCarriers

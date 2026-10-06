module

public import Boltzmann.Molecule.Section14DescendantTreeGeometry
public import Boltzmann.Molecule.Section14TreeFreeTopCoordinates
public import Boltzmann.Molecule.Section14CanonicalPresentations

/-!
# Equation (14.7) on the original Section 14 tree

Construct the phase chart after the paper's root-end convention. The
original root incidence, zero recollision number and complete descendant
tree supply the forest, the unique fixed top and the required particle
count internally. The codomain is the existing complementary-top carrier
of the actually decorated original molecule.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

open Classical MeasureTheory RetainedFixedTopDisintegration

noncomputable section

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)
  (allDescendants : M.data.incidence.descendantsOf
    (M.section14RootAtom uniqueRoot connected hasAtom) = Finset.univ)
  (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)

private def rootPort : M.data.incidence.Port :=
  Classical.choose (M.section14RootAtom_spec uniqueRoot connected hasAtom).1

private theorem rootPort_spec :
    rootPort M uniqueRoot connected hasAtom ∈ M.data.incidence.topPortsAt
      (M.section14RootAtom uniqueRoot connected hasAtom) ∧
    M.data.incidence.portEdge (rootPort M uniqueRoot connected hasAtom) =
      (M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine uniqueRoot)).1 :=
  Classical.choose_spec (M.section14RootAtom_spec uniqueRoot connected hasAtom).1

include allDescendants rhoZero in
private theorem boundaryForest :
    (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.NoBondCycle :=
  M.section14RootBoundary_forest uniqueRoot connected hasAtom
    (M.data.incidence.section14_descendantTree_forest M.wellFormed.linePathWellFormed
      (M.section14RootAtom uniqueRoot connected hasAtom) allDescendants rhoZero)

private theorem rootFixed :
    (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.edgeForm
      (M.data.incidence.portEdge (rootPort M uniqueRoot connected hasAtom)) = .nonemptyEnd .fixed :=
  (M.section14RootBoundary_fixed_iff uniqueRoot connected hasAtom _).mpr
    (rootPort_spec M uniqueRoot connected hasAtom).2

private theorem uniqueFixed (edge : M.data.incidence.Edge)
    (fixed : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.edgeForm edge =
      .nonemptyEnd .fixed) :
    edge = M.data.incidence.portEdge (rootPort M uniqueRoot connected hasAtom) :=
  ((M.section14RootBoundary_fixed_iff uniqueRoot connected hasAtom edge).mp fixed).trans
    (rootPort_spec M uniqueRoot connected hasAtom).2.symm

/-- Actual original atoms enumerate all free top coordinates, after
constructing the paper's boundary convention from the original tree. -/
def section14OriginalTreeFreeTopLineEquiv :
    M.data.incidence.Atom ≃ ComplementTopLine
      (M.section14RootBoundary uniqueRoot connected hasAtom).wellFormed.linePathWellFormed :=
  let B := M.section14RootBoundary uniqueRoot connected hasAtom
  B.data.incidence.section14TreeFreeTopLineEquiv B.wellFormed.linePathWellFormed
    B.wellFormed.parentAcyclic (boundaryForest M uniqueRoot connected hasAtom allDescendants rhoZero)
    B.section14CanonicalPresentations (M.section14RootAtom uniqueRoot connected hasAtom)
    (M.section14RootBoundary_allDescendants uniqueRoot connected hasAtom _ allDescendants)
    (rootPort M uniqueRoot connected hasAtom) (rootPort_spec M uniqueRoot connected hasAtom).1
    (rootFixed M uniqueRoot connected hasAtom) (uniqueFixed M uniqueRoot connected hasAtom)
    (section14_tree_particle_count M (M.section14RootLine uniqueRoot) connected rhoZero)

/-- Each coordinate is the free top incident to its original indexing
atom, not an arbitrary enumeration of the complementary carrier. -/
theorem section14OriginalTreeFreeTopLineEquiv_top_at_atom (atom : M.data.incidence.Atom) :
    (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.EdgeAtAtomOnSide atom .top
      (((M.section14RootBoundary uniqueRoot connected hasAtom).wellFormed.lineEndWellFormed.topEndOf
        ((M.section14OriginalTreeFreeTopLineEquiv uniqueRoot connected hasAtom allDescendants rhoZero) atom).1).1) := by
  let B := M.section14RootBoundary uniqueRoot connected hasAtom
  exact B.data.incidence.section14TreeFreeTopLineEquiv_top_at_atom B.wellFormed.linePathWellFormed
    B.wellFormed.parentAcyclic (boundaryForest M uniqueRoot connected hasAtom allDescendants rhoZero)
    B.section14CanonicalPresentations (M.section14RootAtom uniqueRoot connected hasAtom)
    (M.section14RootBoundary_allDescendants uniqueRoot connected hasAtom _ allDescendants)
    (rootPort M uniqueRoot connected hasAtom) (rootPort_spec M uniqueRoot connected hasAtom).1
    (rootFixed M uniqueRoot connected hasAtom) (uniqueFixed M uniqueRoot connected hasAtom)
    (section14_tree_particle_count M (M.section14RootLine uniqueRoot) connected rhoZero) atom

/-- The actual one-free-top-per-atom phase chart in (14.7). -/
def section14OriginalTreeFreeTopPhaseEquiv (d : ℕ) :
    (M.data.incidence.Atom → PhasePoint d) ≃ᵐ ComplementTopPhase d
      (M.section14RootBoundary uniqueRoot connected hasAtom).wellFormed.linePathWellFormed :=
  MeasurableEquiv.piCongrLeft (fun _ => PhasePoint d)
    (M.section14OriginalTreeFreeTopLineEquiv uniqueRoot connected hasAtom allDescendants rhoZero)

/-- All actual free top phase variables are integrated exactly once with
native volume and coefficient one, keeping the original root phase fixed. -/
theorem measurePreserving_section14OriginalTreeFreeTopPhaseEquiv (d : ℕ) :
    MeasurePreserving
      (M.section14OriginalTreeFreeTopPhaseEquiv uniqueRoot connected hasAtom allDescendants rhoZero d)
      (volume : Measure (M.data.incidence.Atom → PhasePoint d))
      (volume : Measure (ComplementTopPhase d
        (M.section14RootBoundary uniqueRoot connected hasAtom).wellFormed.linePathWellFormed)) :=
  volume_measurePreserving_piCongrLeft (fun _ => PhasePoint d)
    (M.section14OriginalTreeFreeTopLineEquiv uniqueRoot connected hasAtom allDescendants rhoZero)

/-- The actual complementary-top integral can be evaluated in the
paper's atom-indexed coordinates for every real test function. -/
theorem section14OriginalTreeFreeTopPhaseEquiv_integral (d : ℕ)
    (Q : ComplementTopPhase d
      (M.section14RootBoundary uniqueRoot connected hasAtom).wellFormed.linePathWellFormed → ℝ) :
    (∫ free, Q (M.section14OriginalTreeFreeTopPhaseEquiv
      uniqueRoot connected hasAtom allDescendants rhoZero d free)) = ∫ free, Q free :=
  (M.measurePreserving_section14OriginalTreeFreeTopPhaseEquiv
    uniqueRoot connected hasAtom allDescendants rhoZero d).integral_comp'
      Q

end

end Boltzmann.Molecule.LabeledMolecule

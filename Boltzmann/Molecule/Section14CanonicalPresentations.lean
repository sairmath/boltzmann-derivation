module

public import Boltzmann.Molecule.Section14CanonicalShapeTransport
public import Boltzmann.Molecule.Definition73IncidenceIsoRegularState
public import Boltzmann.Molecule.Section14TwistStateIntegral

/-!
# Proposition 14.2: natural ordered original branch presentations

Number actual ports in one representative of the existing unpointed shape
class and pull that order to the original molecule. Rooted port rigidity
proves naturality. Order the two original bottom ports by these distinct
indices, retaining the actual serial top partners. The proved direct-or-
simultaneous-swap dichotomy gives uniqueness, so the resulting original
presentations commute with both labeled isomorphisms and C/O twists.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical

noncomputable section

private def portRankAt (M : LabeledMolecule) (shapeClass : Quotient labeledMoleculeSetoid)
    (same : M.section14ShapeClass = shapeClass) (port : M.data.incidence.Port) : ℕ :=
  (Fintype.equivFin shapeClass.out.data.incidence.Port
    ((M.section14ShapeIsoTo shapeClass same).dataIso.incidenceIso.portEquiv port)).val

/-- A distinct index for each actual port, from the original shape class. -/
def LabeledMolecule.section14PortRank (M : LabeledMolecule) (port : M.data.incidence.Port) : ℕ :=
  portRankAt M M.section14ShapeClass rfl port

private theorem portRankAt_eq (M : LabeledMolecule) (shapeClass : Quotient labeledMoleculeSetoid)
    (same : M.section14ShapeClass = shapeClass) (port : M.data.incidence.Port) :
    portRankAt M shapeClass same port = M.section14PortRank port := by
  subst shapeClass
  rfl

/-- Distinct original ports have distinct canonical indices. -/
theorem LabeledMolecule.section14PortRank_injective (M : LabeledMolecule) :
    Function.Injective M.section14PortRank := by
  intro first second equal
  apply (M.section14ShapeIsoTo M.section14ShapeClass rfl).dataIso.incidenceIso.portEquiv.injective
  apply (Fintype.equivFin _).injective
  exact Fin.ext equal

/-- Every port index is unchanged by an original atom-kind switch. -/
theorem LabeledMolecule.section14PortRank_twist_eq (M : LabeledMolecule)
    (current : M.data.incidence.Atom) (port : M.data.incidence.Port) :
    (M.section14TwistAt current).section14PortRank port = M.section14PortRank port := rfl

/-- Original rooted isomorphisms preserve the canonical port indices. -/
theorem LabeledMoleculeIso.section14PortRank_map {source target : LabeledMolecule}
    (iso : LabeledMoleculeIso source target) (root : source.data.incidence.Line)
    (isRoot : source.data.layers.IsRootLine root)
    (connected : ∀ line : source.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine source root =
        HardSphere.definition57ExactComponentOfLine source line)
    (port : source.data.incidence.Port) :
    target.section14PortRank (iso.dataIso.incidenceIso.portEquiv port) = source.section14PortRank port := by
  let shapeClass := source.section14ShapeClass
  have sourceSame : source.section14ShapeClass = shapeClass := rfl
  have targetSame : target.section14ShapeClass = shapeClass := iso.section14ShapeClass_eq.symm
  have mapped := iso.section14ShapeIsoTo_port_map shapeClass sourceSame targetSame
    root isRoot connected port
  have ranks : portRankAt target shapeClass targetSame (iso.dataIso.incidenceIso.portEquiv port) =
      portRankAt source shapeClass sourceSame port :=
    congrArg (fun p => (Fintype.equivFin shapeClass.out.data.incidence.Port p).val) mapped
  simpa only [portRankAt_eq] using ranks

private def swapPresentation {M : RawIncidence} {atom : M.Atom}
    (p : M.Definition73AtomBranchPresentation atom) : M.Definition73AtomBranchPresentation atom where
  bottomFirst := p.bottomSecond
  bottomSecond := p.bottomFirst
  topFirst := p.topSecond
  topSecond := p.topFirst
  bottomFirst_mem := p.bottomSecond_mem
  bottomSecond_mem := p.bottomFirst_mem
  topFirst_mem := p.topSecond_mem
  topSecond_mem := p.topFirst_mem
  bottomFirst_ne_second := p.bottomFirst_ne_second.symm
  topFirst_ne_second := p.topFirst_ne_second.symm
  first_serial := p.second_serial
  second_serial := p.first_serial
  bottom_exhaustive := fun port member => (p.bottom_exhaustive port member).symm
  top_exhaustive := fun port member => (p.top_exhaustive port member).symm

private theorem presentation_eq_of_direct {M : RawIncidence} {atom : M.Atom}
    (first second : M.Definition73AtomBranchPresentation atom)
    (same : first.Direct second) : first = second := by
  cases first
  cases second
  rcases same with ⟨rfl, rfl, rfl, rfl⟩
  rfl

/-- The original serial branches ordered by the two actual bottom ports. -/
def LabeledMolecule.section14CanonicalPresentations (M : LabeledMolecule) :
    M.data.incidence.Definition73AtomBranchPresentationFamily := fun atom =>
  let p := Classical.choice (RawIncidence.Definition73AtomBranchPresentation.nonempty
    M.data.incidence M.wellFormed.linePathWellFormed M.wellFormed.atomsHaveTwoBottomPorts atom)
  if M.section14PortRank p.bottomFirst < M.section14PortRank p.bottomSecond then p
    else swapPresentation p

/-- The chosen two bottom ports are strictly ordered, not merely distinct. -/
theorem LabeledMolecule.section14CanonicalPresentations_ordered (M : LabeledMolecule)
    (atom : M.data.incidence.Atom) :
    M.section14PortRank (M.section14CanonicalPresentations atom).bottomFirst <
      M.section14PortRank (M.section14CanonicalPresentations atom).bottomSecond := by
  unfold LabeledMolecule.section14CanonicalPresentations
  let p := Classical.choice (RawIncidence.Definition73AtomBranchPresentation.nonempty
    M.data.incidence M.wellFormed.linePathWellFormed M.wellFormed.atomsHaveTwoBottomPorts atom)
  change M.section14PortRank
      (if M.section14PortRank p.bottomFirst < M.section14PortRank p.bottomSecond then p else swapPresentation p).bottomFirst <
    M.section14PortRank
      (if M.section14PortRank p.bottomFirst < M.section14PortRank p.bottomSecond then p else swapPresentation p).bottomSecond
  split_ifs with ordered
  · exact ordered
  · have different : M.section14PortRank p.bottomFirst ≠ M.section14PortRank p.bottomSecond :=
      fun equal => p.bottomFirst_ne_second (M.section14PortRank_injective equal)
    change M.section14PortRank p.bottomSecond < M.section14PortRank p.bottomFirst
    omega

private theorem ordered_unique (M : LabeledMolecule) (atom : M.data.incidence.Atom)
    (first second : M.data.incidence.Definition73AtomBranchPresentation atom)
    (firstOrdered : M.section14PortRank first.bottomFirst < M.section14PortRank first.bottomSecond)
    (secondOrdered : M.section14PortRank second.bottomFirst < M.section14PortRank second.bottomSecond) :
    first = second := by
  rcases first.direct_or_simultaneouslySwapped M.wellFormed.linePathWellFormed second with same | swapped
  · exact presentation_eq_of_direct first second same
  · rcases swapped with ⟨firstEq, secondEq, _, _⟩
    rw [firstEq, secondEq] at firstOrdered
    omega

/-- The canonical presentations themselves survive the C/O twist through
the original literal four-port transport. -/
theorem LabeledMolecule.section14CanonicalPresentations_twist (M : LabeledMolecule)
    (current atom : M.data.incidence.Atom) :
    (M.section14TwistAt current).section14CanonicalPresentations atom =
      (M.section14CanonicalPresentations atom).section14Twist current := by
  apply ordered_unique (M.section14TwistAt current) atom
  · exact (M.section14TwistAt current).section14CanonicalPresentations_ordered atom
  · exact M.section14CanonicalPresentations_ordered atom

/-- Literal ordered-presentation alignment for every original rooted
isomorphism, with no alignment hypothesis supplied by the caller. -/
theorem LabeledMoleculeIso.section14CanonicalPresentations_map {source target : LabeledMolecule}
    (iso : LabeledMoleculeIso source target) (root : source.data.incidence.Line)
    (isRoot : source.data.layers.IsRootLine root)
    (connected : ∀ line : source.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine source root =
        HardSphere.definition57ExactComponentOfLine source line)
    (atom : source.data.incidence.Atom) :
    target.section14CanonicalPresentations (iso.dataIso.incidenceIso.atomEquiv atom) =
      iso.dataIso.incidenceIso.definition73TransportAtomBranchPresentation
        (source.section14CanonicalPresentations atom) := by
  apply ordered_unique target (iso.dataIso.incidenceIso.atomEquiv atom)
  · exact target.section14CanonicalPresentations_ordered _
  · change target.section14PortRank
      (iso.dataIso.incidenceIso.portEquiv (source.section14CanonicalPresentations atom).bottomFirst) <
        target.section14PortRank
          (iso.dataIso.incidenceIso.portEquiv (source.section14CanonicalPresentations atom).bottomSecond)
    rw [iso.section14PortRank_map root isRoot connected,
      iso.section14PortRank_map root isRoot connected]
    exact source.section14CanonicalPresentations_ordered atom

end

end Boltzmann.Molecule

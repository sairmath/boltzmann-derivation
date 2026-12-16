module

public import Boltzmann.Molecule.Section14CanonicalShapeTransport
public import Boltzmann.Molecule.Section14LastAtomSchedule

/-!
# Proposition 14.2: an isomorphism-natural last-atom schedule

Choose the existing last-atom schedule in one representative of the
original unpointed shape class, then pull it through the actual atom
equivalence. Proved rooted rigidity gives exactly the same reference atom
for corresponding original atoms. Thus schedule indices commute with
original root-label isomorphisms and remain unchanged by C/O twists.
No schedule equality or representation-independent integral is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical

noncomputable section

private theorem atomCounts {M N : RawIncidence} (iso : RawIncidenceIso M N) :
    M.atomCount = N.atomCount := by
  simpa only [Identity.card] using Fintype.card_congr iso.atomEquiv

private theorem precedes_map {M N : RawIncidence} (iso : RawIncidenceIso M N)
    {lower upper : M.Atom} (before : M.Precedes lower upper) :
    N.Precedes (iso.atomEquiv lower) (iso.atomEquiv upper) := by
  induction before with
  | single parent => exact Relation.TransGen.single (iso.parent parent)
  | tail _ parent ih => exact Relation.TransGen.tail ih (iso.parent parent)

private def pullSchedule {M N : RawIncidence} (iso : RawIncidenceIso M N)
    (schedule : N.Definition73AtomLinearization) : M.Definition73AtomLinearization where
  atomAt := (finCongr (atomCounts iso)).trans (schedule.atomAt.trans iso.atomEquiv.symm)
  index_lt_of_precedes := by
    intro child parent before
    change (schedule.indexOf (iso.atomEquiv child)).val <
      (schedule.indexOf (iso.atomEquiv parent)).val
    exact schedule.indexOf_lt_of_precedes (precedes_map iso before)

private theorem pullSchedule_index {M N : RawIncidence} (iso : RawIncidenceIso M N)
    (schedule : N.Definition73AtomLinearization) (atom : M.Atom) :
    ((pullSchedule iso schedule).indexOf atom).val =
      (schedule.indexOf (iso.atomEquiv atom)).val := rfl

private theorem noParent_map {M N : RawIncidence} (iso : RawIncidenceIso M N)
    (current : M.Atom) (noParent : ∀ parent : M.Atom, ¬ M.Parent parent current) :
    ∀ parent : N.Atom, ¬ N.Parent parent (iso.atomEquiv current) := by
  intro parent edge
  apply noParent (iso.atomEquiv.symm parent)
  have pulled := iso.symm.parent edge
  simpa only [RawIncidenceIso.symm, Equiv.symm_apply_apply] using pulled

private def scheduleAt (M : LabeledMolecule) (shapeClass : Quotient labeledMoleculeSetoid)
    (same : M.section14ShapeClass = shapeClass) (current : M.data.incidence.Atom)
    (noParent : ∀ parent : M.data.incidence.Atom, ¬ M.data.incidence.Parent parent current) :
    M.data.incidence.Definition73AtomLinearization :=
  let iso := (M.section14ShapeIsoTo shapeClass same).dataIso.incidenceIso
  let pulled := pullSchedule iso (shapeClass.out.data.incidence.section14LastAtomSchedule
    shapeClass.out.wellFormed.parentAcyclic (iso.atomEquiv current)
      (noParent_map iso current noParent))
  { atomAt := pulled.atomAt
    index_lt_of_precedes := pulled.index_lt_of_precedes }

private theorem scheduleAt_index (M : LabeledMolecule)
    (shapeClass : Quotient labeledMoleculeSetoid) (same : M.section14ShapeClass = shapeClass)
    (current : M.data.incidence.Atom)
    (noParent : ∀ parent : M.data.incidence.Atom, ¬ M.data.incidence.Parent parent current)
    (atom : M.data.incidence.Atom) :
    ((scheduleAt M shapeClass same current noParent).indexOf atom).val =
      let iso := (M.section14ShapeIsoTo shapeClass same).dataIso.incidenceIso
      ((shapeClass.out.data.incidence.section14LastAtomSchedule
        shapeClass.out.wellFormed.parentAcyclic (iso.atomEquiv current)
        (noParent_map iso current noParent)).indexOf (iso.atomEquiv atom)).val := rfl

/-- A genuine child-first schedule, chosen in the original shape class,
with the specified original parentless atom last. -/
def LabeledMolecule.section14CanonicalLastSchedule (M : LabeledMolecule)
    (current : M.data.incidence.Atom)
    (noParent : ∀ parent : M.data.incidence.Atom, ¬ M.data.incidence.Parent parent current) :
    M.data.incidence.Definition73AtomLinearization :=
  scheduleAt M M.section14ShapeClass rfl current noParent

private theorem scheduleAt_eq (M : LabeledMolecule) (shapeClass : Quotient labeledMoleculeSetoid)
    (same : M.section14ShapeClass = shapeClass) (current : M.data.incidence.Atom)
    (noParent : ∀ parent : M.data.incidence.Atom, ¬ M.data.incidence.Parent parent current) :
    scheduleAt M shapeClass same current noParent = M.section14CanonicalLastSchedule current noParent := by
  subst shapeClass
  rfl

/-- The selected atom is literally at the final original index. -/
theorem LabeledMolecule.section14CanonicalLastSchedule_last (M : LabeledMolecule)
    (current : M.data.incidence.Atom)
    (noParent : ∀ parent : M.data.incidence.Atom, ¬ M.data.incidence.Parent parent current) :
    ((M.section14CanonicalLastSchedule current noParent).indexOf current).val + 1 =
      M.data.incidence.atomCount := by
  let iso := (M.section14ShapeIsoTo M.section14ShapeClass rfl).dataIso.incidenceIso
  have index := scheduleAt_index M M.section14ShapeClass rfl current noParent current
  have last := M.section14ShapeClass.out.data.incidence.section14LastAtomSchedule_last
    M.section14ShapeClass.out.wellFormed.parentAcyclic (iso.atomEquiv current)
    (noParent_map iso current noParent)
  exact (congrArg (fun rank : ℕ => rank + 1) index).trans
    (last.trans (atomCounts iso).symm)

/-- C/O changes leave every original canonical schedule index unchanged. -/
theorem LabeledMolecule.section14CanonicalLastSchedule_twist_index (M : LabeledMolecule)
    (current changed atom : M.data.incidence.Atom)
    (noParent : ∀ parent : M.data.incidence.Atom, ¬ M.data.incidence.Parent parent current) :
    (((M.section14TwistAt changed).section14CanonicalLastSchedule current noParent).indexOf atom).val =
      ((M.section14CanonicalLastSchedule current noParent).indexOf atom).val := by
  rfl

private theorem lastSchedule_congr (M : RawIncidence) (acyclic : M.ParentAcyclic)
    {first second : M.Atom}
    (firstNoParent : ∀ parent : M.Atom, ¬ M.Parent parent first)
    (secondNoParent : ∀ parent : M.Atom, ¬ M.Parent parent second) (same : first = second) :
    M.section14LastAtomSchedule acyclic first firstNoParent =
      M.section14LastAtomSchedule acyclic second secondNoParent := by
  subst second
  rfl

/-- Genuine schedule-rank alignment under each original rooted isomorphism,
with the selected atom transported by the actual atom equivalence. -/
theorem LabeledMoleculeIso.section14CanonicalLastSchedule_index_map
    {source target : LabeledMolecule} (iso : LabeledMoleculeIso source target)
    (root : source.data.incidence.Line) (isRoot : source.data.layers.IsRootLine root)
    (connected : ∀ line : source.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine source root =
        HardSphere.definition57ExactComponentOfLine source line)
    (current atom : source.data.incidence.Atom)
    (sourceNoParent : ∀ parent : source.data.incidence.Atom,
      ¬ source.data.incidence.Parent parent current)
    (targetNoParent : ∀ parent : target.data.incidence.Atom,
      ¬ target.data.incidence.Parent parent (iso.dataIso.incidenceIso.atomEquiv current)) :
    ((target.section14CanonicalLastSchedule (iso.dataIso.incidenceIso.atomEquiv current)
      targetNoParent).indexOf (iso.dataIso.incidenceIso.atomEquiv atom)).val =
      ((source.section14CanonicalLastSchedule current sourceNoParent).indexOf atom).val := by
  let shapeClass := source.section14ShapeClass
  have sourceSame : source.section14ShapeClass = shapeClass := rfl
  have targetSame : target.section14ShapeClass = shapeClass := iso.section14ShapeClass_eq.symm
  rw [← scheduleAt_eq source shapeClass sourceSame current sourceNoParent,
    ← scheduleAt_eq target shapeClass targetSame _ targetNoParent]
  have leftIndex := scheduleAt_index target shapeClass targetSame
    (iso.dataIso.incidenceIso.atomEquiv current) targetNoParent (iso.dataIso.incidenceIso.atomEquiv atom)
  have rightIndex := scheduleAt_index source shapeClass sourceSame current sourceNoParent atom
  have selected := iso.section14ShapeIsoTo_atom_map shapeClass sourceSame targetSame
    root isRoot connected current
  have mapped := iso.section14ShapeIsoTo_atom_map shapeClass sourceSame targetSame
    root isRoot connected atom
  have chosen := lastSchedule_congr shapeClass.out.data.incidence
    shapeClass.out.wellFormed.parentAcyclic
    (noParent_map (target.section14ShapeIsoTo shapeClass targetSame).dataIso.incidenceIso
      (iso.dataIso.incidenceIso.atomEquiv current) targetNoParent)
    (noParent_map (source.section14ShapeIsoTo shapeClass sourceSame).dataIso.incidenceIso
      current sourceNoParent) selected
  exact leftIndex.trans ((congrArg₂
    (fun (schedule : shapeClass.out.data.incidence.Definition73AtomLinearization)
      (a : shapeClass.out.data.incidence.Atom) => (schedule.indexOf a).val)
    chosen mapped).trans rightIndex.symm)

end

end Boltzmann.Molecule

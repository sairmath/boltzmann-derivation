module

public import Boltzmann.Molecule.Section14DescendantNativeCoordinates
public import Boltzmann.Molecule.Section14SignedAngularClocks

/-! # Proposition 14.4: original whole signed clocks in the actual independent child -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14DescendantNativeCoordinates
open Classical BackwardPrefixSuccessor
open Section14DescendantSubmolecule
open scoped ENNReal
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

local notation "B" => (M.section14RootBoundary uniqueRoot connected hasAtom)

variable (schedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)
  (presentations : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)
  (parent child : M.data.incidence.Atom) (edge : M.data.incidence.Edge)
  (via : M.data.incidence.ParentVia edge parent child)

local notation "C" => Section14DescendantRootedMolecule.rooted M.data M.wellFormed parent child edge via
local notation "cu" => Section14DescendantRootedMolecule.uniqueRoot M.data M.wellFormed parent child edge via
local notation "cc" => Section14DescendantRootedMolecule.connectedRoot M.data M.wellFormed parent child edge via
local notation "ch" => Nonempty.intro (root M.data M.wellFormed child)
local notation "ca" => Section14DescendantRootedMolecule.intrinsicAllDescendants M.data M.wellFormed parent child edge via
local notation "CB" => LabeledMolecule.section14RootBoundary (C) (cu) (cc) (ch)

local notation "originalOrder" => Equiv.symm (M.section14RootBoundaryScheduleEquiv uniqueRoot connected hasAtom) schedule
local notation "embedding" => childIndex M uniqueRoot connected hasAtom child schedule
local notation "childOrder" => childSchedule M uniqueRoot connected hasAtom parent child edge via schedule

/-- The actual child signed clocks are the literal original signed
clocks at its decoded original atoms. The actual inherited C/O kinds
produce this equality, including the C sign reversal. -/
theorem child_signed_clocks (times : Fin M.data.incidence.atomCount → ℝ) :
    section14SignedAngularAtomTimes (M := (CB).data.incidence) (childOrder) (fun index => times ((embedding) index)) =
      (fun atom => section14SignedAngularAtomTimes (M := (B).data.incidence) schedule times
        ((atomEquiv M.data M.wellFormed child).symm atom).val) := by
  funext atom
  obtain ⟨index, rfl⟩ := (childOrder).atomAt.surjective atom
  have originalReader : schedule.atomAt ((embedding) index) =
      ((atomEquiv M.data M.wellFormed child).symm ((childOrder).atomAt index)).val :=
    inheritedSchedule_read M.data M.wellFormed child (originalOrder) index
  have kinds : (CB).data.incidence.atomKind ((childOrder).atomAt index) =
      (B).data.incidence.atomKind (schedule.atomAt ((embedding) index)) :=
    inheritedSchedule_kind M.data M.wellFormed child (originalOrder) index
  rw [section14SignedAngularAtomTimes_read, ← originalReader, section14SignedAngularAtomTimes_read, kinds]

/-- The whole actual child root-clock domain, evaluated on its native
signed parameters, equals the original descendant domain. All original
parent inequalities and both interval endpoints remain present. -/
theorem child_signed_root_clock_domain (times : Fin M.data.incidence.atomCount → ℝ) (a b : ℝ) :
    section14SignedAngularAtomTimes (M := (CB).data.incidence) (childOrder) (fun index => times ((embedding) index)) ∈
      ActualRootClockDomain.rootClockDomain (molecule M.data M.wellFormed child).incidence
        (root M.data M.wellFormed child) a b ↔
    section14SignedAngularAtomTimes (M := (B).data.incidence) schedule times ∈
      ActualRootClockDomain.rootClockDomain M.data.incidence child a b := by
  have clocks := child_signed_clocks M uniqueRoot connected hasAtom schedule parent child edge via times
  have domains := rootClockDomain_iff M.data M.wellFormed child (section14SignedAngularAtomTimes (M := (B).data.incidence) schedule times) a b
  exact (iff_of_eq (congrArg (fun values => values ∈
    ActualRootClockDomain.rootClockDomain (molecule M.data M.wellFormed child).incidence
      (root M.data M.wellFormed child) a b) clocks)).trans domains

end
end Boltzmann.Molecule.Section14DescendantNativeCoordinates

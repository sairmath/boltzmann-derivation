module

public import Boltzmann.HardSphere.Section5CreationTraceOriginalIncidence
public import Boltzmann.HardSphere.Section5ActualChronologicalCreation

/-!
# Original mixed clocks on a supported creation trace

The C clocks come from the original reduction and the O clocks from its
actual selected contacts. The original edge cells and the paper ordering
factor imply strict chronology on every edge of an arbitrary creation trace.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule
open scoped NNReal
noncomputable section

namespace Definition510CreationTrace

variable {N ell : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
  {G : Finset (Definition510PossibleOverlap base)} {schedule : Definition510OverlapSchedule base G}
  {target : LabeledMolecule} (trace : Definition510CreationTrace base G schedule target)

private def notCEquivO (M : RawIncidence) :
    {atom : M.Atom // ¬ M.atomKind atom = .C} ≃ M.OAtom :=
  Equiv.subtypeEquivRight fun atom => by cases M.atomKind atom <;> simp

/-- Exact mixed atom catalogue: retained original C atoms and selected original overlaps. -/
def originalAtomEquiv : target.data.incidence.Atom ≃ base.1.data.incidence.Atom ⊕ G :=
  (Equiv.sumCompl (fun atom => target.data.incidence.atomKind atom = .C)).symm.trans
    (Equiv.sumCongr
      (trace.allODeletion.cAtomEquiv.trans base.1.isCMolecule.cAtomEquivAtom)
      ((notCEquivO target.data.incidence).trans trace.canonicalTargetOAtomEquivSet))

/-- The C catalogue reader is the existing complete-deletion atom map. -/
theorem originalAtomEquiv_cAtom (atom : target.data.incidence.CAtom) :
    trace.originalAtomEquiv atom.1 = Sum.inl (trace.allODeletion.cAtomEquiv atom).1 := by
  simp only [originalAtomEquiv, Equiv.trans_apply, Equiv.sumCompl_symm_apply_pos,
    Equiv.sumCongr_apply, Sum.map_inl, RawIncidence.IsCMolecule.cAtomEquivAtom]
  rfl

/-- The O catalogue reader is the existing exact original overlap tag. -/
theorem originalAtomEquiv_oAtom (atom : target.data.incidence.OAtom) :
    trace.originalAtomEquiv atom.1 = Sum.inr (trace.canonicalTargetOAtomEquivSet atom) := by
  have kind : ¬ target.data.incidence.atomKind atom.1 = .C := by simp [atom.2]
  simp only [originalAtomEquiv, Equiv.trans_apply,
    Equiv.sumCompl_symm_apply_of_neg (p := fun atom => target.data.incidence.atomKind atom = .C) kind,
    Equiv.sumCongr_apply, Sum.map_inr]
  rfl

end Definition510CreationTrace

namespace Section5ActualAE.Topological.ActualChronologicalCreation

variable {d N ell : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
  {hd : 2 ≤ d} {epsilon : ℝ} {positive : 0 < epsilon} {Lambda Gamma : ℕ}
  {tau : PositiveLayerWidth} {initial : Definition51FullConfiguration d N}
  {witnesses : (index : Definition55ComponentLabel (definition55AmbientComponentCount base)) →
    ActualMoleculeWitness hd positive Lambda Gamma tau.1
      ((definition55CanonicalIndexedComponentFamily base).component index) initial}
  {G : Finset (Definition510PossibleOverlap base)}
  (created : ActualChronologicalCreation base hd positive Lambda Gamma tau initial witnesses G)
  {M : Definition57OneLayerMolecule ell} {schedule : Definition510OverlapSchedule base G}
  (trace : Definition510CreationTrace base G schedule M.molecule)

/-- Original mixed times read on any trace with the same base and selected set. -/
def originalTraceClock (atom : M.molecule.data.incidence.Atom) : ℝ≥0 :=
  created.times ((Equiv.sumCongr created.cSchedule.atomAt.symm (Equiv.refl G))
    (trace.originalAtomEquiv atom))

theorem originalTraceClock_cAtom (atom : M.molecule.data.incidence.CAtom) :
    created.originalTraceClock trace atom.1 =
      created.reduction.events.eventTime (trace.allODeletion.cAtomEquiv atom).1 := by
  unfold originalTraceClock
  rw [trace.originalAtomEquiv_cAtom]
  simp only [Equiv.sumCongr_apply, Sum.map_inl]
  rw [created.cTimes, Equiv.apply_symm_apply]

theorem originalTraceClock_oAtom (atom : M.molecule.data.incidence.OAtom) :
    created.originalTraceClock trace atom.1 =
      created.times (Sum.inr (trace.canonicalTargetOAtomEquivSet atom)) := by
  unfold originalTraceClock
  rw [trace.originalAtomEquiv_oAtom]
  rfl

theorem originalTraceClock_injective : Function.Injective (created.originalTraceClock trace) :=
  created.injective.comp ((Equiv.sumCongr created.cSchedule.atomAt.symm (Equiv.refl G)).injective.comp
    trace.originalAtomEquiv.injective)

/-- The actual edge cell of an O contact contains each incident original edge. -/
theorem originalTraceClock_oCell (atom : M.molecule.data.incidence.OAtom)
    (side : Side) (edge : M.molecule.data.incidence.Edge)
    (incident : M.molecule.data.incidence.EdgeAtAtomOnSide atom.1 side edge) :
    created.originalTraceClock trace atom.1 ∈ definition73EdgeTimeCell
      (fun original => (created.reduction.events.eventTime original : ℝ)) (trace.edgeToBase edge) := by
  rw [created.originalTraceClock_oAtom]
  rcases trace.edgeToBase_oIncidence atom side edge incident with first | second
  · rw [first]
    exact (created.oCells (trace.canonicalTargetOAtomEquivSet atom)).1
  · rw [second]
    exact (created.oCells (trace.canonicalTargetOAtomEquivSet atom)).2

/-- The literal paper ordering factor completes strict chronology of every
C/C, C/O, O/C and O/O parent bond on the same original contact clocks. -/
theorem originalTraceClock_lt_of_parent
    (ordered : Definition57OverlapOrderEvent M
      (fun atom => created.times (Sum.inr (trace.canonicalTargetOAtomEquivSet atom.1))))
    {parent child : M.molecule.data.incidence.Atom}
    (relation : M.molecule.data.incidence.Parent parent child) :
    created.originalTraceClock trace child < created.originalTraceClock trace parent := by
  obtain ⟨edge, form, bottom, top⟩ := relation
  have otherKind (atom : M.molecule.data.incidence.Atom)
      (notC : ¬ M.molecule.data.incidence.atomKind atom = .C) :
      M.molecule.data.incidence.atomKind atom = .O := by
    cases kind : M.molecule.data.incidence.atomKind atom <;> simp_all
  by_cases parentC : M.molecule.data.incidence.atomKind parent = .C
  · by_cases childC : M.molecule.data.incidence.atomKind child = .C
    · have bottom' := trace.edgeToBase_cIncidence ⟨parent, parentC⟩ .bottom edge bottom
      have top' := trace.edgeToBase_cIncidence ⟨child, childC⟩ .top edge top
      rw [created.originalTraceClock_cAtom trace ⟨child, childC⟩,
        created.originalTraceClock_cAtom trace ⟨parent, parentC⟩]
      exact created.reduction.parent_time_order ⟨trace.edgeToBase edge,
        base.1.wellFormed.linePathWellFormed.edgeForm_eq_bond_of_bottom_top_incidence bottom' top',
        bottom', top'⟩
    · have childO := otherKind child childC
      have cell := created.originalTraceClock_oCell trace ⟨child, childO⟩ .top edge top
      have bound := cell.2 _ (trace.edgeToBase_cIncidence ⟨parent, parentC⟩ .bottom edge bottom)
      dsimp only at bound
      erw [← created.originalTraceClock_cAtom trace ⟨parent, parentC⟩] at bound
      apply lt_of_le_of_ne (NNReal.coe_le_coe.mp bound)
      intro equal
      have atoms := created.originalTraceClock_injective trace equal
      exact childC (atoms.symm ▸ parentC)
  · have parentO := otherKind parent parentC
    by_cases childC : M.molecule.data.incidence.atomKind child = .C
    · have cell := created.originalTraceClock_oCell trace ⟨parent, parentO⟩ .bottom edge bottom
      have bound := cell.1 _ (trace.edgeToBase_cIncidence ⟨child, childC⟩ .top edge top)
      dsimp only at bound
      erw [← created.originalTraceClock_cAtom trace ⟨child, childC⟩] at bound
      exact NNReal.coe_lt_coe.mp bound
    · have childO := otherKind child childC
      rw [created.originalTraceClock_oAtom trace ⟨child, childO⟩,
        created.originalTraceClock_oAtom trace ⟨parent, parentO⟩]
      apply ordered (M.layerOAtom ⟨child, childO⟩) (M.layerOAtom ⟨parent, parentO⟩)
        (Relation.TransGen.single ⟨edge, form, bottom, top⟩)
      exact ⟨M.molecule.data.incidence.maximalOvSegmentOf edge,
        ⟨.top, edge, M.molecule.data.incidence.mem_maximalOvSegmentOf edge, top⟩,
        ⟨.bottom, edge, M.molecule.data.incidence.mem_maximalOvSegmentOf edge, bottom⟩⟩

/-- The same original clocks are strictly increasing along all target precedence. -/
theorem originalTraceClock_lt_of_precedes
    (ordered : Definition57OverlapOrderEvent M
      (fun atom => created.times (Sum.inr (trace.canonicalTargetOAtomEquivSet atom.1))))
    {child parent : M.molecule.data.incidence.Atom}
    (before : M.molecule.data.incidence.Precedes child parent) :
    created.originalTraceClock trace child < created.originalTraceClock trace parent := by
  induction before using Relation.TransGen.trans_induction_on with
  | single relation => exact created.originalTraceClock_lt_of_parent trace ordered relation
  | trans _ _ firstIH secondIH => exact secondIH.trans firstIH

end Section5ActualAE.Topological.ActualChronologicalCreation
end
end Boltzmann.HardSphere

module

public import Boltzmann.Molecule.Section14DescendantSubmoleculeTree
public import Boltzmann.Molecule.Definition73AtomLinearization

/-!
# Proposition 14.4: the actual child's inherited atom order

The standalone descendant molecule receives the original schedule with
all other atoms omitted. Its finite enumeration is constructed by sorting
the original indices. Both the parent-order law and strict preservation
of the original order are proved from the actual incidence correspondence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14DescendantSubmolecule
open Classical
noncomputable section

variable (source : MoleculeData) (hWF : source.WellFormed) (child : source.incidence.Atom)
    (original : source.incidence.Definition73AtomLinearization)

local notation "N" => MoleculeData.incidence (molecule source hWF child)

private def decodeIndex (atom : (N).Atom) : Fin source.incidence.atomCount :=
  original.indexOf ((atomEquiv source hWF child).symm atom).1

private theorem decodeIndex_injective : Function.Injective (decodeIndex source hWF child original) :=
  original.indexOf_injective.comp (Subtype.val_injective.comp (atomEquiv source hWF child).symm.injective)

private def orderedAtoms : Fin (N).atomCount ≃ (N).Atom := by
  letI : LinearOrder (N).Atom := LinearOrder.lift' (decodeIndex source hWF child original)
    (decodeIndex_injective source hWF child original)
  exact (Fintype.orderIsoFinOfCardEq (N).Atom Identity.card).toEquiv

private theorem orderedAtoms_strictMono :
    StrictMono (fun index => decodeIndex source hWF child original
      (orderedAtoms source hWF child original index)) := by
  letI : LinearOrder (N).Atom := LinearOrder.lift' (decodeIndex source hWF child original)
    (decodeIndex_injective source hWF child original)
  exact (Fintype.orderIsoFinOfCardEq (N).Atom Identity.card).strictMono

private theorem precedes_reflect {first second : (N).Atom} (before : (N).Precedes first second) :
    source.incidence.Precedes ((atomEquiv source hWF child).symm first).1
      ((atomEquiv source hWF child).symm second).1 := by
  apply Relation.TransGen.lift (fun atom : (N).Atom => ((atomEquiv source hWF child).symm atom).1) _ _ _ before
  intro parent descendant step
  obtain ⟨edge, via⟩ := step
  exact ⟨_, parentVia_reflect source hWF child edge parent descendant via⟩

/-- The actual child schedule, preserving the order of every retained
original atom, constructed without an alignment assumption. -/
def inheritedSchedule : (N).Definition73AtomLinearization := by
  refine ⟨orderedAtoms source hWF child original, ?_⟩
  intro first second before
  apply (orderedAtoms_strictMono source hWF child original).lt_iff_lt.mp
  simpa only [Equiv.apply_symm_apply, decodeIndex, RawIncidence.Definition73AtomLinearization.indexOf, Fin.lt_def] using
    original.index_lt_of_precedes (precedes_reflect source hWF child before)

/-- The literal original schedule position of each actual child atom. -/
def inheritedScheduleEmbedding : Fin (N).atomCount ↪o Fin source.incidence.atomCount :=
  OrderEmbedding.ofStrictMono
    (fun index => decodeIndex source hWF child original
      ((inheritedSchedule source hWF child original).atomAt index))
    (orderedAtoms_strictMono source hWF child original)

/-- Reading an inherited position in the original schedule yields exactly
the same retained atom, not just an isomorphic atom or an order type. -/
theorem inheritedSchedule_read (index : Fin (N).atomCount) :
    original.atomAt (inheritedScheduleEmbedding source hWF child original index) =
      ((atomEquiv source hWF child).symm
        ((inheritedSchedule source hWF child original).atomAt index)).1 :=
  original.atomAt_indexOf _

/-- The inherited finite enumeration includes every original descendant
and excludes every other original atom. -/
theorem inheritedSchedule_range (index : Fin source.incidence.atomCount) :
    index ∈ Set.range (inheritedScheduleEmbedding source hWF child original) ↔
      original.atomAt index ∈ source.incidence.descendantsOf child := by
  constructor
  · rintro ⟨localIndex, rfl⟩
    rw [inheritedSchedule_read]
    exact ((atomEquiv source hWF child).symm
      ((inheritedSchedule source hWF child original).atomAt localIndex)).2
  · intro member
    let retained : RetainedSubmoleculeAtom source (source.incidence.descendantsOf child) :=
      ⟨original.atomAt index, member⟩
    refine ⟨(inheritedSchedule source hWF child original).indexOf
      (atomEquiv source hWF child retained), ?_⟩
    apply original.atomAt.injective
    rw [inheritedSchedule_read, RawIncidence.Definition73AtomLinearization.atomAt_indexOf,
      Equiv.symm_apply_apply]

end
end Boltzmann.Molecule.Section14DescendantSubmolecule

namespace Boltzmann.Molecule.RawIncidence
open Classical

/-- In any child-first schedule of the actual complete descendant tree,
the root is already the final atom. No rearrangement premise is needed. -/
theorem section14_allDescendants_root_last (M : RawIncidence) (root : M.Atom)
    (allDescendants : M.descendantsOf root = Finset.univ)
    (schedule : M.Definition73AtomLinearization) :
    (schedule.indexOf root).val + 1 = M.atomCount := by
  have maximal (atom : M.Atom) : schedule.indexOf atom ≤ schedule.indexOf root := by
    have below := (M.mem_descendantsOf root atom).mp
      (show atom ∈ M.descendantsOf root by rw [allDescendants]; exact Finset.mem_univ _)
    rcases (M.isDescendant_iff_eq_or_precedes atom root).mp below with equal | before
    · exact equal ▸ le_rfl
    · exact (schedule.indexOf_lt_of_precedes before).le
  have bound := (schedule.indexOf root).isLt
  let last : Fin M.atomCount := ⟨M.atomCount - 1, by omega⟩
  have largest := maximal (schedule.atomAt last)
  rw [schedule.indexOf_atomAt] at largest
  have lastValue : last.val ≤ (schedule.indexOf root).val := largest
  dsimp only [last] at lastValue
  omega

end Boltzmann.Molecule.RawIncidence

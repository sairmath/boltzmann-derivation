module

public import Boltzmann.Molecule.Section14TwistJointMeasure

/-!
# Proposition 14.2: place the selected parentless atom last

Extend the original strict parent order by putting every other atom before
one actual parentless atom. Acyclicity and parentlessness prove that this
is still a strict order. Its finite linear extension supplies an existing
Definition 7.3 schedule whose last atom is the selected one. This changes
no carrier or incidence and assumes no schedule-independence identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

noncomputable section

private theorem exists_last_schedule (M : RawIncidence) (acyclic : M.ParentAcyclic)
    (current : M.Atom) (noParent : ∀ parent : M.Atom, ¬ M.Parent parent current) :
    ∃ schedule : M.Definition73AtomLinearization,
      (schedule.indexOf current).val + 1 = M.atomCount := by
  have noPrecedes (other : M.Atom) : ¬ M.Precedes current other := by
    intro precedes
    cases precedes with
    | single parent => exact noParent _ parent
    | tail _ parent => exact noParent _ parent
  let before : M.Atom → M.Atom → Prop := fun lower upper =>
    M.Precedes lower upper ∨ (lower ≠ current ∧ upper = current)
  letI : Std.Irrefl before := ⟨by
    intro atom relation
    rcases relation with precedes | ⟨different, same⟩
    · exact acyclic.precedes_irrefl atom precedes
    · exact different same⟩
  letI : IsTrans M.Atom before := ⟨by
    intro first middle last firstMiddle middleLast
    rcases firstMiddle with firstMiddle | ⟨different, same⟩
    · rcases middleLast with middleLast | ⟨_, same⟩
      · exact Or.inl (Precedes.trans M firstMiddle middleLast)
      · exact Or.inr ⟨fun equal => noPrecedes middle (equal ▸ firstMiddle), same⟩
    · rcases middleLast with middleLast | ⟨differentMiddle, _⟩
      · exact False.elim (noPrecedes last (same ▸ middleLast))
      · exact False.elim (differentMiddle same)⟩
  letI : IsStrictOrder M.Atom before := {}
  letI : PartialOrder M.Atom := partialOrderOfSO before
  letI : Fintype (LinearExtension M.Atom) :=
    Fintype.ofEquiv M.Atom (Equiv.refl M.Atom)
  let ordered : Fin M.atomCount ≃o LinearExtension M.Atom :=
    Fintype.orderIsoFinOfCardEq (LinearExtension M.Atom) (by
      calc
        Fintype.card (LinearExtension M.Atom) = Fintype.card M.Atom :=
          Fintype.card_congr (Equiv.refl M.Atom)
        _ = M.atomCount := Identity.card)
  have strictly : StrictMono (toLinearExtension (α := M.Atom)) :=
    (toLinearExtension (α := M.Atom)).monotone.strictMono_of_injective
      (fun _ _ equal => equal)
  let schedule : M.Definition73AtomLinearization :=
    ⟨ordered.toEquiv, fun precedes => ordered.symm.strictMono (strictly (Or.inl precedes))⟩
  have maximal (atom : M.Atom) : schedule.indexOf atom ≤ schedule.indexOf current := by
    by_cases same : atom = current
    · subst atom
      exact le_rfl
    · exact le_of_lt (ordered.symm.strictMono (strictly (Or.inr ⟨same, rfl⟩)))
  refine ⟨schedule, ?_⟩
  have bound := (schedule.indexOf current).isLt
  let last : Fin M.atomCount := ⟨M.atomCount - 1, by omega⟩
  have lastBound := maximal (schedule.atomAt last)
  rw [schedule.indexOf_atomAt] at lastBound
  have lastValue : last.val ≤ (schedule.indexOf current).val := lastBound
  dsimp only [last] at lastValue
  omega

/-- An actual child-first schedule with the selected parentless atom last. -/
def section14LastAtomSchedule (M : RawIncidence) (acyclic : M.ParentAcyclic)
    (current : M.Atom) (noParent : ∀ parent : M.Atom, ¬ M.Parent parent current) :
    M.Definition73AtomLinearization :=
  (exists_last_schedule M acyclic current noParent).choose

/-- The original selected atom occupies the literal final index. -/
theorem section14LastAtomSchedule_last (M : RawIncidence) (acyclic : M.ParentAcyclic)
    (current : M.Atom) (noParent : ∀ parent : M.Atom, ¬ M.Parent parent current) :
    ((M.section14LastAtomSchedule acyclic current noParent).indexOf current).val + 1 =
      M.atomCount :=
  (exists_last_schedule M acyclic current noParent).choose_spec

end

end Boltzmann.Molecule.RawIncidence

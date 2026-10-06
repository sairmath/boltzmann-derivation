module

public import Boltzmann.Molecule.Definition75ChronologicalTimeSector
public import Mathlib.Data.Prod.Lex

/-!
# A genuine atom schedule with nondecreasing original real times

Locked source: arXiv:2408.07818v3, Definition 3.5 and equation (7.5),
with Remark 7.4(3), printed pages 27 and 64--65. The source domain requires
strict parent-time order but does not forbid equal times at unrelated atoms.
Here the original finite atom carrier is enumerated by a lexicographic key:
its unchanged real event time, followed by its actual nominal atom index.

The second coordinate makes the key injective even at ties. Its lifted
linear order is proof-local. Increasing finite enumeration then gives an
actual `Definition73AtomLinearization`: parent precedence is respected
because its ORIGINAL times are strictly ordered, while the complete real
time tuple is only nondecreasing along the schedule.

No base schedule, molecule well-formedness, time injectivity, lower time,
positive dimension, physical state or measure hypothesis is needed.
The empty atom carrier is retained. The result does not perturb any time,
assert a strict chronological sector, remove ties, or establish the future
first-tie finite cover or any nullity assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

noncomputable section

variable {M : RawIncidence}

/-- Strict actual parent-time order admits an original-atom schedule whose
unchanged real times are nondecreasing; equal times are allowed. -/
theorem exists_definition73WeakChronologicalLinearization
    (times : Definition73RealAtomTimes M)
    (horder : ∀ parent child, M.Parent parent child → times child < times parent) :
    ∃ schedule : M.Definition73AtomLinearization,
      Monotone (fun index ↦ times (schedule.atomAt index)) := by
  have precedesTime : ∀ child parent, M.Precedes child parent →
      times child < times parent := by
    intro child parent precedes
    induction precedes using Relation.TransGen.trans_induction_on with
    | single parentRelation => exact horder _ _ parentRelation
    | trans _ _ ihFirst ihSecond => exact ihSecond.trans ihFirst
  let key : M.Atom → ℝ ×ₗ Fin M.atomCount :=
    fun atom ↦ toLex (times atom, Identity.equivFin atom)
  have key_injective : Function.Injective key := by
    intro first second equal
    apply (Identity.equivFin : M.Atom ≃ Fin M.atomCount).injective
    exact congrArg (fun pair : ℝ ×ₗ Fin M.atomCount ↦ (ofLex pair).2) equal
  letI : LinearOrder M.Atom := LinearOrder.lift' key key_injective
  let ordered : Fin M.atomCount ≃o M.Atom :=
    Fintype.orderIsoFinOfCardEq M.Atom Identity.card
  let schedule : M.Definition73AtomLinearization :=
    { atomAt := ordered.toEquiv
      index_lt_of_precedes := by
        intro child parent precedes
        change ordered.symm child < ordered.symm parent
        apply ordered.symm.strictMono
        change key child < key parent
        exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (precedesTime child parent precedes)) }
  refine ⟨schedule, ?_⟩
  intro first second before
  change times (ordered first) ≤ times (ordered second)
  have key_le : key (ordered first) ≤ key (ordered second) := ordered.monotone before
  exact Prod.Lex.monotone_fst _ _ key_le

/-- Every tuple in the whole original real domain (7.5) has such a weak
chronological schedule, without adding a no-tie or total-time-order premise. -/
theorem exists_definition73WeakChronologicalLinearization_of_mem_realAssociatedTimeDomain
    {layers : LayerData M} {tau : PositiveLayerWidth}
    {times : Definition73RealAtomTimes M}
    (hD : times ∈ definition73RealAssociatedTimeDomain layers tau) :
    ∃ schedule : M.Definition73AtomLinearization,
      Monotone (fun index ↦ times (schedule.atomAt index)) :=
  exists_definition73WeakChronologicalLinearization times hD.2

end

end Boltzmann.Molecule.RawIncidence

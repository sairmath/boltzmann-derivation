module

public import Boltzmann.Estimates.Prop1213ActualTotalRootDefect

/-!
# Actual ascent line exceptions have literal unrooted owners

No atom is silently removed from the current molecule: its refinement has
empty deleted set. An exceptional occurring line therefore meets no atom
of the physical layer. Such a line is a singleton complete component and,
since it does not cross, its owner belongs to the actual rootless inventory.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- An occurring line with no physical atom is its own complete component;
equality with any other line owner forces literal line equality. -/
theorem q1213_atomless_physical_owner_eq
    (data : MoleculeData) (layer : AtomLayer data.layers.bounds)
    (line other : data.ExactLayerLine layer)
    (empty : ¬ data.incidence.LineIntersectsAtomSet (data.layers.atomsAt layer) line.val)
    (owner : data.exactLayerComponentOfLine layer line = data.exactLayerComponentOfLine layer other) :
    line = other := by
  have same := (data.exactLayerComponentOfLine_eq_iff layer line other).mp owner
  have constant : ∀ first second : data.ExactLayerLine layer,
      data.ExactSameLayerComponent layer first second → (first = line ↔ second = line) := by
    intro first second connected
    induction connected with
    | rel first second adjacent =>
        obtain ⟨atom, inLayer, onFirst, onSecond⟩ := adjacent
        constructor
        · intro equal
          subst first
          exact False.elim (empty ⟨atom, (data.layers.mem_atomsAt layer atom).mpr inLayer, onFirst⟩)
        · intro equal
          subst second
          exact False.elim (empty ⟨atom, (data.layers.mem_atomsAt layer atom).mpr inLayer, onSecond⟩)
    | refl => exact Iff.rfl
    | symm first second _ ih => exact ih.symm
    | trans first middle last _ _ firstIH secondIH => exact firstIH.trans secondIH
  exact ((constant line other same).mp rfl).symm

/-- With the actual empty deletion field and actual index cap, every line
exception has no atom in this physical layer and is not a crossing line. -/
theorem q1213_actual_line_exception_atomless
    (data : MoleculeData) (R : data.layers.Refinement) (gamma : ℕ)
    (empty : R.deleted = ∅) (cap : ∀ atom, R.index atom ≤ gamma + 1)
    (layer : AtomLayer data.layers.bounds) (line : data.incidence.Line)
    (exception : line ∈ data.incidence.tr129ClauseSevenExceptions R gamma layer) :
    ¬ data.incidence.LineIntersectsAtomSet (data.layers.atomsAt layer) line ∧
      ¬ data.layers.LineCrossesAt line layer := by
  have bad := (data.incidence.tr129mem_clauseSevenExceptions R gamma layer line).mp exception
  refine ⟨?_, fun crossing => bad.2 (Or.inr (Or.inr crossing))⟩
  rintro ⟨atom, inLayer, onLine⟩
  have thin : atom ∈ R.atomsAtThin ⟨layer, R.index atom⟩ := by
    rw [R.mem_atomsAtThin, ThinLayer.ext_iff']
    exact ⟨by rw [empty]; exact Finset.notMem_empty atom,
      congrArg Subtype.val ((data.layers.mem_atomsAt layer atom).mp inLayer), rfl⟩
  apply bad.2
  rcases Nat.eq_zero_or_pos (R.index atom) with zero | positive
  · exact Or.inl ⟨atom, by simpa only [zero] using thin, onLine⟩
  · exact Or.inr (Or.inl ⟨R.index atom, positive, cap atom, atom, thin, onLine⟩)

/-- Current ascent line exceptions inject into the SAME literal unrooted
complete physical components, including empty-line components. -/
theorem q1213_actual_line_exceptions_le_unrooted
    (data : MoleculeData) (R : data.layers.Refinement) (gamma : ℕ)
    (empty : R.deleted = ∅) (cap : ∀ atom, R.index atom ≤ gamma + 1)
    (layer : AtomLayer data.layers.bounds) :
    (data.incidence.tr129ClauseSevenExceptions R gamma layer).card ≤
      (q1213UnrootedPhysicalComponents data layer).card := by
  classical
  let occurring : {line // line ∈ data.incidence.tr129ClauseSevenExceptions R gamma layer} →
      data.ExactLayerLine layer := fun line => ⟨line.val,
        (data.layers.mem_linesOccurringAt layer line.val).mpr
          ((data.incidence.tr129mem_clauseSevenExceptions R gamma layer line.val).mp line.property).1⟩
  let owner := fun line => data.exactLayerComponentOfLine layer (occurring line)
  have inside : ∀ line, owner line ∈ q1213UnrootedPhysicalComponents data layer := by
    intro line
    have bad := q1213_actual_line_exception_atomless data R gamma empty cap layer line.val line.property
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro rooted
    obtain ⟨root, crossing, same⟩ := (Finset.mem_filter.mp rooted).2
    have equal := q1213_atomless_physical_owner_eq data layer (occurring line) root bad.1 same.symm
    exact bad.2 (by simpa only [← equal] using crossing)
  have injective : Function.Injective owner := by
    intro first second same
    have bad := q1213_actual_line_exception_atomless data R gamma empty cap layer first.val first.property
    have equal := q1213_atomless_physical_owner_eq data layer (occurring first) (occurring second) bad.1 same
    apply Subtype.ext
    exact congrArg (fun line : data.ExactLayerLine layer => line.val) equal
  have bound := Nat.card_le_card_of_injective
    (fun line => (⟨owner line, inside line⟩ : {component // component ∈ q1213UnrootedPhysicalComponents data layer}))
    (fun first second equal => injective (congrArg Subtype.val equal))
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using bound

end Boltzmann.HardSphere

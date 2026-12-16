module

public import Boltzmann.Molecule.Definition75AtomKindRetag
public import Boltzmann.Molecule.Cutting.Up

/-!
# Proposition 14.2: the actual kind-changing involution

The source is printed page 170 of arXiv:2408.07818v3. The selected atom
lies outside the root atom's descendants and is highest there. Changing
only its C/O kind retains every edge, port, side, particle line, layer,
and initial link. Its existence, absence of parents, involution, and
change of overlap count are proved here. The integral identity and the
cancellation over the original molecule classes are separate obligations;
this structural module does not claim the complete Proposition 14.2.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

private def twistKind : AtomKind → AtomKind
  | .C => .O
  | .O => .C

private theorem twistKind_twice (kind : AtomKind) : twistKind (twistKind kind) = kind := by
  cases kind <;> rfl

namespace RawIncidence

/-- The literal C/O change at one original atom in Proposition 14.2. -/
abbrev section14TwistAt (M : RawIncidence) (current : M.Atom) : RawIncidence :=
  { M with atomKind := fun atom =>
      if atom = current then twistKind (M.atomKind atom) else M.atomKind atom }

private theorem retag_twist (M : RawIncidence) (current : M.Atom) :
    (M.section14TwistAt current).definition75RetagAtomToO current =
      M.definition75RetagAtomToO current := by
  unfold section14TwistAt definition75RetagAtomToO
  congr 1
  funext atom
  by_cases same : atom = current <;> simp [Function.update, same]

/-- Changing the same original atom twice restores the entire incidence. -/
theorem section14TwistAt_involution (M : RawIncidence) (current : M.Atom) :
    (M.section14TwistAt current).section14TwistAt current = M := by
  unfold section14TwistAt
  have kinds : (fun atom : M.Atom =>
      if atom = current then
        twistKind (if atom = current then twistKind (M.atomKind atom) else M.atomKind atom)
      else if atom = current then twistKind (M.atomKind atom) else M.atomKind atom) = M.atomKind := by
    funext atom
    by_cases same : atom = current <;> simp [same, twistKind_twice]
  simp only [kinds]

/-- The full directed particle-line certificate does not depend on the
changed atom kind. This reuses the existing exact retag transport. -/
theorem section14TwistAt_linePath (M : RawIncidence) (path : M.LinePathWellFormed)
    (current : M.Atom) : (M.section14TwistAt current).LinePathWellFormed := by
  have retagged := path.definition75RetagAtomToO current
  rw [← retag_twist M current] at retagged
  exact retagged.definition75ForgetAtomKindRetag current

/-- The printed overlap count changes by exactly one, with its direction
determined by the original atom kind. -/
theorem section14TwistAt_overlap_count (M : RawIncidence) (current : M.Atom) :
    ((M.atomKind current = .C ∧
      (M.section14TwistAt current).overlapAtoms.card = M.overlapAtoms.card + 1) ∨
    (M.atomKind current = .O ∧
      M.overlapAtoms.card = (M.section14TwistAt current).overlapAtoms.card + 1)) := by
  classical
  cases kind : M.atomKind current with
  | C =>
      left
      refine ⟨rfl, ?_⟩
      have sets : (M.section14TwistAt current).overlapAtoms = insert current M.overlapAtoms := by
        ext atom
        by_cases same : atom = current
        · subst atom
          simp [overlapAtoms, atomFinset, section14TwistAt, twistKind, kind]
        · simp [overlapAtoms, atomFinset, section14TwistAt, same]
      rw [sets, Finset.card_insert_of_notMem]
      simp [overlapAtoms, atomFinset, kind]
  | O =>
      right
      refine ⟨rfl, ?_⟩
      have sets : M.overlapAtoms = insert current (M.section14TwistAt current).overlapAtoms := by
        ext atom
        by_cases same : atom = current
        · subst atom
          simp [overlapAtoms, atomFinset, section14TwistAt, twistKind, kind]
        · simp [overlapAtoms, atomFinset, section14TwistAt, same]
      rw [sets, Finset.card_insert_of_notMem]
      simp [overlapAtoms, atomFinset, section14TwistAt, twistKind, kind]

/-- The sign in the actual leading molecule sum is reversed. -/
theorem section14TwistAt_sign (M : RawIncidence) (current : M.Atom) :
    (-1 : ℝ) ^ (M.section14TwistAt current).overlapAtoms.card =
      -((-1 : ℝ) ^ M.overlapAtoms.card) := by
  rcases M.section14TwistAt_overlap_count current with ⟨_, count⟩ | ⟨_, count⟩
  · rw [count, pow_succ]
    ring
  · rw [count, pow_succ]
    ring

/-- A highest atom outside the root descendants has no parent anywhere:
a parent within the root descendants would put the atom there as well. -/
theorem section14_highest_outside_has_no_parent (M : RawIncidence)
    (root current : M.Atom)
    (highest : M.IsHighestIn (M.atomFinset \ M.descendantsOf root) current) :
    current ∉ M.descendantsOf root ∧ ∀ parent : M.Atom, ¬ M.Parent parent current := by
  refine ⟨(Finset.mem_sdiff.mp highest.1).2, ?_⟩
  intro parent edge
  by_cases inside : parent ∈ M.descendantsOf root
  · apply (Finset.mem_sdiff.mp highest.1).2
    rw [M.mem_descendantsOf] at inside ⊢
    exact inside.tail edge
  · exact highest.2 parent (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, inside⟩)
      (Relation.TransGen.single edge)

/-- The atom required by the original twist is produced from acyclicity
and the literal non-descendant condition, without assuming a selector. -/
theorem section14_exists_highest_outside (M : RawIncidence)
    (acyclic : M.ParentAcyclic) (root : M.Atom)
    (outside : (M.atomFinset \ M.descendantsOf root).Nonempty) :
    ∃ current : M.Atom,
      M.IsHighestIn (M.atomFinset \ M.descendantsOf root) current ∧
      current ∉ M.descendantsOf root ∧
      (∀ parent : M.Atom, ¬ M.Parent parent current) ∧
      (M.section14TwistAt current).IsHighestIn
        ((M.section14TwistAt current).atomFinset \
          (M.section14TwistAt current).descendantsOf root) current := by
  obtain ⟨current, highest⟩ := M.exists_isHighestIn acyclic outside
  have noParent := M.section14_highest_outside_has_no_parent root current highest
  exact ⟨current, highest, noParent.1, noParent.2, highest⟩

/-- Fix the choice using only the source parent relation. It is therefore
unchanged when any atom kind is switched. -/
noncomputable def section14HighestOutside (M : RawIncidence)
    (acyclic : M.ParentAcyclic) (root : M.Atom)
    (outside : (M.atomFinset \ M.descendantsOf root).Nonempty) : M.Atom :=
  Classical.choose (M.exists_isHighestIn acyclic outside)

theorem section14HighestOutside_spec (M : RawIncidence)
    (acyclic : M.ParentAcyclic) (root : M.Atom)
    (outside : (M.atomFinset \ M.descendantsOf root).Nonempty) :
    M.IsHighestIn (M.atomFinset \ M.descendantsOf root)
      (M.section14HighestOutside acyclic root outside) :=
  Classical.choose_spec (M.exists_isHighestIn acyclic outside)

/-- This stability is what makes the choice in the printed involution
consistent on its second application. -/
theorem section14HighestOutside_twist_eq (M : RawIncidence)
    (acyclic : M.ParentAcyclic) (root current : M.Atom)
    (outside : (M.atomFinset \ M.descendantsOf root).Nonempty) :
    (M.section14TwistAt current).section14HighestOutside acyclic root outside =
      M.section14HighestOutside acyclic root outside := by
  rfl

end RawIncidence

namespace MoleculeData

/-- The actual layered and linked molecule after the Proposition 14.2
kind change. Layer and link data retain their literal original carriers. -/
def section14TwistAt (data : MoleculeData) (current : data.incidence.Atom) : MoleculeData where
  incidence := data.incidence.section14TwistAt current
  layers := ⟨data.layers.bounds, data.layers.atomLayer,
    data.layers.startLayer, data.layers.finishLayer⟩
  links := ⟨data.links.linkEnds⟩

/-- Every Definition 3.1 field of the changed molecule is derived from the
original field; no target well-formedness premise is introduced. -/
theorem section14TwistAt_wellFormed (data : MoleculeData) (wellFormed : data.WellFormed)
    (current : data.incidence.Atom) : (data.section14TwistAt current).WellFormed where
  linePathWellFormed := data.incidence.section14TwistAt_linePath wellFormed.linePathWellFormed current
  atomsHaveTwoTopPorts := wellFormed.atomsHaveTwoTopPorts
  atomsHaveTwoBottomPorts := wellFormed.atomsHaveTwoBottomPorts
  parentAcyclic := wellFormed.parentAcyclic
  layerWellFormed := ⟨wellFormed.layerWellFormed.parentLayersMonotone,
    wellFormed.layerWellFormed.atomsWithinLifespans⟩
  initialLinkWellFormed := ⟨wellFormed.initialLinkWellFormed.linkEnds_injective,
    wellFormed.initialLinkWellFormed.ellLo_eq_one,
    wellFormed.initialLinkWellFormed.endpoints_start_at_one⟩

end MoleculeData

end Boltzmann.Molecule

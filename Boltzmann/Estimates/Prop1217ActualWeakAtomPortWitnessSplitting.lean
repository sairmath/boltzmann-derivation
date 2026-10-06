module

public import Boltzmann.Estimates.Prop1217ActualGoodEventMeasurability
public import Boltzmann.Estimates.Prop1217FiniteMeasurableWitness
public import Boltzmann.Molecule.Cutting.Degree
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Fixed incident velocity witnesses for the actual weak-atom cells

Each C-atom has six unordered pairs of its four actual incident edges.
The existing finite least-maximizer selects the first valid encoded pair,
or none when every pair is invalid. The joint classifier fixes all these
pairs before any point of its cell is read. It changes no physical datum,
history, tally or molecule. Empty and inconsistent cells remain cells.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The literal unordered incident edge pair, including the static C-kind.
No physical point is used to define the finite witness carrier. -/
abbrev q1217ActualWeakAtomPortWitness (M : RawIncidence) (atom : M.Atom) :=
  {pair : Finset M.Edge //
    pair ∈ (M.edgesAtAtom atom).powersetCard 2 ∧ M.atomKind atom = .C}

private def weakAtomPortWitnessValid {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (atom : M.Atom)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (witness : q1217ActualWeakAtomPortWitness M atom) : Prop :=
  ∀ edge ∈ witness.val, ∀ other ∈ witness.val, edge ≠ other →
    dist (state.1 edge).2 (state.1 other).2 ≤ D.epsUpsilon

private theorem witness_exists_iff_weak_atom {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (atom : M.Atom)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    (∃ witness : q1217ActualWeakAtomPortWitness M atom,
      weakAtomPortWitnessValid D atom state witness) ↔
      M.definition1216WeaklyDegenerateAtom (q1217PhysicalStateData D state) atom := by
  constructor
  · rintro ⟨witness, valid⟩
    have pair := Finset.mem_powersetCard.mp witness.property.1
    obtain ⟨edge, other, different, same⟩ := Finset.card_eq_two.mp pair.2
    have edgeMember : edge ∈ witness.val := by rw [same]; simp
    have otherMember : other ∈ witness.val := by rw [same]; simp
    exact ⟨edge, other, witness.property.2, pair.1 edgeMember,
      pair.1 otherMember, different, valid edge edgeMember other otherMember different⟩
  · rintro ⟨edge, other, kind, incident, otherIncident, different, near⟩
    have subset : ({edge, other} : Finset M.Edge) ⊆ M.edgesAtAtom atom := by
      intro selected member
      simp only [Finset.mem_insert, Finset.mem_singleton] at member
      rcases member with rfl | rfl
      · exact incident
      · exact otherIncident
    have pair : ({edge, other} : Finset M.Edge) ∈ (M.edgesAtAtom atom).powersetCard 2 :=
      Finset.mem_powersetCard.mpr ⟨subset, by simp [different]⟩
    let witness : q1217ActualWeakAtomPortWitness M atom := ⟨{edge, other}, pair, kind⟩
    refine ⟨witness, ?_⟩
    intro first firstMember second secondMember distinct
    change first ∈ ({edge, other} : Finset M.Edge) at firstMember
    change second ∈ ({edge, other} : Finset M.Edge) at secondMember
    change dist (state.1 edge).2 (state.1 other).2 ≤ D.epsUpsilon at near
    simp only [Finset.mem_insert, Finset.mem_singleton] at firstMember secondMember
    rcases firstMember with rfl | rfl
    · rcases secondMember with rfl | rfl
      · exact False.elim (distinct rfl)
      · exact near
    · rcases secondMember with rfl | rfl
      · simpa only [dist_comm] using near
      · exact False.elim (distinct rfl)

private theorem witness_event_measurable {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (atom : M.Atom)
    (witness : q1217ActualWeakAtomPortWitness M atom) :
    MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M |
      weakAtomPortWitnessValid D atom state witness} := by
  unfold weakAtomPortWitnessValid
  measurability

/-- One optional finite witness code per original atom. -/
abbrev q1217ActualWeakAtomPortWitnessProfile (M : RawIncidence) :=
  ∀ atom : M.Atom, Fin (Fintype.card (Option (q1217ActualWeakAtomPortWitness M atom)))

private def witnessProfile {M : RawIncidence} {d : ℕ} (D : M.SplittingData d)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    q1217ActualWeakAtomPortWitnessProfile M :=
  fun atom => q1217FiniteWitnessCode (weakAtomPortWitnessValid D atom) state

/-- Definition8.9 on the SAME actual all-edge physical state carrier.
The enumeration and tie breaking are fixed before the physical state. -/
def q1217ActualWeakAtomPortWitnessSplitting {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) : Splitting (Definition73AllEdgeRealAssociatedVariables d M) where
  numCases := Fintype.card (q1217ActualWeakAtomPortWitnessProfile M)
  subCase state := Fintype.equivFin _ (witnessProfile D state)

/-- Decode the original atom's fixed unordered pair or absent choice. -/
def q1217ActualWeakAtomPortWitnessChoice {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d)
    (code : Fin (q1217ActualWeakAtomPortWitnessSplitting D).numCases) (atom : M.Atom) :
    Option (q1217ActualWeakAtomPortWitness M atom) :=
  (Fintype.equivFin (Option (q1217ActualWeakAtomPortWitness M atom))).symm
    (((Fintype.equivFin (q1217ActualWeakAtomPortWitnessProfile M)).symm code) atom)

private theorem part_choice_eq {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d)
    (code : Fin (q1217ActualWeakAtomPortWitnessSplitting D).numCases)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (part : (q1217ActualWeakAtomPortWitnessSplitting D).Part code state) (atom : M.Atom) :
    q1217FiniteWitnessChoice (weakAtomPortWitnessValid D atom) state =
      q1217ActualWeakAtomPortWitnessChoice D code atom := by
  change Fintype.equivFin (q1217ActualWeakAtomPortWitnessProfile M) (witnessProfile D state) = code at part
  have profile := (Fintype.equivFin (q1217ActualWeakAtomPortWitnessProfile M)).apply_eq_iff_eq_symm_apply.mp part
  have coordinate := congrFun profile atom
  change (Fintype.equivFin (Option (q1217ActualWeakAtomPortWitness M atom))).symm
      (q1217FiniteWitnessCode (weakAtomPortWitnessValid D atom) state) = _
  exact congrArg (Fintype.equivFin (Option (q1217ActualWeakAtomPortWitness M atom))).symm coordinate

private theorem splitting_measurable {M : RawIncidence} {d : ℕ} (D : M.SplittingData d) :
    Measurable (q1217ActualWeakAtomPortWitnessSplitting D).subCase := by
  apply measurable_to_countable'
  intro code
  have description : (q1217ActualWeakAtomPortWitnessSplitting D).subCase ⁻¹' {code} =
      ⋂ atom : M.Atom, {state : Definition73AllEdgeRealAssociatedVariables d M |
        q1217FiniteWitnessCode (weakAtomPortWitnessValid D atom) state =
          ((Fintype.equivFin (q1217ActualWeakAtomPortWitnessProfile M)).symm code) atom} := by
    ext state
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    change Fintype.equivFin (q1217ActualWeakAtomPortWitnessProfile M) (witnessProfile D state) = code ↔ _
    rw [(Fintype.equivFin (q1217ActualWeakAtomPortWitnessProfile M)).apply_eq_iff_eq_symm_apply]
    exact funext_iff
  rw [description]
  apply MeasurableSet.iInter
  intro atom
  exact (measurableSet_singleton _).preimage
    (q1217_finite_witness_code_measurable (weakAtomPortWitnessValid D atom)
      (witness_event_measurable D atom))

/-- At most six unordered pairs, from the actual four incident edges.
The C-kind filter cannot enlarge the original pair carrier. -/
theorem q1217_actual_weak_atom_port_witness_card (M : RawIncidence)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts) (atom : M.Atom) :
    Fintype.card (q1217ActualWeakAtomPortWitness M atom) ≤ 6 := by
  let forget : q1217ActualWeakAtomPortWitness M atom →
      {pair // pair ∈ (M.edgesAtAtom atom).powersetCard 2} :=
    fun witness => ⟨witness.val, witness.property.1⟩
  have injective : Function.Injective forget := by
    intro first second same
    apply Subtype.ext
    exact congrArg (fun pair : {pair : Finset M.Edge //
      pair ∈ (M.edgesAtAtom atom).powersetCard 2} => pair.val) same
  calc
    Fintype.card (q1217ActualWeakAtomPortWitness M atom)
        ≤ Fintype.card {pair // pair ∈ (M.edgesAtAtom atom).powersetCard 2} :=
      Fintype.card_le_of_injective forget injective
    _ = ((M.edgesAtAtom atom).powersetCard 2).card := Fintype.card_coe _
    _ = 6 := by
      rw [Finset.card_powersetCard, M.card_edgesAtAtom path acyclic top bottom atom]
      exact (by decide : Nat.choose 4 2 = 6)

private theorem splitting_numCases_le (M : RawIncidence)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {d : ℕ} (D : M.SplittingData d) :
    (q1217ActualWeakAtomPortWitnessSplitting D).numCases ≤ 7 ^ M.atomCount := by
  change Fintype.card (∀ atom : M.Atom,
    Fin (Fintype.card (Option (q1217ActualWeakAtomPortWitness M atom)))) ≤ _
  rw [Fintype.card_pi]
  calc
    _ ≤ ∏ _atom : M.Atom, (7 : ℕ) := by
      apply Finset.prod_le_prod
      intro atom _member
      rw [Fintype.card_fin, Fintype.card_option]
      exact Nat.add_le_add_right (q1217_actual_weak_atom_port_witness_card M path acyclic top bottom atom) 1
    _ = 7 ^ M.atomCount := by
      rw [Finset.prod_const, Finset.card_univ, Identity.card]

private theorem splitting_numCases_pos {M : RawIncidence} {d : ℕ} (D : M.SplittingData d) :
    0 < (q1217ActualWeakAtomPortWitnessSplitting D).numCases := by
  change 0 < Fintype.card (q1217ActualWeakAtomPortWitnessProfile M)
  apply Fintype.card_pos_iff.mpr
  exact ⟨fun atom => Fintype.equivFin (Option (q1217ActualWeakAtomPortWitness M atom)) none⟩

/-- The literal classifier and every part are measurable, with at most
seven choices per atom and exactly one case when there are no atoms. -/
theorem q1217_actual_weak_atom_port_witness_splitting_measurable_and_numCases
    (M : RawIncidence) (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {d : ℕ} (D : M.SplittingData d) :
    Measurable (q1217ActualWeakAtomPortWitnessSplitting D).subCase ∧
      (q1217ActualWeakAtomPortWitnessSplitting D).numCases ≤ 7 ^ M.atomCount ∧
      (∀ code : Fin (q1217ActualWeakAtomPortWitnessSplitting D).numCases,
        MeasurableSet {state | (q1217ActualWeakAtomPortWitnessSplitting D).Part code state}) ∧
      0 < (q1217ActualWeakAtomPortWitnessSplitting D).numCases ∧
      (M.atomCount = 0 → (q1217ActualWeakAtomPortWitnessSplitting D).numCases = 1) := by
  have measurable := splitting_measurable D
  have bound := splitting_numCases_le M path acyclic top bottom D
  have positive := splitting_numCases_pos D
  refine ⟨measurable, bound,
    OriginalSplittingIntegralSemantics.measurableSet_part _ measurable, positive, ?_⟩
  intro empty
  rw [empty, pow_zero] at bound
  omega

/-- Presence in a fixed cell is exactly original weak-atom degeneracy.
Neither the atom nor its incident witness is reselected at another point. -/
theorem q1217_actual_weak_atom_port_witness_part_weak_iff {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d)
    (code : Fin (q1217ActualWeakAtomPortWitnessSplitting D).numCases)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (part : (q1217ActualWeakAtomPortWitnessSplitting D).Part code state) (atom : M.Atom) :
    M.definition1216WeaklyDegenerateAtom (q1217PhysicalStateData D state) atom ↔
      q1217ActualWeakAtomPortWitnessChoice D code atom ≠ none := by
  have present := q1217_finite_witness_choice_present_iff (weakAtomPortWitnessValid D atom) state
  rw [part_choice_eq D code state part atom] at present
  have original := witness_exists_iff_weak_atom D atom state
  exact original.symm.trans (present.symm.trans Option.ne_none_iff_exists'.symm)

/-- None means that no actual different incident edge pair makes the
original C-atom weak at this point of the same part. -/
theorem q1217_actual_weak_atom_port_witness_part_none_iff {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d)
    (code : Fin (q1217ActualWeakAtomPortWitnessSplitting D).numCases)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (part : (q1217ActualWeakAtomPortWitnessSplitting D).Part code state) (atom : M.Atom) :
    q1217ActualWeakAtomPortWitnessChoice D code atom = none ↔
      ∀ edge other : M.Edge,
        ¬ M.definition1216WeaklyDegenerateAtomVia (q1217PhysicalStateData D state) atom edge other := by
  have weak := q1217_actual_weak_atom_port_witness_part_weak_iff D code state part atom
  constructor
  · intro absent edge other via
    exact (weak.mp ⟨edge, other, via⟩) absent
  · intro invalid
    by_contra present
    obtain ⟨edge, other, via⟩ := weak.mpr present
    exact invalid edge other via

/-- The two literal edges are chosen from the static unordered pair
BEFORE every point of the cell. The same Via certificate works uniformly. -/
theorem q1217_actual_weak_atom_port_witness_uniform_via {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d)
    (code : Fin (q1217ActualWeakAtomPortWitnessSplitting D).numCases) (atom : M.Atom)
    (witness : q1217ActualWeakAtomPortWitness M atom)
    (chosen : q1217ActualWeakAtomPortWitnessChoice D code atom = some witness) :
    ∃ edge other : M.Edge, witness.val = {edge, other} ∧ M.atomKind atom = .C ∧
      edge ∈ M.edgesAtAtom atom ∧ other ∈ M.edgesAtAtom atom ∧ edge ≠ other ∧
      ∀ state : Definition73AllEdgeRealAssociatedVariables d M,
        (q1217ActualWeakAtomPortWitnessSplitting D).Part code state →
        M.definition1216WeaklyDegenerateAtomVia (q1217PhysicalStateData D state) atom edge other := by
  have pair := Finset.mem_powersetCard.mp witness.property.1
  obtain ⟨edge, other, different, same⟩ := Finset.card_eq_two.mp pair.2
  have edgeMember : edge ∈ witness.val := by rw [same]; simp
  have otherMember : other ∈ witness.val := by rw [same]; simp
  have incident := pair.1 edgeMember
  have otherIncident := pair.1 otherMember
  refine ⟨edge, other, same, witness.property.2, incident, otherIncident, different, ?_⟩
  intro state part
  have specification := q1217_finite_witness_choice_spec (weakAtomPortWitnessValid D atom) state
  rw [part_choice_eq D code state part atom, chosen] at specification
  exact ⟨witness.property.2, incident, otherIncident, different,
    specification edge edgeMember other otherMember different⟩

end
end Boltzmann.HardSphere

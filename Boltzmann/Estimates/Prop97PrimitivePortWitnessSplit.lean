module

public import Boltzmann.Estimates.Prop1217ActualUniformStrongPairPorts
public import Boltzmann.Molecule.ActualOperationWord
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators

/-!
# A finite original-source primitive-port witness splitting

Only k fixed port pairs are enumerated. Their primitive and raw pair geometry
are static, and their atom pairs are disjoint. The first witness whose k pairs
are near in both physical coordinates determines a cell; one final cell keeps
the states with no such witness. This is a measurable splitting of the entire
literal ALL-edge state carrier and performs no cuts.

The large cells keep the witness's original ports outside the state quantifier.
No rho threshold, exception-cardinality budget, or integral estimate is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.Molecule.RawIncidence.OperationTree.P818

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Static original-source geometry of k port pairs. The atoms are the actual
port owners, so there is no additional atom choice in the enumeration. -/
def q97PrimitivePortWitnessPredicate (data : MoleculeData) (k : ℕ)
    (ports : Fin k → data.incidence.Port × data.incidence.Port) : Prop :=
  (∀ i,
    let first := data.incidence.portAtom (ports i).1
    let second := data.incidence.portAtom (ports i).2
    first ≠ second ∧
      data.incidence.PrimitivePair data.layers first second ∧
      (data.incidence.pairPiece first second).IsFortyFour ∧
      (data.incidence.pairPiece first second).IsFreePort (ports i).1 ∧
      (data.incidence.pairPiece first second).IsFreePort (ports i).2 ∧
      (data.incidence.pairPiece first second).RegularAfterFixing (ports i).1 ∧
      (data.incidence.pairPiece first second).RegularAfterFixing (ports i).2 ∧
      (data.incidence.IsThirtyThreeAAfterFixing Finset.univ first second (ports i).2 ∨
        data.incidence.IsThirtyThreeAAfterFixing Finset.univ second first (ports i).1)) ∧
    ∀ i j, i ≠ j → Disjoint
      ({data.incidence.portAtom (ports i).1,
        data.incidence.portAtom (ports i).2} : Finset data.incidence.Atom)
      {data.incidence.portAtom (ports j).1, data.incidence.portAtom (ports j).2}

/-- A genuine k-witness, chosen before any physical state is read. -/
abbrev q97PrimitivePortWitness (data : MoleculeData) (k : ℕ) :=
  {ports : Fin k → data.incidence.Port × data.incidence.Port //
    q97PrimitivePortWitnessPredicate data k ports}

/-- Both actual physical near inequalities, on the same fixed witness ports. -/
def q97PrimitivePortNearEvent (data : MoleculeData) {d k : ℕ}
    (D : data.incidence.SplittingData d) (witness : q97PrimitivePortWitness data k) :
    Set (Definition94Variables d data.incidence) :=
  {z | ∀ i : Fin k,
    dist (z.1 (data.incidence.portEdge (witness.val i).1)).1
        (z.1 (data.incidence.portEdge (witness.val i).2)).1 ≤ D.epsOneMinusUpsilon ∧
      dist (z.1 (data.incidence.portEdge (witness.val i).1)).2
        (z.1 (data.incidence.portEdge (witness.val i).2)).2 ≤ D.epsOneMinusUpsilon}

theorem q97_primitive_port_near_event_measurable (data : MoleculeData) {d k : ℕ}
    (D : data.incidence.SplittingData d) (witness : q97PrimitivePortWitness data k) :
    MeasurableSet (q97PrimitivePortNearEvent data D witness) := by
  have phase (e : data.incidence.Edge) :
      Measurable (fun z : Definition94Variables d data.incidence => z.1 e) :=
    (measurable_pi_apply e).comp measurable_fst
  have description : q97PrimitivePortNearEvent data D witness =
      ⋂ i : Fin k, {z : Definition94Variables d data.incidence |
        dist (z.1 (data.incidence.portEdge (witness.val i).1)).1
            (z.1 (data.incidence.portEdge (witness.val i).2)).1 ≤ D.epsOneMinusUpsilon ∧
          dist (z.1 (data.incidence.portEdge (witness.val i).1)).2
            (z.1 (data.incidence.portEdge (witness.val i).2)).2 ≤ D.epsOneMinusUpsilon} := by
    ext z
    simp only [q97PrimitivePortNearEvent, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [description]
  refine MeasurableSet.iInter fun i => ?_
  exact (measurableSet_le
      ((phase (data.incidence.portEdge (witness.val i).1)).fst.dist
        (phase (data.incidence.portEdge (witness.val i).2)).fst) measurable_const).inter
    (measurableSet_le
      ((phase (data.incidence.portEdge (witness.val i).1)).snd.dist
        (phase (data.incidence.portEdge (witness.val i).2)).snd) measurable_const)

/-- The subtype of true static witnesses is no larger than all k port pairs. -/
theorem q97_primitive_port_witness_count (data : MoleculeData) (k : ℕ) :
    Fintype.card (q97PrimitivePortWitness data k) ≤ data.incidence.portCount ^ (2 * k) := by
  calc
    Fintype.card (q97PrimitivePortWitness data k)
        ≤ Fintype.card (Fin k → data.incidence.Port × data.incidence.Port) :=
      Fintype.card_subtype_le _
    _ = (data.incidence.portCount * data.incidence.portCount) ^ k := by
      simp only [Fintype.card_pi_const, Fintype.card_prod, Identity.card]
    _ = (data.incidence.portCount ^ 2) ^ k := by rw [pow_two]
    _ = data.incidence.portCount ^ (2 * k) := (pow_mul _ _ _).symm

private def firstHitCell {V : Type} (n : ℕ) (events : Fin n → Set V)
    (code : Fin (n + 1)) : Set V :=
  if early : code.val < n then
    events ⟨code.val, early⟩ ∩ {z | ∀ i : Fin n, i.val < code.val → z ∉ events i}
  else {z | ∀ i : Fin n, z ∉ events i}

private theorem firstHitCell_measurable {V : Type} [MeasurableSpace V]
    (n : ℕ) (events : Fin n → Set V) (measurable : ∀ i, MeasurableSet (events i))
    (code : Fin (n + 1)) : MeasurableSet (firstHitCell n events code) := by
  by_cases early : code.val < n
  · rw [firstHitCell, dite_eq_left early]
    have description : {z : V | ∀ i : Fin n, i.val < code.val → z ∉ events i} =
        ⋂ i : Fin n, if i.val < code.val then (events i)ᶜ else Set.univ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      apply forall_congr'
      intro i
      by_cases before : i.val < code.val <;> simp [before]
    rw [description]
    refine (measurable _).inter (MeasurableSet.iInter fun i => ?_)
    split_ifs
    · exact (measurable i).compl
    · exact MeasurableSet.univ
  · rw [firstHitCell, dite_eq_right early]
    have description : {z : V | ∀ i : Fin n, z ∉ events i} =
        ⋂ i : Fin n, (events i)ᶜ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
    rw [description]
    exact MeasurableSet.iInter fun i => (measurable i).compl

private theorem firstHitCell_wellFormed {V : Type}
    (n : ℕ) (events : Fin n → Set V) :
    RawIncidence.OperationTree.SplitWellFormed (firstHitCell n events) := by
  intro z
  by_cases found : ∃ i : Fin n, z ∈ events i
  · let hits := Finset.univ.filter fun i : Fin n => z ∈ events i
    have hitsNonempty : hits.Nonempty := by
      obtain ⟨i, member⟩ := found
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, member⟩⟩
    let first := hits.min' hitsNonempty
    have nearFirst : z ∈ events first :=
      (Finset.mem_filter.mp (Finset.min'_mem hits hitsNonempty)).2
    have least (i : Fin n) (member : z ∈ events i) : first.val ≤ i.val := by
      have order : first ≤ i :=
        Finset.min'_le hits i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, member⟩)
      exact order
    refine ⟨first.castSucc, ?_, ?_⟩
    · unfold firstHitCell
      simp only [Fin.val_castSucc, dite_eq_left first.isLt]
      refine ⟨nearFirst, ?_⟩
      intro i before member
      have order := least i member
      omega
    · intro other member
      by_cases early : other.val < n
      · rw [firstHitCell, dite_eq_left early] at member
        have order := least ⟨other.val, early⟩ member.1
        change first.val ≤ other.val at order
        have notBefore : ¬ first.val < other.val := fun before =>
          member.2 first before nearFirst
        apply Fin.ext
        change other.val = first.val
        omega
      · rw [firstHitCell, dite_eq_right early] at member
        exact False.elim (member first nearFirst)
  · refine ⟨Fin.last n, ?_, ?_⟩
    · unfold firstHitCell
      simp only [Fin.val_last, dite_eq_right (Nat.lt_irrefl n)]
      exact fun i member => found ⟨i, member⟩
    · intro other member
      by_cases early : other.val < n
      · rw [firstHitCell, dite_eq_left early] at member
        exact False.elim (found ⟨⟨other.val, early⟩, member.1⟩)
      · apply Fin.ext
        change other.val = n
        have bound := other.isLt
        omega

/-- A fixed finite enumeration of the genuine static witnesses. -/
def q97PrimitivePortWitnessAt (data : MoleculeData) (k : ℕ)
    (code : Fin (Fintype.card (q97PrimitivePortWitness data k))) :
    q97PrimitivePortWitness data k :=
  (Fintype.equivFin (q97PrimitivePortWitness data k)).symm code

/-- First satisfying witness cells and one final no-witness cell. -/
def q97PrimitivePortWitnessCell (data : MoleculeData) {d : ℕ}
    (D : data.incidence.SplittingData d) (k : ℕ)
    (code : Fin (Fintype.card (q97PrimitivePortWitness data k) + 1)) :
    Set (Definition94Variables d data.incidence) :=
  firstHitCell (Fintype.card (q97PrimitivePortWitness data k))
    (fun i => q97PrimitivePortNearEvent data D (q97PrimitivePortWitnessAt data k i)) code

theorem q97_primitive_port_witness_cell_measurable (data : MoleculeData) {d : ℕ}
    (D : data.incidence.SplittingData d) (k : ℕ)
    (code : Fin (Fintype.card (q97PrimitivePortWitness data k) + 1)) :
    MeasurableSet (q97PrimitivePortWitnessCell data D k code) :=
  firstHitCell_measurable _ _
    (fun i => q97_primitive_port_near_event_measurable data D
      (q97PrimitivePortWitnessAt data k i)) code

theorem q97_primitive_port_witness_cell_partition (data : MoleculeData) {d : ℕ}
    (D : data.incidence.SplittingData d) (k : ℕ) :
    RawIncidence.OperationTree.SplitWellFormed (q97PrimitivePortWitnessCell data D k) :=
  firstHitCell_wellFormed _ _

/-- The actual original-source operation tree performs this single split. -/
def q97PrimitivePortWitnessTree (data : MoleculeData) {d : ℕ}
    (D : data.incidence.SplittingData d) (k : ℕ) :
    RawIncidence.OperationTree data.incidence (Definition94Variables d data.incidence) :=
  .split (Fintype.card (q97PrimitivePortWitness data k) + 1)
    (q97PrimitivePortWitnessCell data D k) (fun _ => .leaf)

theorem q97_primitive_port_witness_tree_certified (data : MoleculeData) {d : ℕ}
    (D : data.incidence.SplittingData d) (k : ℕ) :
    SplitCertified (q97PrimitivePortWitnessTree data D k) :=
  ⟨q97_primitive_port_witness_cell_partition data D k,
    q97_primitive_port_witness_cell_measurable data D k, fun _ => True.intro⟩

theorem q97_primitive_port_witness_tree_noCut (data : MoleculeData) {d : ℕ}
    (D : data.incidence.SplittingData d) (k : ℕ) :
    Boltzmann.Molecule.ActualProfileCutTree.P818.NoCut
      (q97PrimitivePortWitnessTree data D k) :=
  fun _ => True.intro

theorem q97_primitive_port_witness_tree_cases (data : MoleculeData) {d : ℕ}
    (D : data.incidence.SplittingData d) (k : ℕ) :
    (q97PrimitivePortWitnessTree data D k).subCases =
      Fintype.card (q97PrimitivePortWitness data k) + 1 := by
  simp only [q97PrimitivePortWitnessTree, RawIncidence.OperationTree.subCases,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

theorem q97_primitive_port_witness_tree_cases_le (data : MoleculeData) {d : ℕ}
    (D : data.incidence.SplittingData d) (k : ℕ) :
    (q97PrimitivePortWitnessTree data D k).subCases ≤ data.incidence.portCount ^ (2 * k) + 1 := by
  rw [q97_primitive_port_witness_tree_cases]
  exact Nat.add_le_add_right (q97_primitive_port_witness_count data k) 1

/-- A large cell satisfies all near tests on its own fixed witness. -/
theorem q97_primitive_port_witness_cell_near (data : MoleculeData) {d : ℕ}
    (D : data.incidence.SplittingData d) (k : ℕ)
    (code : Fin (Fintype.card (q97PrimitivePortWitness data k))) :
    q97PrimitivePortWitnessCell data D k code.castSucc ⊆
      q97PrimitivePortNearEvent data D (q97PrimitivePortWitnessAt data k code) := by
  intro z member
  unfold q97PrimitivePortWitnessCell firstHitCell at member
  simp only [Fin.val_castSucc, dite_eq_left code.isLt] at member
  exact member.1

/-- The final cell excludes every true static witness, including those not
chosen by the first-hit rule. This exact identity is the none-budget input. -/
theorem q97_primitive_port_witness_none_cell (data : MoleculeData) {d : ℕ}
    (D : data.incidence.SplittingData d) (k : ℕ) :
    q97PrimitivePortWitnessCell data D k
        (Fin.last (Fintype.card (q97PrimitivePortWitness data k))) =
      {z | ∀ witness : q97PrimitivePortWitness data k,
        z ∉ q97PrimitivePortNearEvent data D witness} := by
  ext z
  rw [q97PrimitivePortWitnessCell, firstHitCell,
    dite_eq_right (show ¬ (Fin.last (Fintype.card (q97PrimitivePortWitness data k))).val <
      Fintype.card (q97PrimitivePortWitness data k) from Nat.lt_irrefl _)]
  constructor
  · intro absent witness
    simpa only [q97PrimitivePortWitnessAt, Equiv.symm_apply_apply] using
      absent (Fintype.equivFin (q97PrimitivePortWitness data k) witness)
  · intro absent code
    exact absent (q97PrimitivePortWitnessAt data k code)

/-- Every large-cell pair is primitive and uniformly strong with precisely
the ports recorded by this same witness before the state is read. -/
theorem q97_primitive_port_witness_large_uniform (data : MoleculeData) {d : ℕ}
    (D : data.incidence.SplittingData d) (k : ℕ)
    (code : Fin (Fintype.card (q97PrimitivePortWitness data k))) (i : Fin k) :
    let witness := q97PrimitivePortWitnessAt data k code
    let first := data.incidence.portAtom (witness.val i).1
    let second := data.incidence.portAtom (witness.val i).2
    data.incidence.PrimitivePair data.layers first second ∧
      data.incidence.ActualUniformStrongPairPorts D
        (q97PrimitivePortWitnessCell data D k code.castSucc) first second := by
  intro witness first second
  obtain ⟨different, primitive, shape, freeFirst, freeSecond, regularFirst,
    regularSecond, after⟩ := witness.property.1 i
  refine ⟨primitive, different, (witness.val i).1, (witness.val i).2, rfl, rfl,
    shape, freeFirst, freeSecond, regularFirst, regularSecond, after, ?_, ?_⟩
  · intro z member
    exact (q97_primitive_port_witness_cell_near data D k code member i).1
  · intro z member
    exact (q97_primitive_port_witness_cell_near data D k code member i).2

end
end Boltzmann.HardSphere

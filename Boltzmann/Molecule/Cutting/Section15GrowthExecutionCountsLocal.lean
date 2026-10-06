module

public import Boltzmann.Molecule.Cutting.Section15GrowthExecutionActual

/-!
# Local exact shape-count profiles for growth execution

Locked source context: arXiv:2408.07818v3, Proposition 15.1 case (1),
page 186. All counts are on actual complete outputs. The profile is a
proved conclusion of each literal phase, not an input certificate.
The two-sided closure-cleanup source-order qualification is unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

/-- Actual singleton or A-shape excludes both unwanted pair species. -/
theorem section15Growth_shape_exclusions (N : RawIncidence) {S A : Finset N.Atom}
    (shape : N.PieceIsTwo S A ∨ N.PieceIsThree S A ∨ N.PieceIsFour S A ∨
      N.PieceIsThirtyThreeA S A) : ¬ N.PieceIsThirtyThreeB S A ∧ ¬ N.PieceIsFortyFour S A := by
  have alternatives : A.card = 1 ∨ N.PieceIsThirtyThreeA S A := by
    rcases shape with two | three | four | pair
    · exact Or.inl (N.card_eq_one_of_pieceIsTwo two)
    · exact Or.inl (N.card_eq_one_of_pieceIsThree three)
    · exact Or.inl (N.card_eq_one_of_pieceIsFour four)
    · exact Or.inr pair
  constructor
  · intro bad
    rcases alternatives with one | pair
    · have two := N.card_eq_two_of_pieceIsThirtyThree bad.1
      omega
    · exact bad.2 pair
  · intro bad
    rcases alternatives with one | pair
    · have two := N.card_eq_two_of_pieceIsFortyFour bad
      omega
    · obtain ⟨m, n, _, carrier, _⟩ := pair.1
      have member : m ∈ A := by rw [carrier]; simp
      have three := N.pieceDegree_eq_three_of_pieceIsThirtyThree pair.1 m member
      have four := N.pieceDegree_eq_four_of_pieceIsFortyFour bad m member
      omega

/-- Exact actual counts and elementary shape of one constructed output list. -/
def Section15GrowthOutputProfile (outputs : List MoleculeData) (two three four pairs : ℕ) : Prop :=
  section15ActualOutputCount (fun N => N.PieceIsTwo Finset.univ Finset.univ) outputs = two ∧
  section15ActualOutputCount (fun N => N.PieceIsThree Finset.univ Finset.univ) outputs = three ∧
  section15ActualOutputCount (fun N => N.PieceIsFour Finset.univ Finset.univ) outputs = four ∧
  section15ActualOutputCount (fun N => N.PieceIsThirtyThreeA Finset.univ Finset.univ) outputs = pairs ∧
  ∀ output ∈ outputs,
    output.incidence.PieceIsElementary Finset.univ Finset.univ ∧
    ¬ output.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
    ¬ output.incidence.PieceIsFortyFour Finset.univ Finset.univ

theorem Section15GrowthOutputProfile.append {left right : List MoleculeData}
    {t₁ t₂ h₁ h₂ f₁ f₂ a₁ a₂ : ℕ}
    (first : Section15GrowthOutputProfile left t₁ h₁ f₁ a₁)
    (second : Section15GrowthOutputProfile right t₂ h₂ f₂ a₂) :
    Section15GrowthOutputProfile (left ++ right) (t₁+t₂) (h₁+h₂) (f₁+f₂) (a₁+a₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [section15ActualOutputCount_append, first.1, second.1]
  · rw [section15ActualOutputCount_append, first.2.1, second.2.1]
  · rw [section15ActualOutputCount_append, first.2.2.1, second.2.2.1]
  · rw [section15ActualOutputCount_append, first.2.2.2.1, second.2.2.2.1]
  · intro output member
    exact (List.mem_append.mp member).elim (first.2.2.2.2 output) (second.2.2.2.2 output)

private theorem count_all (P : RawIncidence → Prop) (outputs : List MoleculeData)
    (all : ∀ output ∈ outputs, P output.incidence) :
    section15ActualOutputCount P outputs = outputs.length := by
  unfold section15ActualOutputCount
  rw [List.filter_eq_self.mpr (fun output member => decide_eq_true (all output member))]

private theorem count_none (P : RawIncidence → Prop) (outputs : List MoleculeData)
    (none : ∀ output ∈ outputs, ¬ P output.incidence) :
    section15ActualOutputCount P outputs = 0 := by
  unfold section15ActualOutputCount
  have empty : outputs.filter (fun output => decide (P output.incidence)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro output member
    simpa only [decide_eq_true_eq] using none output member
  rw [empty]
  rfl

private theorem count_partition (P Q : RawIncidence → Prop) (outputs : List MoleculeData)
    (cover : ∀ output ∈ outputs, P output.incidence ∨ Q output.incidence)
    (apart : ∀ output ∈ outputs, ¬ (P output.incidence ∧ Q output.incidence)) :
    section15ActualOutputCount P outputs + section15ActualOutputCount Q outputs = outputs.length := by
  induction outputs with
  | nil => rfl
  | cons output rest ih =>
      have tail := ih (fun n hn => cover n (List.mem_cons_of_mem _ hn))
        (fun n hn => apart n (List.mem_cons_of_mem _ hn))
      have current := cover output List.mem_cons_self
      have disjoint := apart output List.mem_cons_self
      by_cases p : P output.incidence
      · have q : ¬ Q output.incidence := fun q => disjoint ⟨p, q⟩
        simp [section15ActualOutputCount] at tail
        simp [section15ActualOutputCount, p, q]
        omega
      · have q : Q output.incidence := current.resolve_left p
        simp [section15ActualOutputCount] at tail
        simp [section15ActualOutputCount, p, q]
        omega

/-- Degree-two singleton shape excludes every other growth output type. -/
theorem section15Growth_two_exclusions (N : RawIncidence) {S A : Finset N.Atom}
    (two : N.PieceIsTwo S A) :
    ¬ N.PieceIsThree S A ∧ ¬ N.PieceIsFour S A ∧ ¬ N.PieceIsThirtyThreeA S A := by
  have scalar (d : ℕ) (different : d ≠ 2)
      (shape : ∃ n, A = {n} ∧ N.pieceDegree S A n = d) : False := by
    obtain ⟨n, nEq, nDegree, _⟩ := two
    obtain ⟨m, mEq, degree⟩ := shape
    have equal := Finset.singleton_injective (nEq.symm.trans mEq)
    subst m
    exact different (degree.symm.trans nDegree)
  refine ⟨scalar 3 (by decide), scalar 4 (by decide), ?_⟩
  intro shape
  have one := N.card_eq_one_of_pieceIsTwo two
  have two := N.card_eq_two_of_pieceIsThirtyThree shape.1
  omega

/-- Degree-three singleton shape excludes two/four and two-atom pairs. -/
theorem section15Growth_three_exclusions (N : RawIncidence) {S A : Finset N.Atom}
    (three : N.PieceIsThree S A) :
    ¬ N.PieceIsTwo S A ∧ ¬ N.PieceIsFour S A ∧ ¬ N.PieceIsThirtyThreeA S A := by
  refine ⟨fun two => (section15Growth_two_exclusions N two).1 three, ?_, ?_⟩
  · rintro ⟨m, mEq, degree⟩
    obtain ⟨n, nEq, nDegree⟩ := three
    have equal := Finset.singleton_injective (nEq.symm.trans mEq)
    subst m
    omega
  · intro shape
    have one := N.card_eq_one_of_pieceIsThree three
    have two := N.card_eq_two_of_pieceIsThirtyThree shape.1
    omega

theorem section15Growth_profile_of_twos (outputs : List MoleculeData) (count : ℕ)
    (length : outputs.length = count)
    (shapes : ∀ output ∈ outputs, output.incidence.PieceIsTwo Finset.univ Finset.univ) :
    Section15GrowthOutputProfile outputs count 0 0 0 := by
  refine ⟨(count_all _ outputs shapes).trans length, ?_, ?_, ?_, ?_⟩
  · exact count_none _ outputs (fun o ho => (section15Growth_two_exclusions o.incidence (shapes o ho)).1)
  · exact count_none _ outputs (fun o ho => (section15Growth_two_exclusions o.incidence (shapes o ho)).2.1)
  · exact count_none _ outputs (fun o ho => (section15Growth_two_exclusions o.incidence (shapes o ho)).2.2)
  · exact fun o ho => ⟨o.incidence.pieceIsElementary_of_pieceIsTwo (shapes o ho),
      section15Growth_shape_exclusions o.incidence (Or.inl (shapes o ho))⟩

theorem section15Growth_profile_of_threes (outputs : List MoleculeData) (count : ℕ)
    (length : outputs.length = count)
    (shapes : ∀ output ∈ outputs, output.incidence.PieceIsThree Finset.univ Finset.univ) :
    Section15GrowthOutputProfile outputs 0 count 0 0 := by
  refine ⟨?_, (count_all _ outputs shapes).trans length, ?_, ?_, ?_⟩
  · exact count_none _ outputs (fun o ho => (section15Growth_three_exclusions o.incidence (shapes o ho)).1)
  · exact count_none _ outputs (fun o ho => (section15Growth_three_exclusions o.incidence (shapes o ho)).2.1)
  · exact count_none _ outputs (fun o ho => (section15Growth_three_exclusions o.incidence (shapes o ho)).2.2)
  · exact fun o ho => ⟨o.incidence.pieceIsElementary_of_pieceIsThree (shapes o ho),
      section15Growth_shape_exclusions o.incidence (Or.inr (Or.inl (shapes o ho)))⟩

private theorem count_union (P Q : RawIncidence → Prop) (outputs : List MoleculeData)
    (apart : ∀ output ∈ outputs, ¬ (P output.incidence ∧ Q output.incidence)) :
    section15ActualOutputCount P outputs + section15ActualOutputCount Q outputs =
      section15ActualOutputCount (fun N => P N ∨ Q N) outputs := by
  induction outputs with
  | nil => rfl
  | cons output rest ih =>
      have tail := ih (fun n hn => apart n (List.mem_cons_of_mem _ hn))
      have disjoint := apart output List.mem_cons_self
      by_cases p : P output.incidence
      · have q : ¬ Q output.incidence := fun q => disjoint ⟨p, q⟩
        simp [section15ActualOutputCount] at tail
        simp [section15ActualOutputCount, p, q]
        omega
      · by_cases q : Q output.incidence
        · simp [section15ActualOutputCount] at tail
          simp [section15ActualOutputCount, p, q]
          omega
        · simpa [section15ActualOutputCount, p, q] using tail

/-- The initial profile follows from its actual shape classification,
length, and already proved one-Four/one-A counts. -/
theorem section15Growth_profile_of_initial_shapes (outputs : List MoleculeData) (addedLength : ℕ)
    (length : outputs.length = addedLength + 1)
    (four : section15ActualOutputCount (fun N => N.PieceIsFour Finset.univ Finset.univ) outputs = 1)
    (pair : section15ActualOutputCount (fun N => N.PieceIsThirtyThreeA Finset.univ Finset.univ) outputs = 1)
    (shapes : ∀ output ∈ outputs,
      output.incidence.PieceIsThree Finset.univ Finset.univ ∨
      output.incidence.PieceIsFour Finset.univ Finset.univ ∨
      output.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ) :
    Section15GrowthOutputProfile outputs 0 (addedLength - 1) 1 1 := by
  have split := count_partition
    (fun N => N.PieceIsThree Finset.univ Finset.univ)
    (fun N => N.PieceIsFour Finset.univ Finset.univ ∨ N.PieceIsThirtyThreeA Finset.univ Finset.univ)
    outputs shapes (by
      intro output _ both
      exact both.2.elim (section15Growth_three_exclusions output.incidence both.1).2.1
        (section15Growth_three_exclusions output.incidence both.1).2.2)
  have union := count_union (fun N => N.PieceIsFour Finset.univ Finset.univ)
    (fun N => N.PieceIsThirtyThreeA Finset.univ Finset.univ) outputs (by
      intro output _ both
      have one := output.incidence.card_eq_one_of_pieceIsFour both.1
      have two := output.incidence.card_eq_two_of_pieceIsThirtyThree both.2.1
      omega)
  refine ⟨?_, ?_, four, pair, ?_⟩
  · apply count_none
    intro output member two
    have excluded := section15Growth_two_exclusions output.incidence two
    exact (shapes output member).elim excluded.1 (fun rest => rest.elim excluded.2.1 excluded.2.2)
  · rw [← union, four, pair, length] at split
    omega
  · intro output member
    refine ⟨?_, section15Growth_shape_exclusions output.incidence (Or.inr (shapes output member))⟩
    rcases shapes output member with three | four | pair
    · exact output.incidence.pieceIsElementary_of_pieceIsThree three
    · exact output.incidence.pieceIsElementary_of_pieceIsFour four
    · exact output.incidence.pieceIsElementary_of_pieceIsThirtyThreeA pair

/-- Exact paired-phase profile on the actual survivor-normalized replay. -/
theorem Section15OneBondGrowth.paired_actual_profile
    {h : M.BondOrientationWellFormed}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (noTwo : M.NoTwoOvSegments) {A B : Finset M.Atom} {added : List M.Atom}
    (growth : M.Section15OneBondGrowth h (M.section15X h A ∪ A) added B)
    (w : M.Section15TransversalWitness B) {m : M.Atom} (active : m ∈ M.section15XZero h B)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece (Finset.univ \ (M.section15X h A ∪ A))
      (Finset.univ \ (M.section15X h A ∪ A))).ToyCutIncidenceMap data.incidence) :
    Section15GrowthOutputProfile
      (growth.paired_actual path acyclic allC full top bottom noTwo active data wf stateMap).outputs
      0 (added.length - 1) 0 1 := by
  rw [growth.paired_actual_outputs]
  have outside := ((M.mem_section15XZero h B m).mp active).1
  have shapes := growth.cutPhase_actual_three_or_thirtyThreeA path acyclic allC full top bottom
    noTwo w outside data wf stateMap
  have counts := growth.cutPhase_actual_exact_counts path acyclic allC full top bottom
    noTwo w active data wf stateMap
  have length := (growth.cutPhase_actual_no_four path acyclic allC top bottom outside
    (Finset.disjoint_left.mpr (fun _ member old => (Finset.mem_sdiff.mp member).2 old))
    (Finset.sdiff_subset_sdiff_left _ (Finset.subset_univ _)) data wf stateMap).1
  have split := count_partition
    (fun N => N.PieceIsThree Finset.univ Finset.univ)
    (fun N => N.PieceIsThirtyThreeA Finset.univ Finset.univ) _ shapes
    (fun o _ pair => (section15Growth_three_exclusions o.incidence pair.1).2.2 pair.2)
  dsimp only at counts
  refine ⟨?_, ?_, counts.2, counts.1, ?_⟩
  · apply count_none
    intro output member two
    rcases shapes output member with three | pair
    · exact (section15Growth_two_exclusions output.incidence two).1 three
    · exact (section15Growth_two_exclusions output.incidence two).2.2 pair
  · rw [counts.1, length] at split
    omega
  · intro output member
    refine ⟨(shapes output member).elim output.incidence.pieceIsElementary_of_pieceIsThree
      output.incidence.pieceIsElementary_of_pieceIsThirtyThreeA, ?_⟩
    apply section15Growth_shape_exclusions output.incidence
    exact (shapes output member).elim (fun three => Or.inr (Or.inl three))
      (fun pair => Or.inr (Or.inr (Or.inr pair)))

end
end Boltzmann.Molecule.RawIncidence

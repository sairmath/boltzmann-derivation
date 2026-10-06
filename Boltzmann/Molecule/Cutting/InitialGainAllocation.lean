module

public import Boltzmann.Molecule.Cutting.InitialGainGoodness
public import Boltzmann.Molecule.InitialGainWeight

/-!
# Exact payment of selected bottom-end gains under cutting

The paying identity is a member of the original gain set. Atom-bearing
pieces receive just the original bottom ends whose unique ports they keep.
Original empty ends are a separate retained part, not an atom-only tally.
Disjoint atom cuts therefore partition the same original marks and split
their literal epsilon factors exactly. No set of isolates is recomputed
after a cut, and no newly created end is added to the payment set.

These identities are the gain ledger required by the corrected good
clauses used in Propositions 10.4(8), 12.15 and 12.17. They do not assert
any complete operation-sequence or physical integral bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.InitialGainAllocation

open Classical
noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

variable {data : MoleculeData}

/-- Incidence of the original bottom end at this atom set. -/
def AtAtoms (bottom : data.incidence.BottomEnd)
    (atoms : Finset data.incidence.Atom) : Prop :=
  ∃ port : data.incidence.Port,
    data.incidence.portEdge port = bottom.1 ∧ data.incidence.portAtom port ∈ atoms

/-- The selected gains paid by the atom-bearing part. -/
def onAtoms (gain : InitialGainSet data) (atoms : Finset data.incidence.Atom) :
    Finset data.incidence.BottomEnd :=
  gain.ends.filter fun bottom => AtAtoms bottom atoms

/-- The selected original empty ends, retained outside the atom components. -/
def onEmpty (gain : InitialGainSet data) : Finset data.incidence.BottomEnd :=
  gain.ends.filter fun bottom => data.incidence.edgeForm bottom.1 = .emptyEnd

/-- Literal scalar carried by the indicated original identities. -/
def weight (d : ℕ) (epsilon : ℝ) (paid : Finset data.incidence.BottomEnd) : ℝ :=
  initialLinkFarFactor d epsilon ^ paid.card

@[simp] theorem mem_onAtoms (gain : InitialGainSet data)
    (atoms : Finset data.incidence.Atom) (bottom : data.incidence.BottomEnd) :
    bottom ∈ onAtoms gain atoms ↔ bottom ∈ gain.ends ∧ AtAtoms bottom atoms := by
  simp [onAtoms]

@[simp] theorem mem_onEmpty (gain : InitialGainSet data)
    (bottom : data.incidence.BottomEnd) :
    bottom ∈ onEmpty gain ↔
      bottom ∈ gain.ends ∧ data.incidence.edgeForm bottom.1 = .emptyEnd := by
  simp [onEmpty]

theorem hasGainAt_iff_nonempty (gain : InitialGainSet data)
    (atoms : Finset data.incidence.Atom) :
    InitialGainGoodness.HasGainAt gain atoms ↔ (onAtoms gain atoms).Nonempty := by
  constructor
  · rintro ⟨bottom, member, port, atBottom, atAtoms⟩
    exact ⟨bottom, (mem_onAtoms gain atoms bottom).mpr
      ⟨member, port, atBottom, atAtoms⟩⟩
  · rintro ⟨bottom, member⟩
    obtain ⟨belongs, port, atBottom, atAtoms⟩ :=
      (mem_onAtoms gain atoms bottom).mp member
    exact ⟨bottom, belongs, port, atBottom, atAtoms⟩

theorem disjoint_onAtoms (gain : InitialGainSet data) (wellFormed : data.WellFormed)
    {first second : Finset data.incidence.Atom} (apart : Disjoint first second) :
    Disjoint (onAtoms gain first) (onAtoms gain second) := by
  apply Finset.disjoint_left.mpr
  intro bottom firstMember secondMember
  obtain ⟨_, p, atP, inFirst⟩ := (mem_onAtoms gain first bottom).mp firstMember
  obtain ⟨_, q, atQ, inSecond⟩ := (mem_onAtoms gain second bottom).mp secondMember
  have same := InitialGainGoodness.port_unique wellFormed bottom atP atQ
  exact Finset.disjoint_left.mp apart inFirst (same.symm ▸ inSecond)

theorem disjoint_empty_atoms (gain : InitialGainSet data) (wellFormed : data.WellFormed)
    (atoms : Finset data.incidence.Atom) : Disjoint (onEmpty gain) (onAtoms gain atoms) := by
  apply Finset.disjoint_left.mpr
  intro bottom emptyMember atomMember
  obtain ⟨_, empty⟩ := (mem_onEmpty gain bottom).mp emptyMember
  obtain ⟨_, port, atBottom, _⟩ := (mem_onAtoms gain atoms bottom).mp atomMember
  exact InitialGainGoodness.empty_gain_has_no_port wellFormed empty ⟨port, atBottom⟩

/-- Every selected original mark is either on an empty end or at its
unique original atom; the two cases exhaust the source gain set. -/
theorem empty_union_allAtoms (gain : InitialGainSet data) :
    onEmpty gain ∪ onAtoms gain Finset.univ = gain.ends := by
  ext bottom
  constructor
  · intro member
    rcases Finset.mem_union.mp member with emptyMember | atomMember
    · exact ((mem_onEmpty gain bottom).mp emptyMember).1
    · exact ((mem_onAtoms gain Finset.univ bottom).mp atomMember).1
  · intro member
    rcases ((data.incidence.isBottomEnd_iff bottom.1).mp bottom.2).2 with
      empty | ⟨port, atBottom, _⟩
    · exact Finset.mem_union_left _ ((mem_onEmpty gain bottom).mpr ⟨member, empty⟩)
    · exact Finset.mem_union_right _ ((mem_onAtoms gain Finset.univ bottom).mpr
        ⟨member, port, (data.incidence.mem_portsOfEdge _ _).mp atBottom,
          Finset.mem_univ _⟩)

theorem onAtoms_union (gain : InitialGainSet data)
    (first second : Finset data.incidence.Atom) :
    onAtoms gain (first ∪ second) = onAtoms gain first ∪ onAtoms gain second := by
  ext bottom
  simp only [mem_onAtoms, Finset.mem_union, AtAtoms]
  aesop

/-- Removing the atoms of a piece removes exactly its paying original
identities; no other mark can follow the same end into the remainder. -/
theorem onAtoms_sdiff (gain : InitialGainSet data) (wellFormed : data.WellFormed)
    (surviving cut : Finset data.incidence.Atom) :
    onAtoms gain (surviving \ cut) = onAtoms gain surviving \ onAtoms gain cut := by
  ext bottom
  constructor
  · intro member
    obtain ⟨belongs, p, atP, atDifference⟩ :=
      (mem_onAtoms gain (surviving \ cut) bottom).mp member
    obtain ⟨atSurviving, notCut⟩ := Finset.mem_sdiff.mp atDifference
    refine Finset.mem_sdiff.mpr ⟨(mem_onAtoms gain surviving bottom).mpr
      ⟨belongs, p, atP, atSurviving⟩, ?_⟩
    intro cutMember
    obtain ⟨_, q, atQ, atCut⟩ := (mem_onAtoms gain cut bottom).mp cutMember
    have same := InitialGainGoodness.port_unique wellFormed bottom atP atQ
    exact notCut (same.symm ▸ atCut)
  · intro member
    obtain ⟨survivingMember, notCut⟩ := Finset.mem_sdiff.mp member
    obtain ⟨belongs, p, atP, atSurviving⟩ :=
      (mem_onAtoms gain surviving bottom).mp survivingMember
    refine (mem_onAtoms gain (surviving \ cut) bottom).mpr
      ⟨belongs, p, atP, Finset.mem_sdiff.mpr ⟨atSurviving, ?_⟩⟩
    intro atCut
    exact notCut ((mem_onAtoms gain cut bottom).mpr ⟨belongs, p, atP, atCut⟩)

theorem onAtoms_mono (gain : InitialGainSet data)
    {first second : Finset data.incidence.Atom} (included : first ⊆ second) :
    onAtoms gain first ⊆ onAtoms gain second := by
  intro bottom member
  obtain ⟨belongs, p, atP, atFirst⟩ := (mem_onAtoms gain first bottom).mp member
  exact (mem_onAtoms gain second bottom).mpr ⟨belongs, p, atP, included atFirst⟩

/-- A cut partitions its original atom-bearing payments, even when the
edge-form of a port changes in the resulting component. -/
theorem cut_partition (gain : InitialGainSet data) (wellFormed : data.WellFormed)
    {surviving cut : Finset data.incidence.Atom} (included : cut ⊆ surviving) :
    Disjoint (onAtoms gain cut) (onAtoms gain (surviving \ cut)) ∧
      onAtoms gain cut ∪ onAtoms gain (surviving \ cut) = onAtoms gain surviving := by
  rw [onAtoms_sdiff gain wellFormed]
  refine ⟨Finset.disjoint_left.mpr ?_,
    Finset.union_sdiff_of_subset (onAtoms_mono gain included)⟩
  intro bottom cutMember remainingMember
  exact (Finset.mem_sdiff.mp remainingMember).2 cutMember

@[simp] theorem weight_singleton (d : ℕ) (epsilon : ℝ)
    (bottom : data.incidence.BottomEnd) :
    weight d epsilon {bottom} = initialLinkFarFactor d epsilon := by
  simp [weight]

theorem weight_union (d : ℕ) (epsilon : ℝ)
    {first second : Finset data.incidence.BottomEnd} (apart : Disjoint first second) :
    weight d epsilon (first ∪ second) = weight d epsilon first * weight d epsilon second := by
  simp only [weight, Finset.card_union_of_disjoint apart, pow_add]

/-- Exact splitting of the literal whole-source scalar into the original
empty-end payments and all atom-bearing payments. -/
theorem factor_eq_empty_mul_atoms (gain : InitialGainSet data)
    (wellFormed : data.WellFormed) (d : ℕ) (epsilon : ℝ) :
    gain.factor d epsilon = weight d epsilon (onEmpty gain) *
      weight d epsilon (onAtoms gain Finset.univ) := by
  change weight d epsilon gain.ends = _
  rw [← empty_union_allAtoms gain]
  exact weight_union d epsilon (disjoint_empty_atoms gain wellFormed Finset.univ)

theorem weight_cut (gain : InitialGainSet data) (wellFormed : data.WellFormed)
    (d : ℕ) (epsilon : ℝ) {surviving cut : Finset data.incidence.Atom}
    (included : cut ⊆ surviving) :
    weight d epsilon (onAtoms gain surviving) =
      weight d epsilon (onAtoms gain cut) *
        weight d epsilon (onAtoms gain (surviving \ cut)) := by
  obtain ⟨apart, partition⟩ := cut_partition gain wellFormed included
  rw [← partition]
  exact weight_union d epsilon apart

/-- Any nonempty paid part supplies one epsilon^upsilon, with its other
selected marks still retained in the literal power on the left. -/
theorem weight_le_one_gain (d : ℕ) {epsilon : ℝ}
    (positive : 0 < epsilon) (small : epsilon ≤ 1)
    {paid : Finset data.incidence.BottomEnd} (nonempty : paid.Nonempty) :
    weight d epsilon paid ≤ initialLinkFarFactor d epsilon := by
  have nonnegative : 0 ≤ initialLinkFarFactor d epsilon :=
    (initialLinkFarFactor_pos positive).le
  have atMostOne : initialLinkFarFactor d epsilon ≤ 1 :=
    Real.rpow_le_one positive.le small (initialLinkUpsilon_pos d).le
  obtain ⟨count, cardinality⟩ := Nat.exists_eq_succ_of_ne_zero
    (Finset.card_ne_zero.mpr nonempty)
  unfold weight
  rw [cardinality, pow_succ]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (pow_le_one₀ nonnegative atMostOne) nonnegative

/-- The new Three/Four goodness witness produces its gain from the actual
allocated original marks, not from an assumed integral estimate. -/
theorem atom_good_gain (gain : InitialGainSet data) (d : ℕ) {epsilon : ℝ}
    (positive : 0 < epsilon) (small : epsilon ≤ 1)
    {atoms : Finset data.incidence.Atom}
    (marked : InitialGainGoodness.HasGainAt gain atoms) :
    weight d epsilon (onAtoms gain atoms) ≤ initialLinkFarFactor d epsilon :=
  weight_le_one_gain d positive small ((hasGainAt_iff_nonempty gain atoms).mp marked)

/-- One actual marked empty end keeps its own paying identity. No atom
or cut-atom witness is imposed on this case. -/
theorem empty_good_payment (gain : InitialGainSet data)
    (d : ℕ) (epsilon : ℝ) {edge : data.incidence.Edge}
    (empty : data.incidence.edgeForm edge = .emptyEnd)
    (marked : InitialGainGoodness.HasGainEdge gain edge) :
    ∃ bottom ∈ onEmpty gain, bottom.1 = edge ∧
      weight d epsilon {bottom} = initialLinkFarFactor d epsilon := by
  obtain ⟨bottom, member, same⟩ := marked
  refine ⟨bottom, (mem_onEmpty gain bottom).mpr ⟨member, ?_⟩, same,
    weight_singleton d epsilon bottom⟩
  exact same.symm ▸ empty

end
end Boltzmann.Molecule.InitialGainAllocation

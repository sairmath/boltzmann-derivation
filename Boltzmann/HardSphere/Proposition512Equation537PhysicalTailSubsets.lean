module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation517RetainedFibers
public import Boltzmann.HardSphere.Proposition512Equation537SubsetNormalization

/-!
# Strict physical retained-label subsets in equation (5.37)

The strict retained carrier used after equation (5.17) is a quotient by
isomorphisms which preserve every physical particle label.  Its complete
label set, root-label set, and particle-line count therefore descend without
choosing a raw molecule representative.

For an ambient sector `N = s + n`, the root labels are exactly `[1,s]` and
all retained labels lie in `[1,s+n]`.  The remaining retained labels can thus
be translated canonically to a genuine subset of `Fin n`.  This file proves
that this subset has cardinality `|M|_p - s` and consequently belongs to the
corresponding `powersetCard` family.

No equivalence with normalized molecule orbits, constancy of operator terms,
or collapse of a finite subset sum is asserted here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## Quotient-level physical label data -/

/-- The complete physical particle-label set of a strict retained class. -/
def definition537PhysicalRetainedLabelSet
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      N ell s parameters) : Finset ℕ :=
  Quotient.liftOn retained
    (fun representative ↦ representative.1.labels.labelSet)
    (by
      intro first second equivalent
      rcases equivalent with ⟨iso⟩
      exact iso.labelSet_eq.symm)

@[simp]
theorem definition537PhysicalRetainedLabelSet_mk
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters) :
    definition537PhysicalRetainedLabelSet
        (definition510Equation517PhysicalRetainedClass retained) =
      retained.1.labels.labelSet :=
  rfl

/-- The physical root-label set of a strict retained class. -/
def definition537PhysicalRetainedRootLabelSet
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      N ell s parameters) : Finset ℕ :=
  Quotient.liftOn retained
    (fun representative ↦
      representative.1.labels.rootLabelSet representative.1.data.layers)
    (by
      intro first second equivalent
      rcases equivalent with ⟨iso⟩
      exact iso.rootLabelSet_eq.symm)

@[simp]
theorem definition537PhysicalRetainedRootLabelSet_mk
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters) :
    definition537PhysicalRetainedRootLabelSet
        (definition510Equation517PhysicalRetainedClass retained) =
      retained.1.labels.rootLabelSet retained.1.data.layers :=
  rfl

/-- The particle-line count `|M|_p` of a strict retained class. -/
def definition537PhysicalRetainedParticleCount
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      N ell s parameters) : ℕ :=
  Quotient.liftOn retained
    (fun representative ↦
      representative.1.data.incidence.particleLineNumber)
    (by
      intro first second equivalent
      rcases equivalent with ⟨iso⟩
      exact iso.dataIso.particleLineNumber_eq.symm)

@[simp]
theorem definition537PhysicalRetainedParticleCount_mk
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters) :
    definition537PhysicalRetainedParticleCount
        (definition510Equation517PhysicalRetainedClass retained) =
      retained.1.data.incidence.particleLineNumber :=
  rfl

/-- Every strict retained class has exactly the printed root-label set
`[1,s]`. -/
theorem definition537PhysicalRetainedRootLabelSet_eq_Icc
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      N ell s parameters) :
    definition537PhysicalRetainedRootLabelSet retained = Finset.Icc 1 s := by
  refine Quotient.inductionOn retained ?_
  intro representative
  change representative.1.labels.rootLabelSet
      representative.1.data.layers = Finset.Icc 1 s
  rcases representative.2.1 with regular | error
  · exact regular.1.1.2.2.1
  · exact error.1.1.2.2.1

/-- Every physical root label is also a complete retained label. -/
theorem definition537PhysicalRetainedRootLabelSet_subset_labelSet
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      N ell s parameters) :
    definition537PhysicalRetainedRootLabelSet retained ⊆
      definition537PhysicalRetainedLabelSet retained := by
  refine Quotient.inductionOn retained ?_
  intro representative label hlabel
  change label ∈ representative.1.labels.labelSet
  obtain ⟨line, _root, lineLabel⟩ :=
    (representative.1.labels.mem_rootLabelSet
      representative.1.data.layers label).mp hlabel
  exact (representative.1.labels.mem_labelSet label).mpr
    ⟨line, lineLabel⟩

/-- The printed root initial segment is contained in the complete retained
label set. -/
theorem definition537_Icc_subset_physicalRetainedLabelSet
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      N ell s parameters) :
    Finset.Icc 1 s ⊆ definition537PhysicalRetainedLabelSet retained := by
  rw [← definition537PhysicalRetainedRootLabelSet_eq_Icc retained]
  exact definition537PhysicalRetainedRootLabelSet_subset_labelSet retained

/-- The quotient-level retained label set lies in the physical ambient label
interval `[1,N]`. -/
theorem definition537PhysicalRetainedLabelSet_subset_Icc
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      N ell s parameters) :
    definition537PhysicalRetainedLabelSet retained ⊆ Finset.Icc 1 N := by
  refine Quotient.inductionOn retained ?_
  intro representative
  exact representative.2.2

/-- The finite retained physical label set has the intrinsic particle-line
count of the retained class. -/
theorem definition537PhysicalRetainedLabelSet_card
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      N ell s parameters) :
    (definition537PhysicalRetainedLabelSet retained).card =
      definition537PhysicalRetainedParticleCount retained := by
  refine Quotient.inductionOn retained ?_
  intro representative
  exact LineLabeling.card_labelSet representative.1.labels

/-- The root count cannot exceed the retained particle count. -/
theorem definition537_rootIndex_le_physicalRetainedParticleCount
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      N ell s parameters) :
    s ≤ definition537PhysicalRetainedParticleCount retained := by
  have cardinal_le := Finset.card_le_card
    (definition537_Icc_subset_physicalRetainedLabelSet retained)
  rw [definition537PhysicalRetainedLabelSet_card retained] at cardinal_le
  simpa using cardinal_le

/-! ## Canonical nonroot tail coordinates -/

/-- The canonical embedding of the `n` labels following `[1,s]` into the
one-based physical label carrier. -/
def definition537PhysicalTailLabelEmbedding (s n : ℕ) : Fin n ↪ ℕ where
  toFun index := s + 1 + index.1
  inj' := by
    intro first second equal
    apply Fin.ext
    exact Nat.add_left_cancel equal

@[simp]
theorem definition537PhysicalTailLabelEmbedding_apply
    {s n : ℕ} (index : Fin n) :
    definition537PhysicalTailLabelEmbedding s n index =
      s + 1 + index.1 :=
  rfl

/-- For `N = s+n`, the retained labels outside the root initial segment,
translated to the canonical zero-based tail carrier `Fin n`. -/
def definition537PhysicalNonrootTailSubset
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters) : Finset (Fin n) :=
  Finset.univ.filter fun index ↦
    definition537PhysicalTailLabelEmbedding s n index ∈
      definition537PhysicalRetainedLabelSet retained

@[simp]
theorem definition537_mem_physicalNonrootTailSubset_iff
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters) (index : Fin n) :
    index ∈ definition537PhysicalNonrootTailSubset retained ↔
      s + 1 + index.1 ∈ definition537PhysicalRetainedLabelSet retained := by
  simp [definition537PhysicalNonrootTailSubset]

/-- Mapping the canonical tail subset back to physical labels gives exactly
`p(M) \ [1,s]`. -/
theorem definition537PhysicalNonrootTailSubset_map_eq_sdiff
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters) :
    (definition537PhysicalNonrootTailSubset retained).map
        (definition537PhysicalTailLabelEmbedding s n) =
      definition537PhysicalRetainedLabelSet retained \ Finset.Icc 1 s := by
  classical
  ext label
  constructor
  · intro hlabel
    rw [Finset.mem_map] at hlabel
    obtain ⟨index, index_mem, rfl⟩ := hlabel
    have retained_mem : s + 1 + index.1 ∈
        definition537PhysicalRetainedLabelSet retained :=
      (definition537_mem_physicalNonrootTailSubset_iff retained index).mp
        index_mem
    apply Finset.mem_sdiff.mpr
    refine ⟨retained_mem, ?_⟩
    rw [definition537PhysicalTailLabelEmbedding_apply]
    simp only [Finset.mem_Icc]
    omega
  · intro hlabel
    obtain ⟨retained_mem, not_root⟩ := Finset.mem_sdiff.mp hlabel
    have ambient_mem :=
      definition537PhysicalRetainedLabelSet_subset_Icc retained retained_mem
    have lower : 1 ≤ label := (Finset.mem_Icc.mp ambient_mem).1
    have upper : label ≤ s + n := (Finset.mem_Icc.mp ambient_mem).2
    have after_root : s < label := by
      by_contra not_after
      have at_most_root : label ≤ s := Nat.le_of_not_gt not_after
      exact not_root (Finset.mem_Icc.mpr ⟨lower, at_most_root⟩)
    let index : Fin n := ⟨label - (s + 1), by omega⟩
    have index_label :
        definition537PhysicalTailLabelEmbedding s n index = label := by
      simp only [definition537PhysicalTailLabelEmbedding_apply, index]
      omega
    rw [Finset.mem_map]
    refine ⟨index, ?_, index_label⟩
    apply (definition537_mem_physicalNonrootTailSubset_iff
      retained index).mpr
    change definition537PhysicalTailLabelEmbedding s n index ∈
      definition537PhysicalRetainedLabelSet retained
    rwa [index_label]

/-- The genuine finite tail subset has exactly the retained nonroot particle
count `|M|_p - s`. -/
theorem definition537PhysicalNonrootTailSubset_card
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters) :
    (definition537PhysicalNonrootTailSubset retained).card =
      definition537PhysicalRetainedParticleCount retained - s := by
  have root_subset :=
    definition537_Icc_subset_physicalRetainedLabelSet retained
  calc
    (definition537PhysicalNonrootTailSubset retained).card =
        ((definition537PhysicalNonrootTailSubset retained).map
          (definition537PhysicalTailLabelEmbedding s n)).card := by
      rw [Finset.card_map]
    _ = (definition537PhysicalRetainedLabelSet retained \
          Finset.Icc 1 s).card := by
      rw [definition537PhysicalNonrootTailSubset_map_eq_sdiff retained]
    _ = (definition537PhysicalRetainedLabelSet retained).card -
          (Finset.Icc 1 s).card :=
      Finset.card_sdiff_of_subset root_subset
    _ = definition537PhysicalRetainedParticleCount retained - s := by
      rw [definition537PhysicalRetainedLabelSet_card retained]
      simp

/-- The quotient-derived physical tail subset belongs to the exact
fixed-cardinality subset family used in equation (5.37). -/
theorem definition537PhysicalNonrootTailSubset_mem_powersetCard
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters) :
    definition537PhysicalNonrootTailSubset retained ∈
      Finset.powersetCard
        (definition537PhysicalRetainedParticleCount retained - s)
        (Finset.univ : Finset (Fin n)) := by
  rw [definition537_mem_nonrootPowersetCard_iff]
  exact definition537PhysicalNonrootTailSubset_card retained

end

end Boltzmann.HardSphere

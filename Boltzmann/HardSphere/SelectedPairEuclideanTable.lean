module

public import Boltzmann.HardSphere.EuclideanPairWallDerivative
public import Boltzmann.HardSphere.FixedSeparatedPairProfileCells

/-!
# The actual Euclidean table of selected unordered physical pairs

Locked source: arXiv:2408.07818v3, the COMPLETE Appendix A proof of
Proposition 4.5(6), printed pages 187--188. The table D' retains the
original non-strict distance constraint for each selected physical pair.
Its ambient position space contains ALL original particles with the
Euclidean `PiLp 2` norm; it is not a smaller configuration or a claim of
isometry with the ordinary function-space sup norm.

Both the distance and table use the original unordered distinct-pair
carrier. Symmetry makes the distance well-defined without selecting an
orientation. The coordinate and squared-wall readers are literal. The
table is closed, but no convexity claim is made: exteriors of collision
cylinders need not be convex.

Along an actual E trajectory, table membership means precisely that its
selected pairs are a subset of the actual separated-pair profile. On the
literal profile time cell this membership is derived, and every unselected
pair still strictly overlaps. Zero time, transition cuts and all other
cell endpoints are retained. No separation-persistence, finite-history,
billiard-reflection or BFK collision-count premise is assumed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Set
open scoped NNReal

noncomputable section

/-- The literal distance of an ORIGINAL unordered distinct pair in the
full Euclidean position space. No orientation is chosen. -/
def euclideanUnorderedPairDistance {d N : ℕ} (pair : DistinctParticlePair N)
    (positions : PiLp 2 (fun _ : Fin N => Position d)) : ℝ :=
  Sym2.lift ⟨fun first second => dist (positions first) (positions second),
    fun _ _ => dist_comm _ _⟩ pair.1

@[simp]
theorem euclideanUnorderedPairDistance_distinctParticlePair {d N : ℕ}
    (first second : Fin N) (different : first ≠ second)
    (positions : PiLp 2 (fun _ : Fin N => Position d)) :
    euclideanUnorderedPairDistance (distinctParticlePair first second different) positions =
      dist (positions first) (positions second) := rfl

/-- The unordered distance gives the SAME squared wall function whose
actual derivative was proved, not a substitute constraint function. -/
theorem euclideanUnorderedPairDistance_sq {d N : ℕ}
    (first second : Fin N) (different : first ≠ second)
    (positions : PiLp 2 (fun _ : Fin N => Position d)) :
    euclideanUnorderedPairDistance (distinctParticlePair first second different) positions ^ 2 =
      euclideanPairSquaredSeparation first second positions := by
  rw [euclideanUnorderedPairDistance_distinctParticlePair,
    euclideanPairSquaredSeparation_apply, dist_eq_norm]

private theorem ordered_representative {N : ℕ} (pair : DistinctParticlePair N) :
    ∃ first second : Fin N, ∃ different : first ≠ second,
      pair = distinctParticlePair first second different := by
  obtain ⟨⟨first, second⟩, represented⟩ := Sym2.mk_surjective pair.1
  have different : first ≠ second := by
    have notDiag := pair.2
    rw [← represented] at notDiag
    simpa only [Function.uncurry, Sym2.mk_isDiag_iff] using notDiag
  exact ⟨first, second, different, Subtype.ext represented.symm⟩

/-- Each actual unordered constraint distance is continuous on the
full Euclidean configuration space. -/
theorem continuous_euclideanUnorderedPairDistance {d N : ℕ}
    (pair : DistinctParticlePair N) :
    Continuous (euclideanUnorderedPairDistance (d := d) pair) := by
  obtain ⟨first, second, different, rfl⟩ := ordered_representative pair
  exact (PiLp.continuous_apply 2 (fun _ : Fin N => Position d) first).dist
    (PiLp.continuous_apply 2 (fun _ : Fin N => Position d) second)

/-- The original full Euclidean position table for a finite selection
of unordered physical pairs. Unselected pairs impose NO constraint. -/
def selectedPairEuclideanTable {d N : ℕ} (epsilon : ℝ)
    (selected : Finset (DistinctParticlePair N)) :
    Set (PiLp 2 (fun _ : Fin N => Position d)) :=
  {positions | ∀ pair ∈ selected, epsilon ≤ euclideanUnorderedPairDistance pair positions}

@[simp]
theorem mem_selectedPairEuclideanTable {d N : ℕ} (epsilon : ℝ)
    (selected : Finset (DistinctParticlePair N))
    (positions : PiLp 2 (fun _ : Fin N => Position d)) :
    positions ∈ selectedPairEuclideanTable epsilon selected ↔
      ∀ pair ∈ selected, epsilon ≤ euclideanUnorderedPairDistance pair positions := Iff.rfl

/-- Exact coordinate inequalities on the original labels. The theorem
does not select a representative or lose the original unordered identity. -/
theorem mem_selectedPairEuclideanTable_iff_ordered {d N : ℕ} (epsilon : ℝ)
    (selected : Finset (DistinctParticlePair N))
    (positions : PiLp 2 (fun _ : Fin N => Position d)) :
    positions ∈ selectedPairEuclideanTable epsilon selected ↔
      ∀ (first second : Fin N) (different : first ≠ second),
        distinctParticlePair first second different ∈ selected →
          epsilon ≤ dist (positions first) (positions second) := by
  constructor
  · intro member first second different selectedPair
    exact member (distinctParticlePair first second different) selectedPair
  · intro bounds pair selectedPair
    obtain ⟨first, second, different, rfl⟩ := ordered_representative pair
    exact bounds first second different selectedPair

/-- Closedness follows from the actual continuous pair distances. It
does not imply convexity of this exterior-of-cylinders table. -/
theorem isClosed_selectedPairEuclideanTable {d N : ℕ} (epsilon : ℝ)
    (selected : Finset (DistinctParticlePair N)) :
    IsClosed (selectedPairEuclideanTable (d := d) epsilon selected) := by
  have table : selectedPairEuclideanTable (d := d) epsilon selected =
      ⋂ pair, ⋂ (_ : pair ∈ selected),
        {positions | epsilon ≤ euclideanUnorderedPairDistance (d := d) pair positions} := by
    ext positions
    simp only [mem_selectedPairEuclideanTable, mem_iInter, mem_ofPred_eq]
  rw [table]
  exact isClosed_iInter fun pair => isClosed_iInter fun _ =>
    isClosed_le continuous_const (continuous_euclideanUnorderedPairDistance pair)

namespace ExtendedDynamicsCertificate

variable {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N}

/-- The full Euclidean chart retains exactly the original actual
unordered-pair distance, with the original incoming state at each time. -/
theorem euclideanUnorderedPairDistance_configuration
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (pair : DistinctParticlePair N) (time : ℝ≥0) :
    euclideanUnorderedPairDistance pair
        (configurationEuclideanPosition (certificate.trajectory time)) =
      certificate.unorderedPairDistance pair time := rfl

/-- Membership in the table is EXACTLY inclusion in the actual separated
profile. It does not by itself force equality of profiles. -/
theorem configurationEuclideanPosition_mem_table_iff
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (selected : Finset (DistinctParticlePair N)) (time : ℝ≥0) :
    configurationEuclideanPosition (certificate.trajectory time) ∈
        selectedPairEuclideanTable epsilon selected ↔
      selected ⊆ certificate.separatedPairProfile time := by
  constructor
  · intro member pair selectedPair
    exact (certificate.mem_separatedPairProfile time pair).mpr (member pair selectedPair)
  · intro included pair selectedPair
    exact (certificate.mem_separatedPairProfile time pair).mp (included selectedPair)

/-- The actual Euclidean trajectory stays in the selected table at EVERY
member of the literal profile cell, without deleting its boundary events. -/
theorem configurationEuclideanPosition_mem_table_of_profileCell
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    {profile : Finset (DistinctParticlePair N)} {time : ℝ≥0}
    (member : time ∈ certificate.separatedPairProfileTimeCell profile) :
    configurationEuclideanPosition (certificate.trajectory time) ∈
      selectedPairEuclideanTable epsilon profile := by
  apply (certificate.configurationEuclideanPosition_mem_table_iff profile time).mpr
  intro pair selectedPair
  rw [show certificate.separatedPairProfile time = profile from member]
  exact selectedPair

/-- An exact fixed profile is table membership TOGETHER WITH the genuine
strict overlap of every unselected pair. No missing-pair constraint is
smuggled into the selected table itself. -/
theorem profileCell_iff_table_and_unselected_overlap
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (profile : Finset (DistinctParticlePair N)) (time : ℝ≥0) :
    time ∈ certificate.separatedPairProfileTimeCell profile ↔
      configurationEuclideanPosition (certificate.trajectory time) ∈
          selectedPairEuclideanTable epsilon profile ∧
        ∀ pair ∉ profile, euclideanUnorderedPairDistance pair
          (configurationEuclideanPosition (certificate.trajectory time)) < epsilon := by
  constructor
  · intro member
    refine ⟨certificate.configurationEuclideanPosition_mem_table_of_profileCell member, ?_⟩
    intro pair notSelected
    exact ((certificate.separatedPairProfileTimeCell_geometry member pair).2).mp notSelected
  · rintro ⟨member, overlap⟩
    show certificate.separatedPairProfile time = profile
    apply Finset.Subset.antisymm
    · intro pair separated
      by_contra notSelected
      exact (not_lt_of_ge ((certificate.mem_separatedPairProfile time pair).mp separated))
        (overlap pair notSelected)
    · exact (certificate.configurationEuclideanPosition_mem_table_iff profile time).mp member

end ExtendedDynamicsCertificate

end

end Boltzmann.HardSphere

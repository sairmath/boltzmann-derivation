module

public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateCore
public import Boltzmann.Molecule.Section14ChoiceTwoNoTwoKeyed
public import Boltzmann.Molecule.Section14ChoiceTwoGainPackageInstanceCounts
public import Boltzmann.Molecule.Section14RegularizedPairCount
public import Boltzmann.Molecule.Section14CyclicClusterBudget
public import Boltzmann.Molecule.Section14FixedTopRegularizedPeel

/-!
# The Choice 2 gain package of an exact `T` representative (node B5p)

Locked arXiv:2408.07818v3, Section 14.3 Point 5 and (14.30) (printed
pp. 175--177), the count (9.54), Proposition 12.2(3) (identity (12.1), printed
p. 128) and Proposition 10.4(2).

For an exact `T` representative `M` with NoTwo and `rho > 0`, Choice 2 of
Section 14.3 Point 5 is a `Section14GainPackage` on the Point 4 regularized
molecule over the copied original regular-contact support, indexed by the
cyclic clusters `Q` (the clusters of positive recollision number):

* the blocks, the gain index, the two references, the first `{33A}` pairs and
  the good pieces are those of the NoTwo-keyed Choice 2 chain
  (`Section14ClusterPieces.noTwo_cluster_good_witnesses`), the pairs converted
  to phase form (`Section14FirstPairWitness.toPhase`);
* `rho <= Gamma |Q|` is `section14_exactT_rho_le_cap_mul_cyclic_clusters`, and
  `|Q| <= rho` because every cyclic cluster has recollision number at least
  `1` and the cluster numbers add up to `rho`
  (`section14_exactT_sum_cluster_rank`);
* the (9.54) count: on the regularized molecule `sigma(univ) = - rho`
  (`section14RegularizedData_sigmaCount`), so identity (12.1) along the
  complete cutting (`section14_tally_counts`, any recorded elementary cutting,
  not only a DOWN execution) gives `#{2} + #{33A} = rho` when `#{4} = 0`, and
  the atoms of the non-`{3}` pieces number `#{2} + 2 #{33A} <= 2 rho`. This
  holds for EVERY gain package on the regularized molecule of a single-root
  NoTwo input (`nonThreeAtoms_le_two_mul_rho`).

The fixed-top peel certificate of each step (node B4) enters as the explicit
argument `peelOfShape` of `choiceTwo_gainPackage_exists_of_peel`; for the
regularized molecule it is `LabeledMolecule.section14RegularizedData_peelOfShape`,
which gives `choiceTwo_gainPackage_exists`.

## Contents

* `section14_regularized_twoPair_count`: `#{2} + #{33A} = rho` for a complete
  `{4}`-free cutting of the regularized molecule;
* `nonThreeAtoms_le_two_mul_rho`: the (9.54) count of any gain package;
* `section14_exactT_cyclic_clusters_card_le_rho`: `|Q| <= rho`;
* `choiceTwo_gainPackage_exists_of_peel`: the package, given the peel
  certificate of every `{2}`, `{3}`, `{33A}` step;
* `choiceTwo_gainPackage_exists`: the package (frozen head of node B5).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section14ChoiceTwoClassBolRate

open Classical
open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

noncomputable section

/-- **Identity (12.1) on the Point 4 regularized molecule.** A complete
cutting from `univ` with only `{2}`, `{3}`, `{33A}` pieces and no `{4}` has
`#{2} + #{33A} = rho` (the original recollision number). -/
theorem section14_regularized_twoPair_count (M : LabeledMolecule)
    (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line : M.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
        HardSphere.definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom) (noLinks : M.data.incidence.linkCount = 0)
    (noTwo : M.data.incidence.NoTwoOvSegments)
    (T : (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.proposition1217Tally)
    (start : T.start = Finset.univ) (four : T.fourCount = 0)
    (shapes : ∀ entry ∈ T.steps,
      (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.PieceIsTwo entry.1 entry.2 ∨
      (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.PieceIsThree entry.1 entry.2 ∨
      (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.PieceIsThirtyThreeA
        entry.1 entry.2) :
    ((T.steps.countP fun entry => decide
          ((M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.PieceIsTwo
            entry.1 entry.2) : ℕ) : ℤ) +
        ((T.steps.countP fun entry => decide
          ((M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.PieceIsThirtyThreeA
            entry.1 entry.2) : ℕ) : ℤ) =
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ := by
  let boundary := M.section14RootBoundary uniqueRoot connected hasAtom
  let root := M.section14RootSegmentFixedTop uniqueRoot connected hasAtom
  let output := (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence
  have path : output.LinePathWellFormed := Section14RootSegment.incidence_linePathWellFormed root
    boundary.wellFormed.linePathWellFormed boundary.wellFormed.parentAcyclic
  have acyclic : output.ParentAcyclic :=
    Section14RootSegment.incidence_parentAcyclic root boundary.wellFormed.parentAcyclic
  have regular := M.section14RegularizedData_isRegular uniqueRoot connected hasAtom noLinks
  have noTwoData := M.section14RegularizedData_noTwoOvSegments uniqueRoot connected hasAtom noLinks noTwo
  have counts := output.section14_tally_counts path acyclic regular noTwoData T (fun entry member => by
    rcases shapes entry member with two | three | pair
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inr pair)))
  have sigma := M.section14RegularizedData_sigmaCount uniqueRoot connected hasAtom noLinks
  have noFour : (T.steps.countP fun entry => decide (output.PieceIsFour entry.1 entry.2)) = 0 := four
  rw [start, sigma, noFour] at counts
  push_cast at counts
  linarith

/-- **The (9.54) count of a gain package.** For EVERY Section 14.3 gain
package on the Point 4 regularized molecule of a single-root NoTwo input, the
atoms of the non-`{3}` pieces of its tally number at most `2 rho`. -/
theorem nonThreeAtoms_le_two_mul_rho (M : LabeledMolecule)
    (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line : M.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
        HardSphere.definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom) (noLinks : M.data.incidence.linkCount = 0)
    (noTwo : M.data.incidence.NoTwoOvSegments)
    {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition94Variables d
      (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence)}
    {I : Type} [Fintype I]
    (pkg : Section14GainPackage (M.section14RegularizedData uniqueRoot connected hasAtom noLinks)
      epsilon support I) :
    (nonThreeAtoms pkg : ℤ) ≤
      2 * M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ := by
  have count := section14_regularized_twoPair_count M uniqueRoot connected hasAtom noLinks noTwo
    pkg.tally pkg.start pkg.four pkg.shapes
  have atoms := RawIncidence.section14_nonThree_card_sum_le pkg.tally.steps pkg.shapes
  have cast : (nonThreeAtoms pkg : ℤ) ≤
      2 * (((pkg.tally.steps.countP fun entry => decide
          ((M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.PieceIsTwo
            entry.1 entry.2) : ℕ) : ℤ) +
        ((pkg.tally.steps.countP fun entry => decide
          ((M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.PieceIsThirtyThreeA
            entry.1 entry.2) : ℕ) : ℤ)) := by
    exact_mod_cast atoms
  rw [count] at cast
  exact cast

/-- **The cyclic clusters are at most `rho`.** Every cluster of positive
recollision number contributes at least `1` to the cluster sum, which is the
original `rho` for an exact `T` representative. -/
theorem section14_exactT_cyclic_clusters_card_le_rho {p : MoleculeData.Definition320TParameters}
    (M : LabeledMolecule) (member : MoleculeData.ExactIsTRepresentative p M) :
    (Fintype.card {cluster : M.data.ExactLayerCluster M.data.layers.bounds.top //
        0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed M.data.layers.bounds.top cluster} : ℤ) ≤
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ := by
  rw [← section14_exactT_sum_cluster_rank M member]
  let rho := fun cluster : M.data.ExactLayerCluster M.data.layers.bounds.top =>
    M.data.exactLayerClusterRecollisionNumber M.wellFormed M.data.layers.bounds.top cluster
  have card : Fintype.card {cluster : M.data.ExactLayerCluster M.data.layers.bounds.top // 0 < rho cluster} =
      (Finset.univ.filter fun cluster => 0 < rho cluster).card := Fintype.card_subtype _
  change (Fintype.card {cluster : M.data.ExactLayerCluster M.data.layers.bounds.top // 0 < rho cluster} : ℤ) ≤
    ∑ cluster, rho cluster
  rw [card]
  calc
    (((Finset.univ.filter fun cluster => 0 < rho cluster).card : ℕ) : ℤ) =
        ∑ _cluster ∈ Finset.univ.filter (fun cluster => 0 < rho cluster), (1 : ℤ) := by
      simp
    _ ≤ ∑ cluster ∈ Finset.univ.filter (fun cluster => 0 < rho cluster), rho cluster := by
      apply Finset.sum_le_sum
      intro cluster member
      have positive : 0 < rho cluster := (Finset.mem_filter.mp member).2
      omega
    _ ≤ ∑ cluster, rho cluster := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro cluster _ _
      exact M.data.exactLayerClusterRecollisionNumber_nonneg M.wellFormed _ cluster

/-- **The Choice 2 gain package of an exact `T` representative, given the
peel certificate** (Section 14.3 Point 5, (14.30)). For an exact `T`
representative with NoTwo and `rho > 0`, the cyclic clusters index a gain
package on the Point 4 regularized molecule over the copied original
regular-contact support, with `1 <= |I|`, `rho <= Gamma |I|`, `|I| <= rho`
and at most `2 rho + 2` atoms in non-`{3}` pieces. The fixed-top peel
certificate of every `{2}`, `{3}`, `{33A}` step of the regularized molecule is
the explicit argument `peelOfShape` (node B4). -/
theorem choiceTwo_gainPackage_exists_of_peel {p : MoleculeData.Definition320TParameters}
    (M : LabeledMolecule) (member : MoleculeData.ExactIsTRepresentative p M)
    (hasAtom : Nonempty M.data.incidence.Atom) (noTwo : M.data.incidence.NoTwoOvSegments)
    (positiveRho : 0 < M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ)
    {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (peelOfShape : ∀ S A : Finset (M.section14RegularizedData member.2.2.2.1
        (section14_exact_T_connected member) hasAtom member.2.2.1).incidence.Atom,
      ((M.section14RegularizedData member.2.2.2.1 (section14_exact_T_connected member) hasAtom
          member.2.2.1).incidence.PieceIsTwo S A ∨
        (M.section14RegularizedData member.2.2.2.1 (section14_exact_T_connected member) hasAtom
          member.2.2.1).incidence.PieceIsThree S A ∨
        (M.section14RegularizedData member.2.2.2.1 (section14_exact_T_connected member) hasAtom
          member.2.2.1).incidence.PieceIsThirtyThreeA S A) →
      (M.section14RegularizedData member.2.2.2.1 (section14_exact_T_connected member) hasAtom
        member.2.2.1).incidence.Section14FixedTopPeelStep S A) :
    ∃ (I : Type) (_ : Fintype I)
      (pkg : Section14GainPackage (M.section14RegularizedData member.2.2.2.1
          (section14_exact_T_connected member) hasAtom member.2.2.1) epsilon
        (copiedContactSupport M member.2.2.2.1 (section14_exact_T_connected member) hasAtom member.2.2.1
          presentations (d := d) epsilon) I),
      1 ≤ Fintype.card I ∧
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ ≤
        (p.recollisionCap : ℤ) * Fintype.card I ∧
      (Fintype.card I : ℤ) ≤ M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ ∧
      (nonThreeAtoms pkg : ℤ) ≤
        2 * M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ + 2 := by
  -- The frozen head carries `0 < epsilon` for its consumer (the near/far case
  -- decomposition `Section14GainPackage.section14_cases`); the package itself
  -- does not need it.
  have _radiusForConsumer := positive
  let data := M.section14RegularizedData member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    member.2.2.1
  let boundary := M.section14RootBoundary member.2.2.2.1 (section14_exact_T_connected member) hasAtom
  let root := M.section14RootSegmentFixedTop member.2.2.2.1 (section14_exact_T_connected member) hasAtom
  let original := fun atom => M.section14RootBoundaryPresentationEquiv member.2.2.2.1
    (section14_exact_T_connected member) hasAtom atom (presentations atom)
  let support : Set (Definition94Variables d data.incidence) :=
    copiedContactSupport M member.2.2.2.1 (section14_exact_T_connected member) hasAtom member.2.2.1
      presentations (d := d) epsilon
  let Q := {cluster : M.data.ExactLayerCluster M.data.layers.bounds.top //
    0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed M.data.layers.bounds.top cluster}
  obtain ⟨blocks, index, first, second, pairWitnesses, R, start, finish, record, four, shapes, notSame,
      good⟩ :=
    Section14ClusterPieces.noTwo_cluster_good_witnesses (d := d) (epsilon := epsilon) M member hasAtom
      noTwo presentations
  have path : data.incidence.LinePathWellFormed := Section14RootSegment.incidence_linePathWellFormed root
    boundary.wellFormed.linePathWellFormed boundary.wellFormed.parentAcyclic
  have contacts : ∀ z ∈ support, ∀ atom,
      z ∈ (Section14RootSegment.presentations root original atom).definition73RegularContactStateSet
        epsilon := by
    rintro state ⟨originalState, contact, rfl⟩
    exact Section14RootSegment.stateCopy_regularContact root original epsilon originalState contact
  let tally : data.incidence.proposition1217Tally := ⟨R, finish⟩
  let pkg : Section14GainPackage data epsilon support Q :=
    { blockCount := Fintype.card M.data.incidence.DeletedCluster
      blocks := blocks
      tally := tally
      start := start
      record := record
      index := index
      first := first
      second := second
      notSame := notSame
      pairs := fun q => (pairWitnesses q).toPhase path epsilon
        (Section14RootSegment.presentations root original) support contacts
      four := four
      shapes := shapes
      good := fun q side => good q data.links data.layers side
      peel := fun entry selected => peelOfShape entry.1 entry.2 (shapes entry selected) }
  have rhoBound := section14_exactT_rho_le_cap_mul_cyclic_clusters M member
  have card : Fintype.card Q =
      (Finset.univ.filter fun cluster : M.data.ExactLayerCluster M.data.layers.bounds.top =>
        0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed M.data.layers.bounds.top cluster).card :=
    Fintype.card_subtype _
  rw [← card] at rhoBound
  have upper := section14_exactT_cyclic_clusters_card_le_rho M member
  have atoms := nonThreeAtoms_le_two_mul_rho M member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    member.2.2.1 noTwo pkg
  refine ⟨Q, inferInstance, pkg, ?_, rhoBound, upper, by linarith⟩
  by_contra small
  have empty : Fintype.card Q = 0 := by omega
  rw [empty] at rhoBound
  push_cast at rhoBound
  linarith

/-- **The Choice 2 gain package of an exact `T` representative** (Section 14.3
Point 5, (14.30)). For an exact `T` representative with NoTwo and `rho > 0`,
the cyclic clusters index a gain package on the Point 4 regularized molecule
over the copied original regular-contact support, with `1 <= |I|`,
`rho <= Gamma |I|`, `|I| <= rho` and at most `2 rho + 2` atoms in non-`{3}`
pieces (in fact at most `2 rho`, `nonThreeAtoms_le_two_mul_rho`). -/
theorem choiceTwo_gainPackage_exists {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
    (member : MoleculeData.ExactIsTRepresentative p M) (hasAtom : Nonempty M.data.incidence.Atom)
    (noTwo : M.data.incidence.NoTwoOvSegments)
    (positiveRho : 0 < M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ)
    {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily) :
    ∃ (I : Type) (_ : Fintype I)
      (pkg : Section14GainPackage (M.section14RegularizedData member.2.2.2.1
          (section14_exact_T_connected member) hasAtom member.2.2.1) epsilon
        (copiedContactSupport M member.2.2.2.1 (section14_exact_T_connected member) hasAtom member.2.2.1
          presentations (d := d) epsilon) I),
      1 ≤ Fintype.card I ∧
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ ≤
        (p.recollisionCap : ℤ) * Fintype.card I ∧
      (Fintype.card I : ℤ) ≤ M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ ∧
      (nonThreeAtoms pkg : ℤ) ≤
        2 * M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ + 2 :=
  choiceTwo_gainPackage_exists_of_peel M member hasAtom noTwo positiveRho positive presentations
    (M.section14RegularizedData_peelOfShape member.2.2.2.1 (section14_exact_T_connected member) hasAtom
      member.2.2.1)

end

end Boltzmann.Estimates.Section14ChoiceTwoClassBolRate

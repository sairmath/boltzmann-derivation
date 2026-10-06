module

public import Boltzmann.HardSphere.Definition514MarkedUncheckedWeightNaturality

/-!
# The (5.61) orbit sum is representative-independent from (5.15) alone

Locked source: arXiv:2408.07818v3, Definition 5.7(2c) and equation (5.15),
printed page 41; Remark 5.13 and equation (5.42), printed pages 48-50.

`definition514MarkedEquation542OrbitSum_eq_of_normalized_iso` proves that the
marked orbit sum of Remark 5.13 does not depend on the chosen `Q`-normalized
representative.  It takes equation (5.15) for every pair of one-layer
molecules and the pointwise integrability premise
`Definition514MarkedOrbitIntegrable`, and it uses each only at the orbit terms
it reindexes: the integrability is carried solely to transport the stored
integrability proof of the checked weight, while the orbit sum is built from
the unchecked weight.

This file restates the representative independence with the single instances
of (5.15) that the reindexing uses and with no integrability premise, and
instantiates it at the full bounded domain, where equation (5.15) is proved
(`ExactPenroseEquation529FullBoundedEquation515.lean`).  Nonroot relabelings
keep a molecule inside that domain: they leave the molecule data untouched and
permute the labels among themselves.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {d : ℕ} {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

/-! ## Nonroot relabelings stay in the full bounded domain -/

/-- A nonroot relabeling permutes the labels among themselves. -/
theorem labelSet_relabelByNonrootPermutation (M : LabeledMolecule)
    (permutation : NonrootLinePermutation M) :
    (M.relabelByNonrootPermutation permutation).labels.labelSet = M.labels.labelSet := by
  ext label
  simp only [LineLabeling.mem_labelSet]
  constructor
  · rintro ⟨line, hline⟩
    exact ⟨permutation.val line, hline⟩
  · rintro ⟨line, hline⟩
    refine ⟨permutation.val.symm line, ?_⟩
    show M.labels (permutation.val (permutation.val.symm line)) = label
    rw [Equiv.apply_symm_apply]
    exact hline

/-- **A nonroot relabeling of a full bounded molecule is full bounded.** -/
theorem definition57IsFullBounded_markedRelabelByNonrootPermutation {N : ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (permutation : NonrootLinePermutation marked.molecule.1)
    (h : Definition57IsFullBounded N (definition514MarkedOneLayerMolecule marked)) :
    Definition57IsFullBounded N (definition514MarkedOneLayerMolecule
      (definition514MarkedRelabelByNonrootPermutation marked permutation)) := by
  refine ⟨?_, h.2⟩
  show (marked.molecule.1.relabelByNonrootPermutation permutation).labels.labelSet ⊆
    Finset.Icc 1 N
  rw [labelSet_relabelByNonrootPermutation]
  exact h.1

/-! ## Representative independence of the orbit sum -/

variable {source target : Definition514MarkedExactFAtRoot parameters ell Q}
  {penrose : Definition57CarrierExactPenroseFamily d ell}

/-- **The marked orbit sum is representative independent from the instances of
(5.15) it uses**, with no integrability premise. -/
theorem definition514MarkedEquation542OrbitSum_eq_of_normalized_iso_ofPair
    (iso : Definition514MarkedExactFAtRootIso source target)
    (sourceNormalized : Definition514QNormalizedLabelSet source)
    (targetNormalized : Definition514QNormalizedLabelSet target)
    (h515 : ∀ permutation : NonrootLinePermutation source.molecule.1,
      (iso.normalizedOrbitTermOrderIso sourceNormalized targetNormalized
        permutation).Equation515Instance (penrose := penrose))
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d Q) :
    definition514MarkedEquation542OrbitSum penrose target epsilon fA cumulant z =
      definition514MarkedEquation542OrbitSum penrose source epsilon fA cumulant z := by
  let orbitEquiv := iso.normalizedOrbitEquiv sourceNormalized targetNormalized
  unfold definition514MarkedEquation542OrbitSum
  rw [← Equiv.sum_comp orbitEquiv]
  refine Finset.sum_congr rfl fun permutation _ => ?_
  let orderIso := iso.normalizedOrbitTermOrderIso sourceNormalized targetNormalized permutation
  have hcumulant := cumulant.value_eq_pullback orderIso
  have hweight := orderIso.uncheckedPenroseWeight_natural_ofPair (h515 permutation) epsilon fA
    (cumulant.value
      (definition514MarkedRelabelByNonrootPermutation source permutation).previousLabels) z
  rw [hcumulant]
  exact hweight

/-- The same for the normalized average of Remark 5.13. -/
theorem definition514MarkedEquation542OrbitAverage_eq_of_normalized_iso_ofPair
    (iso : Definition514MarkedExactFAtRootIso source target)
    (sourceNormalized : Definition514QNormalizedLabelSet source)
    (targetNormalized : Definition514QNormalizedLabelSet target)
    (h515 : ∀ permutation : NonrootLinePermutation source.molecule.1,
      (iso.normalizedOrbitTermOrderIso sourceNormalized targetNormalized
        permutation).Equation515Instance (penrose := penrose))
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d Q) :
    definition514MarkedEquation542OrbitAverage penrose target epsilon fA cumulant z =
      definition514MarkedEquation542OrbitAverage penrose source epsilon fA cumulant z := by
  unfold definition514MarkedEquation542OrbitAverage
  rw [definition514MarkedEquation542OrbitSum_eq_of_normalized_iso_ofPair iso
    sourceNormalized targetNormalized h515 epsilon fA cumulant z]
  rw [iso.moleculeIso.dataIso.nonrootLineNumber_eq]

/-- Representative independence from the global equation (5.15), with no
integrability premise. -/
theorem definition514MarkedEquation542OrbitSum_eq_of_normalized_iso'
    (iso : Definition514MarkedExactFAtRootIso source target)
    (sourceNormalized : Definition514QNormalizedLabelSet source)
    (targetNormalized : Definition514QNormalizedLabelSet target)
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d Q) :
    definition514MarkedEquation542OrbitSum penrose target epsilon fA cumulant z =
      definition514MarkedEquation542OrbitSum penrose source epsilon fA cumulant z :=
  definition514MarkedEquation542OrbitSum_eq_of_normalized_iso_ofPair iso
    sourceNormalized targetNormalized
    (fun permutation => (iso.normalizedOrbitTermOrderIso sourceNormalized targetNormalized
      permutation).equation515Instance_of_global equation515)
    epsilon fA cumulant z

/-! ## The full bounded instance -/

variable {N : ℕ}

/-- **Representative independence of the orbit sum for the actual full-bounded
(5.29) operator.**  The only hypotheses are the full-bounded equation (5.15)
and membership of the two representatives in the full bounded domain. -/
theorem definition514MarkedEquation542OrbitSum_eq_of_normalized_iso_ofFullBounded
    (iso : Definition514MarkedExactFAtRootIso source target)
    (sourceNormalized : Definition514QNormalizedLabelSet source)
    (targetNormalized : Definition514QNormalizedLabelSet target)
    {penrose : Definition57SubdomainCarrierExactPenroseFamily d
      (definition57FullBoundedEmbedding N ell)}
    (h515 : Definition57FullBoundedEquation515CarrierExact d N ell penrose)
    (hsource : Definition57IsFullBounded N (definition514MarkedOneLayerMolecule source))
    (htarget : Definition57IsFullBounded N (definition514MarkedOneLayerMolecule target))
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d Q) :
    definition514MarkedEquation542OrbitSum (definition57FullBoundedPenroseExtend penrose)
        target epsilon fA cumulant z =
      definition514MarkedEquation542OrbitSum (definition57FullBoundedPenroseExtend penrose)
        source epsilon fA cumulant z :=
  definition514MarkedEquation542OrbitSum_eq_of_normalized_iso_ofPair iso
    sourceNormalized targetNormalized
    (fun permutation =>
      (iso.normalizedOrbitTermOrderIso sourceNormalized targetNormalized
        permutation).equation515Instance_ofFullBounded h515
        (definition57IsFullBounded_markedRelabelByNonrootPermutation source permutation hsource)
        (definition57IsFullBounded_markedRelabelByNonrootPermutation target _ htarget))
    epsilon fA cumulant z

/-- The same for the Remark-5.13 average. -/
theorem definition514MarkedEquation542OrbitAverage_eq_of_normalized_iso_ofFullBounded
    (iso : Definition514MarkedExactFAtRootIso source target)
    (sourceNormalized : Definition514QNormalizedLabelSet source)
    (targetNormalized : Definition514QNormalizedLabelSet target)
    {penrose : Definition57SubdomainCarrierExactPenroseFamily d
      (definition57FullBoundedEmbedding N ell)}
    (h515 : Definition57FullBoundedEquation515CarrierExact d N ell penrose)
    (hsource : Definition57IsFullBounded N (definition514MarkedOneLayerMolecule source))
    (htarget : Definition57IsFullBounded N (definition514MarkedOneLayerMolecule target))
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d Q) :
    definition514MarkedEquation542OrbitAverage (definition57FullBoundedPenroseExtend penrose)
        target epsilon fA cumulant z =
      definition514MarkedEquation542OrbitAverage (definition57FullBoundedPenroseExtend penrose)
        source epsilon fA cumulant z :=
  definition514MarkedEquation542OrbitAverage_eq_of_normalized_iso_ofPair iso
    sourceNormalized targetNormalized
    (fun permutation =>
      (iso.normalizedOrbitTermOrderIso sourceNormalized targetNormalized
        permutation).equation515Instance_ofFullBounded h515
        (definition57IsFullBounded_markedRelabelByNonrootPermutation source permutation hsource)
        (definition57IsFullBounded_markedRelabelByNonrootPermutation target _ htarget))
    epsilon fA cumulant z

end

end Boltzmann.HardSphere

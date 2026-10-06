module

public import Boltzmann.HardSphere.Definition514MarkedDataIsoWeight
public import Boltzmann.HardSphere.Definition514MarkedPenroseRawTermProvenance

/-!
# Marked isomorphisms without an order premise, and constancy of the (5.61) orbits

Locked source: arXiv:2408.07818v3, Definition 5.7(2c) and equation (5.15),
printed page 41; Remark 5.13 and equation (5.42), printed pages 44 and 50;
Part 2 of the proof of Proposition 5.16, printed page 52.

The naturality chain of the (5.42) weight carries two separate premises for a
marked isomorphism: the printed equation (5.15), which holds for relabelings
that preserve the order of labels within each component, and the
order-preservation certificate needed to produce such a relabeling.  A
Definition-3.3 isomorphism of marked representatives carries no order
certificate, and a non-root permutation of one representative need not
preserve the order either.

Equation (5.15) mentions no label, and the data form
`Definition57Equation515DataAtPair` states it for the underlying molecule-data
isomorphism.  Against that form the order premise disappears: this file proves
the (5.42) weight natural under every marked isomorphism, and deduces that
each Remark-5.13 orbit term of a marked representative equals the term of the
representative itself.  The orbit is therefore constant, its sum is the
factorial multiple of one term, and its Remark-5.13 average is that term.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule MeasureTheory

noncomputable section

variable {d : ℕ} {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

/-! ## Cumulant transport along a data isomorphism -/

/-- A coherent cumulant is the pullback of its own value along every marked
data isomorphism. -/
theorem Definition514RelabelingCoherentCumulant.value_eq_pullback_dataIso
    (cumulant : Definition514RelabelingCoherentCumulant d)
    {Q' : Finset ℕ}
    {source : Definition514MarkedExactFAtRoot parameters ell Q}
    {target : Definition514MarkedExactFAtRoot parameters ell Q'}
    (iso : Definition514MarkedDataIso source target) :
    cumulant.value target.previousLabels =
      iso.pullbackCumulant d (cumulant.value source.previousLabels) := by
  funext z
  exact cumulant.natural iso.previousLabelEquiv z

namespace Definition514MarkedExactFAtRootIso

variable {source target : Definition514MarkedExactFAtRoot parameters ell Q}

/-- Every Definition-3.3 isomorphism of marked representatives preserves the
root physical labels, so the two root configurations read from one external
`Q`-configuration correspond. -/
theorem rootConfigurationOfLabels_natural (d : ℕ)
    (iso : Definition514MarkedExactFAtRootIso source target)
    (z : Definition514RootLabelConfiguration d Q) :
    iso.moleculeIso.dataIso.rootConfigurationMeasurableEquiv d
        (definition514RootConfigurationOfLabels d target z) =
      definition514RootConfigurationOfLabels d source z := by
  funext root
  rw [MoleculeDataIso.rootConfigurationMeasurableEquiv_apply]
  unfold definition514RootConfigurationOfLabels
  apply congrArg z
  apply Subtype.ext
  exact iso.moleculeIso.rootLabel_map root.1 root.2

/-- **The unchecked (5.42) weight is natural under every marked isomorphism.**
The printed order-preservation premise is not used: the only Penrose input is
equation (5.15) for the underlying molecule-data isomorphism. -/
theorem uncheckedPenroseWeight_natural_ofDataPair
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (h515 : Definition57Equation515DataAtPair penrose
      (source := definition514MarkedOneLayerMolecule source)
      (target := definition514MarkedOneLayerMolecule target)
      iso.moleculeIso.dataIso)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (EH : Definition514MarkedLabelConfiguration d source → ℝ)
    (z : Definition514RootLabelConfiguration d Q) :
    definition514MarkedEquation542UncheckedPenroseWeight penrose target epsilon fA
        ((Definition514MarkedDataIso.ofMarkedIso iso).pullbackCumulant d EH) z =
      definition514MarkedEquation542UncheckedPenroseWeight penrose source epsilon fA
        EH z :=
  (Definition514MarkedDataIso.ofMarkedIso iso).uncheckedPenroseWeight_eq_of_rootAgreement
    h515 epsilon fA EH z z (rootConfigurationOfLabels_natural d iso z)

/-- The same statement with the cumulant read on each carrier, which is the
form the Remark-5.13 orbit sum uses. -/
theorem uncheckedPenroseWeight_cumulant_natural_ofDataPair
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (h515 : Definition57Equation515DataAtPair penrose
      (source := definition514MarkedOneLayerMolecule source)
      (target := definition514MarkedOneLayerMolecule target)
      iso.moleculeIso.dataIso)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d Q) :
    definition514MarkedEquation542UncheckedPenroseWeight penrose target epsilon fA
        (cumulant.value target.previousLabels) z =
      definition514MarkedEquation542UncheckedPenroseWeight penrose source epsilon fA
        (cumulant.value source.previousLabels) z := by
  rw [cumulant.value_eq_pullback_dataIso (Definition514MarkedDataIso.ofMarkedIso iso)]
  exact uncheckedPenroseWeight_natural_ofDataPair iso h515 epsilon fA _ z

end Definition514MarkedExactFAtRootIso

/-! ## Constancy of the Remark-5.13 orbit -/

variable {marked : Definition514MarkedExactFAtRoot parameters ell Q}
  {penrose : Definition57CarrierExactPenroseFamily d ell}

/-- Equation (5.15) for every non-root permutation of one marked
representative: the exact instances the Remark-5.13 orbit of that
representative consumes. -/
def Definition514MarkedOrbitEquation515Data
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) : Prop :=
  ∀ permutation : NonrootLinePermutation marked.molecule.1,
    Definition57Equation515DataAtPair penrose
      (source := definition514MarkedOneLayerMolecule marked)
      (target := definition514MarkedOneLayerMolecule
        (definition514MarkedRelabelByNonrootPermutation marked permutation))
      (definition514MarkedRelabelByNonrootPermutationIso marked
        permutation).moleculeIso.dataIso

/-- The data form of equation (5.15) supplies those instances. -/
theorem Definition514MarkedOrbitEquation515Data.of_dataCarrierExact
    (h : Definition57Equation515DataCarrierExact d ell penrose)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    Definition514MarkedOrbitEquation515Data penrose marked :=
  fun _ => h _ _ _

/-- **Every Remark-5.13 orbit term equals the term of the representative
itself.**  A non-root permutation changes no molecule data, so the required
instance of (5.15) is the one at its own data isomorphism. -/
theorem definition514MarkedEquation542UncheckedOrbitTerm_eq
    (h515 : Definition514MarkedOrbitEquation515Data penrose marked)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d Q)
    (permutation : NonrootLinePermutation marked.molecule.1) :
    definition514MarkedEquation542UncheckedPenroseWeight penrose
        (definition514MarkedRelabelByNonrootPermutation marked permutation)
        epsilon fA
        (cumulant.value
          (definition514MarkedRelabelByNonrootPermutation marked
            permutation).previousLabels) z =
      definition514MarkedEquation542UncheckedPenroseWeight penrose marked epsilon fA
        (cumulant.value marked.previousLabels) z :=
  Definition514MarkedExactFAtRootIso.uncheckedPenroseWeight_cumulant_natural_ofDataPair
    (definition514MarkedRelabelByNonrootPermutationIso marked permutation)
    (h515 permutation) epsilon fA cumulant z

/-- **The Remark-5.13 orbit sum is the factorial multiple of one term.** -/
theorem definition514MarkedEquation542OrbitSum_eq_factorial_mul
    (h515 : Definition514MarkedOrbitEquation515Data penrose marked)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d Q) :
    definition514MarkedEquation542OrbitSum penrose marked epsilon fA cumulant z =
      (marked.molecule.1.data.layers.nonrootLineNumber.factorial : ℝ) *
        definition514MarkedEquation542UncheckedPenroseWeight penrose marked epsilon
          fA (cumulant.value marked.previousLabels) z := by
  unfold definition514MarkedEquation542OrbitSum
  rw [Finset.sum_congr rfl fun permutation _ =>
    definition514MarkedEquation542UncheckedOrbitTerm_eq h515 epsilon fA cumulant z
      permutation]
  simp [NonrootLinePermutation.card]

/-- **The Remark-5.13 orbit average is the term of the representative
itself.**  This is the equation-(5.61) orbit collapse, with no integrability
premise and no order-preservation premise. -/
theorem definition514MarkedEquation542OrbitAverage_eq_uncheckedWeight
    (h515 : Definition514MarkedOrbitEquation515Data penrose marked)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d Q) :
    definition514MarkedEquation542OrbitAverage penrose marked epsilon fA cumulant z =
      definition514MarkedEquation542UncheckedPenroseWeight penrose marked epsilon fA
        (cumulant.value marked.previousLabels) z := by
  unfold definition514MarkedEquation542OrbitAverage
  rw [definition514MarkedEquation542OrbitSum_eq_factorial_mul h515 epsilon fA
    cumulant z]
  exact mul_div_cancel_left₀ _ (by
    exact_mod_cast Nat.factorial_ne_zero
      marked.molecule.1.data.layers.nonrootLineNumber)

/-! ## The orbit-collapse premise, discharged -/

/-- **The Remark-5.13 orbit collapses to the weight of the representative.**
`Definition514MarkedPenroseOrbitCollapsesToScalar` was recorded as a
deliberately strong local premise because a non-root permutation need not
preserve the order of labels within a component.  Against the data form of
(5.15) the order plays no part, and the premise is a theorem. -/
theorem definition514MarkedPenroseOrbitCollapsesToScalar_ofOrbitEquation515
    (h515 : Definition514MarkedOrbitEquation515Data penrose marked)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (integrable : Definition514MarkedOrbitIntegrable penrose marked fA cumulant)
    (z : Definition514RootLabelConfiguration d Q) :
    Definition514MarkedPenroseOrbitCollapsesToScalar penrose marked epsilon fA
      cumulant integrable z
      (definition514MarkedEquation542UncheckedPenroseWeight penrose marked epsilon
        fA (cumulant.value marked.previousLabels) z) := by
  intro permutation
  have hchecked := congrFun
    (definition514MarkedEquation542UncheckedPenroseWeight_eq_checked penrose
      (definition514MarkedRelabelByNonrootPermutation marked permutation)
      epsilon fA
      (cumulant.value
        (definition514MarkedRelabelByNonrootPermutation marked
          permutation).previousLabels)
      (integrable permutation)) z
  exact hchecked.symm.trans
    (definition514MarkedEquation542UncheckedOrbitTerm_eq h515 epsilon fA cumulant z
      permutation)

/-- The same collapse, with the selected scalar read on any marked
representative carrying an isomorphic molecule and a corresponding evaluation
point.  This is the form (5.62)-(5.63) use: the class of `T_Λℓ` is evaluated
at `z_r` through the isomorphism that renames its root. -/
theorem definition514MarkedPenroseOrbitCollapsesToScalar_ofDataIso
    {Q' : Finset ℕ} {other : Definition514MarkedExactFAtRoot parameters ell Q'}
    (iso : Definition514MarkedDataIso marked other)
    (h515 : Definition514MarkedOrbitEquation515Data penrose marked)
    (h515pair : Definition57Equation515DataAtPair penrose
      (source := definition514MarkedOneLayerMolecule marked)
      (target := definition514MarkedOneLayerMolecule other) iso.dataIso)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (integrable : Definition514MarkedOrbitIntegrable penrose marked fA cumulant)
    (z : Definition514RootLabelConfiguration d Q)
    (z' : Definition514RootLabelConfiguration d Q')
    (hroot : iso.dataIso.rootConfigurationMeasurableEquiv d
          (definition514RootConfigurationOfLabels d other z') =
        definition514RootConfigurationOfLabels d marked z) :
    Definition514MarkedPenroseOrbitCollapsesToScalar penrose marked epsilon fA
      cumulant integrable z
      (definition514MarkedEquation542UncheckedPenroseWeight penrose other epsilon
        fA (cumulant.value other.previousLabels) z') := by
  have htransport :
      definition514MarkedEquation542UncheckedPenroseWeight penrose other epsilon fA
          (cumulant.value other.previousLabels) z' =
        definition514MarkedEquation542UncheckedPenroseWeight penrose marked epsilon fA
          (cumulant.value marked.previousLabels) z := by
    rw [cumulant.value_eq_pullback_dataIso iso]
    exact iso.uncheckedPenroseWeight_eq_of_rootAgreement h515pair epsilon fA
      (cumulant.value marked.previousLabels) z z' hroot
  rw [htransport]
  exact definition514MarkedPenroseOrbitCollapsesToScalar_ofOrbitEquation515 h515
    epsilon fA cumulant integrable z

/-- The Remark-5.13 average equals the weight read on the isomorphic
representative. -/
theorem definition514MarkedEquation542OrbitAverage_eq_ofDataIso
    {Q' : Finset ℕ} {other : Definition514MarkedExactFAtRoot parameters ell Q'}
    (iso : Definition514MarkedDataIso marked other)
    (h515 : Definition514MarkedOrbitEquation515Data penrose marked)
    (h515pair : Definition57Equation515DataAtPair penrose
      (source := definition514MarkedOneLayerMolecule marked)
      (target := definition514MarkedOneLayerMolecule other) iso.dataIso)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d Q)
    (z' : Definition514RootLabelConfiguration d Q')
    (hroot : iso.dataIso.rootConfigurationMeasurableEquiv d
          (definition514RootConfigurationOfLabels d other z') =
        definition514RootConfigurationOfLabels d marked z) :
    definition514MarkedEquation542OrbitAverage penrose marked epsilon fA cumulant z =
      definition514MarkedEquation542UncheckedPenroseWeight penrose other epsilon fA
        (cumulant.value other.previousLabels) z' := by
  rw [definition514MarkedEquation542OrbitAverage_eq_uncheckedWeight h515 epsilon fA
    cumulant z, cumulant.value_eq_pullback_dataIso iso]
  exact (iso.uncheckedPenroseWeight_eq_of_rootAgreement h515pair epsilon fA
    (cumulant.value marked.previousLabels) z z' hroot).symm

end

end Boltzmann.HardSphere

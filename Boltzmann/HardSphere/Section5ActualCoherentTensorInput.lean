module

public import Boltzmann.HardSphere.Definition514CoherentCumulantNormalization
public import Boltzmann.HardSphere.Definition514MarkedInputIntegrable
public import Boltzmann.HardSphere.Section5ActualRootMarginalCoordinates

/-!
# The actual finite coherent tensor input on the original particle labels

This is the complete sum over H contained in [N], with the original
coherent cumulant on H and one-particle factors on its complement. Its
permutation invariance reindexes this same sum, including the empty set.
No expansion of the actual previous correlation is assumed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped BigOperators
noncomputable section

/-- The complete original finite tensor sum, on the literal labels [N]. -/
def actualCoherentTensorDensity {d : ℕ} (N : ℕ) (fA : PhasePoint d → ℝ)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (initial : Definition51FullConfiguration d N) : ℝ :=
  ∑' H : {H : Finset ℕ // H ⊆ Finset.Icc 1 N},
    (∏ label : Definition46ParticleLabel N,
      if label.val ∈ H.val then 1 else fA (initial label)) *
    cumulant.coherent.value H.val (fun label => initial ⟨label.val, H.property label.property⟩)

private def extendedNames {N : ℕ} (names : Equiv.Perm (Definition46ParticleLabel N)) :
    Equiv.Perm ℕ :=
  names.subtypeCongr (Equiv.refl {label : ℕ // label ∉ Finset.Icc 1 N})

private theorem extendedNames_apply {N : ℕ}
    (names : Equiv.Perm (Definition46ParticleLabel N)) (label : Definition46ParticleLabel N) :
    extendedNames names label.val = (names label).val :=
  Equiv.Perm.subtypeCongr.left_apply_subtype names _ label

private theorem extendedNames_mem {N : ℕ}
    (names : Equiv.Perm (Definition46ParticleLabel N)) (label : ℕ) :
    extendedNames names label ∈ Finset.Icc 1 N ↔ label ∈ Finset.Icc 1 N := by
  by_cases belongs : label ∈ Finset.Icc 1 N
  · rw [show extendedNames names label = (names ⟨label, belongs⟩).val from
      extendedNames_apply names ⟨label, belongs⟩]
    exact iff_of_true (names ⟨label, belongs⟩).property belongs
  · simp only [extendedNames, Equiv.Perm.subtypeCongr.right_apply names _ belongs,
      Equiv.refl_apply, belongs]

private def subsetNames {N : ℕ} (names : Equiv.Perm (Definition46ParticleLabel N)) :
    {H : Finset ℕ // H ⊆ Finset.Icc 1 N} ≃ {H : Finset ℕ // H ⊆ Finset.Icc 1 N} :=
  (extendedNames names).finsetCongr.subtypeEquiv (fun H => by
    change H ⊆ Finset.Icc 1 N ↔ H.map (extendedNames names).toEmbedding ⊆ Finset.Icc 1 N
    constructor
    · intro included label belongs
      obtain ⟨original, originalMem, rfl⟩ := Finset.mem_map.mp belongs
      exact (extendedNames_mem names original).mpr (included originalMem)
    · intro included label belongs
      exact (extendedNames_mem names label).mp
        (included (Finset.mem_map.mpr ⟨label, belongs, rfl⟩)))

private theorem subsetNames_mem {N : ℕ}
    (names : Equiv.Perm (Definition46ParticleLabel N))
    (H : {H : Finset ℕ // H ⊆ Finset.Icc 1 N}) (label : Definition46ParticleLabel N) :
    (names label).val ∈ (subsetNames names H).val ↔ label.val ∈ H.val := by
  change (names label).val ∈ H.val.map (extendedNames names).toEmbedding ↔ _
  rw [← extendedNames_apply names label]
  simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply]

private def markedNames {N : ℕ} (names : Equiv.Perm (Definition46ParticleLabel N))
    (H : {H : Finset ℕ // H ⊆ Finset.Icc 1 N}) :
    {label : ℕ // label ∈ H.val} ≃ {label : ℕ // label ∈ (subsetNames names H).val} :=
  (extendedNames names).subtypeEquiv (fun label => by
    change label ∈ H.val ↔ extendedNames names label ∈ H.val.map (extendedNames names).toEmbedding
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply])

/-- Reindexing the original H-sum proves genuine particle symmetry of its input. -/
theorem actualCoherentTensorDensity_symmetric {d : ℕ} (N : ℕ) (fA : PhasePoint d → ℝ)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (names : Equiv.Perm (Definition46ParticleLabel N)) (initial : Definition51FullConfiguration d N) :
    actualCoherentTensorDensity N fA cumulant (fun label => initial (names label)) =
      actualCoherentTensorDensity N fA cumulant initial := by
  unfold actualCoherentTensorDensity
  conv_rhs => rw [← (subsetNames names).tsum_eq]
  apply tsum_congr
  intro H
  apply congrArg₂ (· * ·)
  · apply Fintype.prod_equiv names
    intro label
    simp only [subsetNames_mem names H label]
  · have natural := cumulant.coherent.natural (markedNames names H)
      (fun label => initial ⟨label.val, (subsetNames names H).property label.property⟩)
    refine Eq.trans ?_ natural.symm
    apply congrArg (cumulant.coherent.value H.val)
    funext label
    apply congrArg initial
    apply Subtype.ext
    exact (extendedNames_apply names ⟨label.val, H.property label.property⟩).symm

private theorem actualTensorTerm_integrable {d N : ℕ}
    (H : {H : Finset ℕ // H ⊆ Finset.Icc 1 N})
    (fA : PhasePoint d → ℝ) (EH : ({label : ℕ // label ∈ H.val} → PhasePoint d) → ℝ)
    (factorL1 : Integrable fA) (cumulantL1 : Integrable EH) :
    Integrable (fun initial : Definition51FullConfiguration d N =>
      (∏ label : Definition46ParticleLabel N, if label.val ∈ H.val then 1 else fA (initial label)) *
        EH (fun label => initial ⟨label.val, H.property label.property⟩)) := by
  let selected : Definition46ParticleLabel N → Prop := fun label => label.val ∈ H.val
  let names : {label : ℕ // label ∈ H.val} ≃ {label : Definition46ParticleLabel N // selected label} := {
    toFun := fun label => ⟨⟨label.val, H.property label.property⟩, label.property⟩
    invFun := fun label => ⟨label.val.val, label.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Definition46ParticleLabel N => PhasePoint d) selected
  let prior : ({label : Definition46ParticleLabel N // selected label} → PhasePoint d) → ℝ :=
    fun phases => EH (fun label => phases (names label))
  let tensor : ({label : Definition46ParticleLabel N // ¬ selected label} → PhasePoint d) → ℝ :=
    fun phases => ∏ label, fA (phases label)
  have priorL1 : Integrable prior := by
    let chart := MeasurableEquiv.piCongrLeft (fun _ => PhasePoint d) names.symm
    have preserving := volume_measurePreserving_piCongrLeft (fun _ => PhasePoint d) names.symm
    refine ((preserving.integrable_comp_emb chart.measurableEmbedding).mpr cumulantL1).congr
      (Filter.Eventually.of_forall fun phases => ?_)
    apply congrArg EH
    funext label
    change chart phases label = phases (names label)
    simpa only [Equiv.symm_apply_apply] using
      MeasurableEquiv.piCongrLeft_apply_apply names.symm
        (β := fun _ : {label : ℕ // label ∈ H.val} => PhasePoint d) phases (names label)
  have tensorL1 : Integrable tensor := Integrable.fintype_prod_dep (fun _ => factorL1)
  have splitMP : MeasurePreserving split
      (volume : Measure (Definition51FullConfiguration d N))
      ((volume : Measure ({label : Definition46ParticleLabel N // selected label} → PhasePoint d)).prod
        (volume : Measure ({label : Definition46ParticleLabel N // ¬ selected label} → PhasePoint d))) := by
    convert measurePreserving_piEquivPiSubtypeProd
      (α := fun _ : Definition46ParticleLabel N => PhasePoint d)
      (fun _ => (volume : Measure (PhasePoint d))) selected using 1 <;> rfl
  have joint := (splitMP.integrable_comp_emb split.measurableEmbedding).mpr (priorL1.mul_prod tensorL1)
  refine joint.congr (Filter.Eventually.of_forall fun initial => ?_)
  change prior (split initial).1 * tensor (split initial).2 = _
  rw [mul_comm]
  apply congrArg₂ (· * ·)
  · symm
    let factor : Definition46ParticleLabel N → ℝ :=
      fun label => if label.val ∈ H.val then 1 else fA (initial label)
    change (∏ label, factor label) = _
    rw [← Fintype.prod_subtype_mul_prod_subtype selected factor]
    have selectedOne : (∏ label : {label : Definition46ParticleLabel N // selected label}, factor label.val) = 1 :=
      Finset.prod_eq_one (fun label _ => ite_eq_left label.property)
    rw [selectedOne, one_mul]
    apply Finset.prod_congr rfl
    intro label _
    exact ite_eq_right label.property
  · rfl

/-- Input L1 follows from the actual disjoint marked/complement coordinate
split and the finite original H-sum; it is not an output-integrability premise. -/
theorem actualCoherentTensorDensity_integrable {d : ℕ} (N : ℕ) (fA : PhasePoint d → ℝ)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (factorL1 : Integrable fA) (cumulantL1 : ∀ H, Integrable (cumulant.coherent.value H)) :
    Integrable (actualCoherentTensorDensity N fA cumulant) := by
  letI : Fintype {H : Finset ℕ // H ⊆ Finset.Icc 1 N} :=
    Fintype.subtype (Finset.Icc 1 N).powerset (fun _ => Finset.mem_powerset)
  unfold actualCoherentTensorDensity
  simp only [tsum_fintype]
  exact integrable_finsetSum Finset.univ (fun H _ =>
    actualTensorTerm_integrable H fA (cumulant.coherent.value H.val) factorL1 (cumulantL1 H.val))

end
end Boltzmann.HardSphere.Section5ActualAE.Topological

namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open MeasureTheory Boltzmann.Molecule
open scoped BigOperators

/-- The existing disjoint marked/complement L1 producer, exposed for the
proper-subset terms in the actual initial cumulant construction. -/
theorem integrable_actualTensorTerm {d N : ℕ}
    (H : {H : Finset ℕ // H ⊆ Finset.Icc 1 N})
    (fA : PhasePoint d → ℝ) (EH : ({label : ℕ // label ∈ H.val} → PhasePoint d) → ℝ)
    (factorL1 : Integrable fA) (cumulantL1 : Integrable EH) :
    Integrable (fun initial : Definition51FullConfiguration d N =>
      (∏ label : Definition46ParticleLabel N, if label.val ∈ H.val then 1 else fA (initial label)) *
        EH (fun label => initial ⟨label.val, H.property label.property⟩)) :=
  actualTensorTerm_integrable H fA EH factorL1 cumulantL1

end Boltzmann.HardSphere.Section5ActualAE.Topological

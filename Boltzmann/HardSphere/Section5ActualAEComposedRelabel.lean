module

public import Boltzmann.HardSphere.Section5ActualAEPartialRelabel
public import Boltzmann.HardSphere.Section5ActualAERawGateRelabel
public import Boltzmann.HardSphere.InteractionIndicatorsRelabelMolecule

/-!
# Actual disjoint composition and interaction guards under relabeling

The original subset-family and union-index actions are reused. Actual
partial covariance supplies the actual ambient disjoint composition;
coordinates outside the union retain the original frozen values. One
full-initial conull set precedes all permutations, component families and
times. The concrete raw interaction Boolean is then transported on the
SAME actual composed path and the SAME physical pair of represented edges.
No total realization or supplied flow/rule covariance is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- The actual disjoint composition is covariant on one full-initial
conull set before every permutation, block family, time and label. -/
theorem ae_ambientComposedPartialFlowMap_relabel
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (sigma : Equiv.Perm (Definition46ParticleLabel N)) (k : ℕ)
        (subsets : Definition51DisjointParticleSubsets N k) (time : ℝ≥0)
        (label : Definition46ParticleLabel N),
        ambientComposedPartialFlowMap hd positive Lambda Gamma
            (definition51RelabelDisjointParticleSubsets sigma subsets) time initial (sigma label) =
          ambientComposedPartialFlowMap hd positive Lambda Gamma subsets time
            (fun current => initial (sigma current)) label := by
  rw [ae_all_iff]
  intro sigma
  have preserving : MeasurePreserving
      (fun initial : Definition51FullConfiguration d N => fun label => initial (sigma label))
      volume volume := by
    convert volume_measurePreserving_piCongrLeft
      (fun _ : Definition46ParticleLabel N => PhasePoint d) sigma.symm using 1
    funext initial label
    simpa only [Equiv.symm_apply_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply sigma.symm
        (β := fun _ : Definition46ParticleLabel N => PhasePoint d)
        initial (sigma label)).symm
  filter_upwards [preserving.quasiMeasurePreserving.ae
    (ae_allSubset_partialTrajectory_relabel hd positive Lambda Gamma)] with initial same
  intro k subsets time label
  by_cases active : ∃ index : Fin k, label ∈ subsets.subset index
  · obtain ⟨index, member⟩ := active
    have targetMember : sigma label ∈
        (definition51RelabelDisjointParticleSubsets sigma subsets).subset index :=
      Finset.mem_image_of_mem sigma member
    rw [ambientComposedPartialFlowMap_apply_mem hd positive Lambda Gamma _ time initial
        index (sigma label) targetMember,
      ambientComposedPartialFlowMap_apply_mem hd positive Lambda Gamma subsets time
        _ index label member]
    change partialTrajectory hd positive Lambda Gamma ((subsets.subset index).image sigma)
      (definition51RestrictConfiguration ((subsets.subset index).image sigma) initial)
      time ⟨sigma label, targetMember⟩ = _
    rw [definition51RestrictConfiguration_image, same (subsets.subset index) sigma time]
    change partialTrajectory hd positive Lambda Gamma (subsets.subset index)
      (definition51RestrictConfiguration (subsets.subset index)
        (fun current => initial (sigma current))) time
      ((definition51SubsetLabelRelabelEquiv sigma (subsets.subset index)).symm
        ⟨sigma label, targetMember⟩) = _
    rw [show (definition51SubsetLabelRelabelEquiv sigma (subsets.subset index)).symm
      ⟨sigma label, targetMember⟩ = ⟨label, member⟩ from
        Subtype.ext (sigma.symm_apply_apply label)]
  · have inactive : ¬ ∃ index : Fin k, sigma label ∈
        (definition51RelabelDisjointParticleSubsets sigma subsets).subset index := by
      rintro ⟨index, member⟩
      obtain ⟨current, currentMember, equal⟩ := Finset.mem_image.mp member
      exact active ⟨index, sigma.injective equal ▸ currentMember⟩
    simp only [ambientComposedPartialFlowMap, dite_eq_right active, dite_eq_right inactive]

/-- The actual two-component union trajectory uses exactly the existing
physical union-index equivalence, uniformly over all original pairs. -/
theorem ae_composedUnionTrajectory_relabel
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (sigma : Equiv.Perm (Definition46ParticleLabel N)) (ell : ℕ)
        (molecules : Definition53DisjointMoleculePair N ell),
        TrajectoryConjugate
          (composedUnionTrajectory hd positive Lambda Gamma molecules
            (fun label => initial (sigma label)))
          (composedUnionTrajectory hd positive Lambda Gamma
            (definition53RelabelDisjointMoleculePair sigma molecules) initial)
          (definition53RelabelUnionIndexEquiv sigma molecules) := by
  filter_upwards [ae_ambientComposedPartialFlowMap_relabel hd positive Lambda Gamma]
    with initial same
  intro sigma ell molecules time index
  have indexEq : (Fintype.equivFin (Definition51SubsetLabel
      (definition53RelabelDisjointMoleculePair sigma molecules).unionParticleSet)).symm
      (definition53RelabelUnionIndexEquiv sigma molecules index) =
        definition53RelabelUnionLabelEquiv sigma molecules
          ((Fintype.equivFin (Definition51SubsetLabel molecules.unionParticleSet)).symm index) := by
    simp only [definition53RelabelUnionIndexEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  change ambientComposedPartialFlowMap hd positive Lambda Gamma molecules.composedSubsets
      time (fun label => initial (sigma label))
      ((Fintype.equivFin (Definition51SubsetLabel molecules.unionParticleSet)).symm index).1 =
    ambientComposedPartialFlowMap hd positive Lambda Gamma
      (definition53RelabelDisjointMoleculePair sigma molecules).composedSubsets time initial
      ((Fintype.equivFin (Definition51SubsetLabel
        (definition53RelabelDisjointMoleculePair sigma molecules).unionParticleSet)).symm
          (definition53RelabelUnionIndexEquiv sigma molecules index)).1
  rw [indexEq, definition53RelabelUnionLabelEquiv_coe,
    definition53RelabelDisjointMoleculePair_composedSubsets]
  exact (same sigma 2 molecules.composedSubsets time _).symm

/-- The genuine raw truncation Boolean agrees on the actual composed
prefix and the corresponding original edge pair, on one full-initial
conull set before all permutations, molecules, queries and represented edges. -/
theorem ae_composedRawCausalGoverningValue_relabel
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (sigma : Equiv.Perm (Definition46ParticleLabel N)) (ell : ℕ)
        (molecules : Definition53DisjointMoleculePair N ell) (query : ℝ≥0)
        (firstEdge : molecules.first.data.incidence.Edge)
        (secondEdge : molecules.second.data.incidence.Edge),
        rawCausalGoverningValue (epsilon := epsilon) Lambda Gamma
            (composedUnionTrajectory hd positive Lambda Gamma molecules
              (fun label => initial (sigma label))) query
            (molecules.edgeParticlePair firstEdge secondEdge) =
          rawCausalGoverningValue (epsilon := epsilon) Lambda Gamma
            (composedUnionTrajectory hd positive Lambda Gamma
              (definition53RelabelDisjointMoleculePair sigma molecules) initial) query
            ((definition53RelabelDisjointMoleculePair sigma molecules).edgeParticlePair
              firstEdge secondEdge) := by
  filter_upwards [ae_composedUnionTrajectory_relabel hd positive Lambda Gamma] with initial same
  intro sigma ell molecules query firstEdge secondEdge
  have result := rawCausalGoverningValue_conjugate (epsilon := epsilon) (same sigma ell molecules)
    Lambda Gamma query (molecules.edgeParticlePair firstEdge secondEdge)
  rwa [definition53RelabelDisjointMoleculePair_edgeParticlePair] at result

end
end Boltzmann.HardSphere.Section5ActualAE

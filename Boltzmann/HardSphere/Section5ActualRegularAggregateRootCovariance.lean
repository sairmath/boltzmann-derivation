module

public import Boltzmann.HardSphere.Section5ActualRegularGraphAggregate
public import Boltzmann.HardSphere.Section5ActualRegularGraphRootCovariance
public import Boltzmann.HardSphere.Definition537PhysicalBaseRelabel

/-!
# Root covariance of the complete original regular aggregate

Extend a permutation of [s] by the identity on its complement. Relabeling
acts on the existing normalized physical C quotient. The actual trace-mask
readback removes the choice of its representative, so the complete original
class sum inherits the proved graph covariance. No individual signed orbit
term is asserted to be constant and the original error is not used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators

noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters}

private def rootAmbientPermutation (roots : Equiv.Perm (Definition510Root s)) : Equiv.Perm ℕ :=
  roots.subtypeCongr (Equiv.refl {label : ℕ // label ∉ Finset.Icc 1 s})

private theorem rootAmbient_apply (roots : Equiv.Perm (Definition510Root s))
    (root : Definition510Root s) : rootAmbientPermutation roots root.1 = (roots root).1 :=
  Equiv.Perm.subtypeCongr.left_apply_subtype roots _ root

private theorem rootAmbient_outside (roots : Equiv.Perm (Definition510Root s))
    (label : ℕ) (outside : label ∉ Finset.Icc 1 s) : rootAmbientPermutation roots label = label :=
  Equiv.Perm.subtypeCongr.right_apply roots _ outside

private theorem rootAdmissible (s_le_N : s ≤ N) (roots : Equiv.Perm (Definition510Root s)) :
    Definition537AmbientNormalizationPermutation N 0 (rootAmbientPermutation roots) where
  fixes_root := by
    intro label member
    have bounds := Finset.mem_Icc.mp member
    omega
  maps_bound := by
    intro label member
    by_cases root : label ∈ Finset.Icc 1 s
    · rw [rootAmbient_apply roots ⟨label, root⟩]
      exact Finset.Icc_subset_Icc le_rfl s_le_N (roots ⟨label, root⟩).2
    · rw [rootAmbient_outside roots label root]
      exact member

/-- The original ambient particle permutation induced by a permutation of
the fixed paper roots. Every nonroot particle remains fixed. -/
def actualRegularRootParticlePermutation (s_le_N : s ≤ N)
    (roots : Equiv.Perm (Definition510Root s)) : Equiv.Perm (Definition46ParticleLabel N) :=
  (rootAdmissible s_le_N roots).toParticleLabelPerm

/-- The root-coordinate reader of the ambient permutation. -/
theorem actualRegularRootParticlePermutation_root (s_le_N : s ≤ N)
    (roots : Equiv.Perm (Definition510Root s)) (root : Definition510Root s) :
    (actualRegularRootParticlePermutation s_le_N roots
      (definition510RootAmbientLabel s_le_N root)).1 = (roots root).1 :=
  rootAmbient_apply roots root

/-- In particular, the original tail coordinates are not permuted. -/
theorem actualRegularRootParticlePermutation_nonroot (s_le_N : s ≤ N)
    (roots : Equiv.Perm (Definition510Root s)) (label : Definition46ParticleLabel N)
    (nonroot : label.1 ∉ Finset.Icc 1 s) :
    actualRegularRootParticlePermutation s_le_N roots label = label :=
  Subtype.ext (rootAmbient_outside roots label.1 nonroot)

private theorem inverseAdmissible {sigma : Equiv.Perm ℕ}
    (admissible : Definition537AmbientNormalizationPermutation N 0 sigma) :
    Definition537AmbientNormalizationPermutation N 0 sigma.symm where
  fixes_root := by
    intro label member
    have bounds := Finset.mem_Icc.mp member
    omega
  maps_bound := by
    intro label member
    apply (admissible.mem_Icc_iff (sigma.symm label)).mpr
    simpa only [sigma.apply_symm_apply] using member

private def relabelRepresentative {sigma : Equiv.Perm ℕ}
    (admissible : Definition537AmbientNormalizationPermutation N 0 sigma)
    (representative : NormalizedPhysicalCRepresentative N ell parameters.Lambda parameters.Gamma) :
    NormalizedPhysicalCRepresentative N ell parameters.Lambda parameters.Gamma :=
  ⟨definition537RelabelPhysicalBase admissible representative.1, representative.2⟩

private def originalClassRelabel {sigma : Equiv.Perm ℕ}
    (admissible : Definition537AmbientNormalizationPermutation N 0 sigma) :
    NormalizedPhysicalCClass N ell parameters.Lambda parameters.Gamma →
      NormalizedPhysicalCClass N ell parameters.Lambda parameters.Gamma :=
  Quotient.map (relabelRepresentative admissible)
    (fun _ _ ⟨iso⟩ => ⟨iso.postcomposeLabels sigma⟩)

private theorem originalClassRelabel_inverse {sigma : Equiv.Perm ℕ}
    (admissible : Definition537AmbientNormalizationPermutation N 0 sigma)
    (cls : NormalizedPhysicalCClass N ell parameters.Lambda parameters.Gamma) :
    originalClassRelabel (inverseAdmissible admissible) (originalClassRelabel admissible cls) = cls := by
  refine Quotient.inductionOn cls ?_
  intro representative
  apply Quotient.sound
  refine ⟨{ dataIso := MoleculeDataIso.refl _
            label_map := ?_ }⟩
  intro line
  change (definition55BoundedFullPhysicalOneLayerCMoleculeLabeled representative.1).labels line =
    sigma.symm (sigma ((definition55BoundedFullPhysicalOneLayerCMoleculeLabeled representative.1).labels line))
  exact (sigma.symm_apply_apply _).symm

private def originalClassRelabelEquiv {sigma : Equiv.Perm ℕ}
    (admissible : Definition537AmbientNormalizationPermutation N 0 sigma) :
    Equiv.Perm (NormalizedPhysicalCClass N ell parameters.Lambda parameters.Gamma) where
  toFun := originalClassRelabel admissible
  invFun := originalClassRelabel (inverseAdmissible admissible)
  left_inv := originalClassRelabel_inverse admissible
  right_inv cls := by
    simpa only [Equiv.symm_symm] using originalClassRelabel_inverse (inverseAdmissible admissible) cls

private theorem relabelRepresentative_class {sigma : Equiv.Perm ℕ}
    (admissible : Definition537AmbientNormalizationPermutation N 0 sigma)
    (cls : NormalizedPhysicalCClass N ell parameters.Lambda parameters.Gamma) :
    Quotient.mk (normalizedPhysicalCSetoid N ell parameters.Lambda parameters.Gamma)
        (relabelRepresentative admissible cls.out) = originalClassRelabelEquiv admissible cls := by
  change originalClassRelabel admissible (Quotient.mk _ cls.out) = originalClassRelabel admissible cls
  rw [Quotient.out_eq]

private theorem trace_image_mono {s_le_N : s ≤ N}
    (first second : Definition510Equation525PhysicalBase N ell parameters)
    (iso : PhysicalLabeledMoleculeIso
      (definition510BaseLabeledMolecule (definition510Equation525PhysicalUnderlyingBase first))
      (definition510BaseLabeledMolecule (definition510Equation525PhysicalUnderlyingBase second)))
    (cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N)
    (member : ∃ forest, originalForestCreatedClassHasTrace first forest cls) :
    ∃ forest, originalForestCreatedClassHasTrace second forest cls := by
  obtain ⟨forest, target, targetClass⟩ := member
  obtain ⟨moved, ⟨movedIso⟩⟩ := physicalCreation_transportBaseIso first second iso forest target
  refine ⟨physicalBaseIsoForest first second iso forest, moved, ?_⟩
  have same :
      definition510Equation525PhysicalCreatedClass (definition510Equation525PhysicalForget
        ⟨second, physicalBaseIsoForest first second iso forest, moved⟩) =
      definition510Equation525PhysicalCreatedClass (definition510Equation525PhysicalForget
        ⟨first, forest, target⟩) :=
    (definition510Equation525PhysicalCreatedClass_eq_iff _ _).mpr ⟨movedIso.symm⟩
  exact same.trans targetClass

private theorem trace_image_iff {s_le_N : s ≤ N}
    (first second : Definition510Equation525PhysicalBase N ell parameters)
    (iso : PhysicalLabeledMoleculeIso
      (definition510BaseLabeledMolecule (definition510Equation525PhysicalUnderlyingBase first))
      (definition510BaseLabeledMolecule (definition510Equation525PhysicalUnderlyingBase second)))
    (cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N) :
    (∃ forest, originalForestCreatedClassHasTrace first forest cls) ↔
      ∃ forest, originalForestCreatedClassHasTrace second forest cls :=
  ⟨trace_image_mono first second iso cls, trace_image_mono second first iso.symm cls⟩

variable {d : ℕ} {s_le_N : s ≤ N} (two : 2 ≤ parameters.Lambda)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

private def representativeGraphOperator
    (representative : NormalizedPhysicalCRepresentative N ell parameters.Lambda parameters.Gamma)
    (density : Definition51FullConfiguration d N → ℝ)
    (output : Definition51FullConfiguration d N) : ℝ :=
  actualRegularGraphOperator (s_le_N := s_le_N) hd positive tau representative density output

include two in

private theorem ae_graph_physicalIso
    (first second : NormalizedPhysicalCRepresentative N ell parameters.Lambda parameters.Gamma)
    (iso : PhysicalLabeledMoleculeIso
      (definition55BoundedFullPhysicalOneLayerCMoleculeLabeled first.1)
      (definition55BoundedFullPhysicalOneLayerCMoleculeLabeled second.1)) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        representativeGraphOperator (s_le_N := s_le_N) hd positive tau first density output =
          representativeGraphOperator (s_le_N := s_le_N) hd positive tau second density output := by
  filter_upwards [ae_actualRegularGraphOperator_eq_traceMask_sum two hd positive tau
      (s_le_N := s_le_N) first,
    ae_actualRegularGraphOperator_eq_traceMask_sum two hd positive tau (s_le_N := s_le_N) second]
    with output firstRead secondRead
  intro density
  unfold representativeGraphOperator
  rw [firstRead density, secondRead density]
  apply tsum_congr
  intro cls
  by_cases firstTrace : ∃ forest, originalForestCreatedClassHasTrace first.1 forest cls
  · have secondTrace := (trace_image_iff first.1 second.1 iso cls).mp firstTrace
    rw [ite_eq_left firstTrace, ite_eq_left secondTrace]
  · have secondTrace : ¬ ∃ forest, originalForestCreatedClassHasTrace second.1 forest cls :=
      fun member => firstTrace ((trace_image_iff first.1 second.1 iso cls).mpr member)
    rw [ite_eq_right firstTrace, ite_eq_right secondTrace]

include two in
private theorem ae_graph_chosen_relabel {sigma : Equiv.Perm ℕ}
    (admissible : Definition537AmbientNormalizationPermutation N 0 sigma)
    (roots : Equiv.Perm (Definition510Root s))
    (rootMap : ∀ root, sigma root.1 = (roots root).1)
    (cls : NormalizedPhysicalCClass N ell parameters.Lambda parameters.Gamma) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        representativeGraphOperator (s_le_N := s_le_N) hd positive tau cls.out density
            (fun label => output (admissible.toParticleLabelPerm label)) =
          representativeGraphOperator (s_le_N := s_le_N) hd positive tau
            (originalClassRelabelEquiv admissible cls).out
            (fun initial => density (fun label => initial (admissible.toParticleLabelPerm label))) output := by
  have same := (relabelRepresentative_class admissible cls).trans
    (Quotient.out_eq (originalClassRelabelEquiv admissible cls)).symm
  obtain ⟨iso⟩ := Quotient.exact same
  filter_upwards [ae_actualRegularPenroseGraphOperator_relabel
      (definition510Equation525PhysicalUnderlyingBase cls.out.1) admissible s_le_N roots rootMap
      hd positive parameters.Lambda parameters.Gamma tau,
    ae_graph_physicalIso two hd positive tau (s_le_N := s_le_N)
      (relabelRepresentative admissible cls.out) (originalClassRelabelEquiv admissible cls).out iso]
    with output relabelRead physicalRead
  intro density
  exact (relabelRead density).trans
    (physicalRead (fun initial => density (fun label => initial (admissible.toParticleLabelPerm label))))

private def rootPull (roots : Equiv.Perm (Definition510Root s)) :
    Definition51FullConfiguration d N ≃ᵐ Definition51FullConfiguration d N :=
  MeasurableEquiv.piCongrLeft (fun _ : Definition46ParticleLabel N => PhasePoint d)
    (actualRegularRootParticlePermutation s_le_N roots).symm

private theorem rootPull_apply (roots : Equiv.Perm (Definition510Root s))
    (output : Definition51FullConfiguration d N) :
    rootPull (s_le_N := s_le_N) roots output =
      fun label => output (actualRegularRootParticlePermutation s_le_N roots label) := by
  funext label
  simpa only [rootPull, Equiv.symm_apply_apply] using
    (MeasurableEquiv.piCongrLeft_apply_apply
      (actualRegularRootParticlePermutation s_le_N roots).symm
      (β := fun _ : Definition46ParticleLabel N => PhasePoint d) output
      (actualRegularRootParticlePermutation s_le_N roots label))

/-- The entire original regular aggregate is covariant under every
permutation of [s], with the original complement fixed. This is one full
physical-output AE set before all signed inputs, and retains the input
pullback explicitly for the subsequent original marginal consumer. -/
theorem ae_fullRegularRetained_sum_root_covariance (ellPositive : 1 ≤ ell)
    (roots : Equiv.Perm (Definition510Root s)) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        (∑' retained : FullRegularRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters),
          fullRegularRetainedComplementTerm (s_le_N := s_le_N) two hd positive tau retained density
            (fun label => output (actualRegularRootParticlePermutation s_le_N roots label))) =
          ∑' retained : FullRegularRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters),
            fullRegularRetainedComplementTerm (s_le_N := s_le_N) two hd positive tau retained
              (fun initial => density (fun label => initial (actualRegularRootParticlePermutation s_le_N roots label)))
              output := by
  letI := normalizedPhysicalCClass_countable N ell parameters.Lambda parameters.Gamma
  let admissible := rootAdmissible s_le_N roots
  let P := rootPull (d := d) (s_le_N := s_le_N) roots
  have preserving : MeasurePreserving P volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Definition46ParticleLabel N => PhasePoint d)
      (actualRegularRootParticlePermutation s_le_N roots).symm
  have original := ae_fullRegularRetained_sum_eq_original_graph_sum
    two hd positive tau (s_le_N := s_le_N) ellPositive
  have shifted := preserving.quasiMeasurePreserving.ae original
  have every := ae_all_iff.mpr fun cls : NormalizedPhysicalCClass N ell parameters.Lambda parameters.Gamma =>
    ae_graph_chosen_relabel two hd positive tau (s_le_N := s_le_N) admissible roots
      (rootAmbient_apply roots) cls
  filter_upwards [original, shifted, every] with output read movedRead classRead
  intro density
  have atMoved := movedRead density
  simp only [P, rootPull_apply] at atMoved
  rw [atMoved, read]
  calc
    _ = ∑' cls : NormalizedPhysicalCClass N ell parameters.Lambda parameters.Gamma,
        representativeGraphOperator (s_le_N := s_le_N) hd positive tau
          (originalClassRelabelEquiv admissible cls).out
          (fun initial => density (fun label => initial (actualRegularRootParticlePermutation s_le_N roots label))) output :=
      tsum_congr fun cls => classRead cls density
    _ = _ := (originalClassRelabelEquiv admissible).tsum_eq (fun cls =>
      representativeGraphOperator (s_le_N := s_le_N) hd positive tau cls.out
        (fun initial => density (fun label => initial (actualRegularRootParticlePermutation s_le_N roots label))) output)

end

end Boltzmann.HardSphere.Section5ActualAE.Topological

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Boltzmann.Molecule

/-- The existing physical C-class permutation, also used by the native
all-retained class aggregate. -/
noncomputable def actualRegularPhysicalCClassRelabelEquiv
    {N ell : ℕ} {parameters : Definition57Parameters} {sigma : Equiv.Perm ℕ}
    (admissible : Definition537AmbientNormalizationPermutation N 0 sigma) :
    Equiv.Perm (NormalizedPhysicalCClass N ell parameters.Lambda parameters.Gamma) :=
  originalClassRelabelEquiv admissible

/-- The complete original created-class trace domain is unchanged when
the actual relabeled representative is replaced by its quotient choice.
Both directions use the same existing physical isomorphism. -/
theorem actualRegularPhysicalCClassRelabel_trace_iff
    {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {sigma : Equiv.Perm ℕ}
    (admissible : Definition537AmbientNormalizationPermutation N 0 sigma)
    (cls : NormalizedPhysicalCClass N ell parameters.Lambda parameters.Gamma)
    (created : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N) :
    (∃ forest, originalForestCreatedClassHasTrace
        (definition537RelabelPhysicalBase admissible cls.out.1) forest created) ↔
      ∃ forest, originalForestCreatedClassHasTrace
        (actualRegularPhysicalCClassRelabelEquiv admissible cls).out.1 forest created := by
  have same := (relabelRepresentative_class admissible cls).trans
    (Quotient.out_eq (originalClassRelabelEquiv admissible cls)).symm
  obtain ⟨iso⟩ := Quotient.exact same
  exact trace_image_iff _ _ iso created

end Boltzmann.HardSphere.Section5ActualAE.Topological

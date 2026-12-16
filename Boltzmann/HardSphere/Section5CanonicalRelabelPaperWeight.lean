module

public import Boltzmann.HardSphere.Section5CanonicalRelabelPresentation

/-!
# Complete paper weight under admissible ambient relabeling

Transport every genuine O contact at its unchanged time. Since the molecule
data are unchanged, this preserves the original order event. The established
BODY-times-ordered-contact identity then transports all three paper factors.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- Ambient particle relabeling preserves physical product volume. -/
theorem particleRelabel_measurePreserving {d N : ℕ}
    (sigma : Equiv.Perm (Definition46ParticleLabel N)) :
    MeasurePreserving
      (fun initial : Definition51FullConfiguration d N => fun label => initial (sigma label))
      volume volume := by
  convert volume_measurePreserving_piCongrLeft
    (fun _ : Definition46ParticleLabel N => PhasePoint d) sigma.symm using 1
  funext initial label
  simpa only [Equiv.symm_apply_apply] using
    (MeasurableEquiv.piCongrLeft_apply_apply sigma.symm
      (β := fun _ : Definition46ParticleLabel N => PhasePoint d)
      initial (sigma label)).symm

/-- The same original O-atom indexing after changing only ambient labels. -/
theorem canonicalRelabeledIndex {ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (sigma : Equiv.Perm ℕ) (indexing : Definition57ExactPaperOAtomIndexing M) :
    Definition57ExactPaperOAtomIndexing (canonicalRelabeledOneLayer M sigma) :=
  ⟨indexing.crosses, indexing.joinedPair_injective⟩

variable {N ell s : ℕ} (M : Definition57OneLayerMolecule ell) (sigma : Equiv.Perm ℕ)
  (admissible : Definition537AmbientNormalizationPermutation N s sigma)
  (deleted : AllODeletedCMolecule M.molecule.data)
  (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)

local notation "renamed" => canonicalRelabeledOneLayer M sigma
local notation "firstBoundary" => definition57ExactCanonicalCarrierBoundary_of_labels
  M deleted bounds M.molecule.labels.injective
local notation "secondBoundary" => canonicalRelabeledBoundary M sigma admissible deleted bounds

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)
  (indexing : Definition57ExactPaperOAtomIndexing M)

/-- One input conull set transports the complete original O order event,
with the same contact time at every original O atom. -/
theorem ae_canonicalRelabeled_orderedContact_iff :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume, ∀ tau : ℝ≥0,
      paperOrderedContactEvent M firstBoundary hd positive Lambda Gamma tau indexing
          (fun label => initial (admissible.toParticleLabelPerm label)) ↔
        paperOrderedContactEvent renamed secondBoundary hd positive Lambda Gamma tau
          (canonicalRelabeledIndex M sigma indexing) initial := by
  filter_upwards [ae_canonicalRelabeled_joinedPairTimedEvent_iff M sigma admissible deleted bounds
    hd positive Lambda Gamma] with initial events
  intro tau
  constructor
  · rintro ⟨times, ordered⟩
    have contacts (atom : Definition57LayerOAtom M) :=
      (events tau (indexing.joinedPair atom) (times.overlapTime atom)).mp
        ⟨(times.interaction atom).context, (times.interaction atom).interaction, times.actualPrecollision atom⟩
    let mapped : PaperOverlapTimeRealization renamed secondBoundary hd positive Lambda Gamma tau initial
        (canonicalRelabeledIndex M sigma indexing) := {
      interaction := fun atom => ⟨Classical.choose (contacts atom), (Classical.choose_spec (contacts atom)).1⟩
      overlapTime := times.overlapTime
      actualPrecollision := fun atom => (Classical.choose_spec (contacts atom)).2 }
    exact ⟨mapped, ordered⟩
  · rintro ⟨times, ordered⟩
    have contacts (atom : Definition57LayerOAtom M) :=
      (events tau (indexing.joinedPair atom) (times.overlapTime atom)).mpr
        ⟨(times.interaction atom).context, (times.interaction atom).interaction, times.actualPrecollision atom⟩
    let mapped : PaperOverlapTimeRealization M firstBoundary hd positive Lambda Gamma tau
        (fun label => initial (admissible.toParticleLabelPerm label)) indexing := {
      interaction := fun atom => ⟨Classical.choose (contacts atom), (Classical.choose_spec (contacts atom)).1⟩
      overlapTime := times.overlapTime
      actualPrecollision := fun atom => (Classical.choose_spec (contacts atom)).2 }
    exact ⟨mapped, ordered⟩

/-- The complete actual three-factor paper weight is covariant, including
proper and empty particle subsets and the zero off-support branch. -/
theorem ae_canonicalRelabeled_paperWeight_eq (tau : ℝ≥0) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      paperWeight M firstBoundary hd positive Lambda Gamma tau
          (fun label => initial (admissible.toParticleLabelPerm label)) indexing =
        paperWeight renamed secondBoundary hd positive Lambda Gamma tau initial
          (canonicalRelabeledIndex M sigma indexing) := by
  have firstRead := (particleRelabel_measurePreserving (d := d) admissible.toParticleLabelPerm).quasiMeasurePreserving.ae
    (ae_paperWeight_eq_body_mul_orderedContact M firstBoundary hd positive Lambda Gamma tau indexing)
  filter_upwards [firstRead,
    ae_paperWeight_eq_body_mul_orderedContact renamed secondBoundary hd positive Lambda Gamma tau
      (canonicalRelabeledIndex M sigma indexing),
    ae_canonicalRelabeled_clusterSupport_eq M sigma admissible deleted bounds hd positive Lambda Gamma,
    ae_canonicalRelabeled_orderedContact_iff M sigma admissible deleted bounds hd positive Lambda Gamma indexing]
    with initial readFirst readSecond bodies orders
  rw [readFirst, readSecond, bodies tau, propext (orders tau)]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological

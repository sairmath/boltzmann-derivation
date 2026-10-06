module

public import Boltzmann.HardSphere.Section5PaperNativeOperatorIso
public import Boltzmann.HardSphere.Section5CanonicalRelabelPaperWeight
public import Mathlib.Logic.Equiv.Fintype

/-!
# Actual native PAPER weights under molecule data isomorphism

The actual component normalization in equation (5.61) can change physical
labels, including the name of a single component's root. A finite ambient
permutation realizes the supplied data isomorphism's line-label map. The
existing actual PAPER relabeling theorem, native physical covariance, and
cross-ambient comparison then identify the two full native PAPER weights.

The auxiliary relabeling statement reaches native measure by Fubini and a
good complementary slice. The admissible root block is empty, so no root
label is incorrectly required to stay fixed. All BODY factors and the
original chronological O-contact event remain present.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal

noncomputable section

local instance paperDataIsoComplementFintype {N : ℕ} (lambda : Definition51ParticleSubset N) :
    Fintype (Definition51ComplementLabel lambda) := Subtype.fintype _

private theorem ae_nativePaper_relabel
    {d N ell : ℕ} (M : Definition57OneLayerMolecule ell) (sigma : Equiv.Perm ℕ)
    (admissible : Definition537AmbientNormalizationPermutation N 0 sigma)
    (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)
    (tau : PositiveLayerWidth) (index : Definition57ExactPaperOAtomIndexing M) :
    canonicalNativePaperWeight M deleted bounds hd positive Lambda Gamma tau index =ᵐ[volume]
      canonicalNativePaperWeight (canonicalRelabeledOneLayer M sigma) deleted
        (canonicalRelabeled_labelBounds M sigma admissible bounds) hd positive Lambda Gamma tau
        (canonicalRelabeledIndex M sigma index) := by
  let renamed := canonicalRelabeledOneLayer M sigma
  let renamedBounds := canonicalRelabeled_labelBounds M sigma admissible bounds
  let boundary := definition57ExactCanonicalCarrierBoundary_of_labels M deleted bounds M.molecule.labels.injective
  let renamedBoundary := canonicalRelabeledBoundary M sigma admissible deleted bounds
  have firstRead := (particleRelabel_measurePreserving (d := d) admissible.toParticleLabelPerm).quasiMeasurePreserving.ae
    (ae_paperWeight_eq_body_mul_orderedContact M boundary hd positive Lambda Gamma tau.1 index)
  have nativeOnAmbient :
      ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
        canonicalNativePaperWeight M deleted bounds hd positive Lambda Gamma tau index
            (canonicalPhysicalInput renamed renamedBounds initial) =
          canonicalNativePaperWeight renamed deleted renamedBounds hd positive Lambda Gamma tau
            (canonicalRelabeledIndex M sigma index)
            (canonicalPhysicalInput renamed renamedBounds initial) := by
    filter_upwards [ae_canonicalRelabeled_paperWeight_eq M sigma admissible deleted bounds hd positive Lambda Gamma index tau.1,
      firstRead,
      ae_paperWeight_eq_body_mul_orderedContact renamed renamedBoundary hd positive Lambda Gamma tau.1
        (canonicalRelabeledIndex M sigma index)] with initial relabeled originalPaper renamedPaper
    have originalNative := canonicalNativePaperWeight_readback M deleted bounds hd positive Lambda Gamma tau index
      (fun label => initial (admissible.toParticleLabelPerm label))
    have renamedNative := canonicalNativePaperWeight_readback renamed deleted renamedBounds hd positive Lambda Gamma tau
      (canonicalRelabeledIndex M sigma index) initial
    exact originalNative.trans
      (originalPaper.symm.trans (relabeled.trans (renamedPaper.trans renamedNative.symm)))
  let chart := canonicalProductCoordinates renamed renamedBounds d
  let Complement := Definition51ComplementConfiguration d
    (definition510Equation517LabeledMoleculeParticleSubset N renamed.molecule)
  haveI : SigmaFinite (volume : Measure Complement) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (PhasePoint d)) := by infer_instance
  haveI : Measure.IsOpenPosMeasure (volume : Measure Complement) := by infer_instance
  haveI : NeZero (volume : Measure Complement) := inferInstance
  haveI : SigmaFinite (volume : Measure (Configuration d M.molecule.data.incidence.lineCount)) :=
    Measure.pi.sigmaFinite _
  have pulled := ((canonicalProductCoordinates_measurePreserving renamed renamedBounds d).symm chart).quasiMeasurePreserving.ae
    nativeOnAmbient
  filter_upwards [Measure.ae_ae_of_ae_prod pulled] with native good
  obtain ⟨frozen, equal⟩ := good.exists
  have read : canonicalPhysicalInput renamed renamedBounds (chart.symm (native, frozen)) = native :=
    (canonicalProductCoordinates_fst renamed renamedBounds _).symm.trans
      (congrArg Prod.fst (chart.apply_symm_apply _))
  erw [read] at equal
  exact equal

/-- The actual full native PAPER multiplier is covariant under the supplied
molecule data isomorphism, even when the physical labels or root names
change. Both original containing sectors, complete deletions and O indices
are independently chosen; no weight covariance is a hypothesis. -/
theorem ae_canonicalNativePaperWeight_dataIso
    {d N K ell : ℕ} {first second : Definition57OneLayerMolecule ell}
    (firstDeletion : AllODeletedCMolecule first.molecule.data)
    (secondDeletion : AllODeletedCMolecule second.molecule.data)
    (firstBounds : ∀ line, first.molecule.labels line ∈ Finset.Icc 1 N)
    (secondBounds : ∀ line, second.molecule.labels line ∈ Finset.Icc 1 K)
    (iso : MoleculeDataIso first.molecule.data second.molecule.data)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)
    (tau : PositiveLayerWidth)
    (firstIndex : Definition57ExactPaperOAtomIndexing first)
    (secondIndex : Definition57ExactPaperOAtomIndexing second) :
    (fun native => canonicalNativePaperWeight first firstDeletion firstBounds hd positive Lambda Gamma tau firstIndex
      (iso.configurationEquiv d native)) =ᵐ[volume]
    canonicalNativePaperWeight second secondDeletion secondBounds hd positive Lambda Gamma tau secondIndex := by
  have firstBound (line : first.molecule.data.incidence.Line) : first.molecule.labels line ∈ Finset.Icc 1 (N + K) := by
    have bound := firstBounds line
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp bound).1, by have := (Finset.mem_Icc.mp bound).2; omega⟩
  have secondBound (line : second.molecule.data.incidence.Line) : second.molecule.labels line ∈ Finset.Icc 1 (N + K) := by
    have bound := secondBounds line
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp bound).1, by have := (Finset.mem_Icc.mp bound).2; omega⟩
  let sourceLabel : first.molecule.data.incidence.Line → Definition46ParticleLabel (N + K) :=
    fun line => ⟨first.molecule.labels line, firstBound line⟩
  let targetLabel : first.molecule.data.incidence.Line → Definition46ParticleLabel (N + K) :=
    fun line => ⟨second.molecule.labels (iso.incidenceIso.lineEquiv line), secondBound (iso.incidenceIso.lineEquiv line)⟩
  have sourceInjective : Function.Injective sourceLabel := by
    intro left right equal
    exact first.molecule.labels.injective (congrArg Subtype.val equal)
  have targetInjective : Function.Injective targetLabel := by
    intro left right equal
    exact iso.incidenceIso.lineEquiv.injective
      (second.molecule.labels.injective (congrArg Subtype.val equal))
  obtain ⟨ambient, names⟩ := Equiv.Perm.exists_extending_pair sourceLabel targetLabel sourceInjective targetInjective
  let sigma : Equiv.Perm ℕ := ambient.extendSubtype
  have admissible : Definition537AmbientNormalizationPermutation (N + K) 0 sigma := {
    fixes_root := by
      intro label member
      have bound := Finset.mem_Icc.mp member
      omega
    maps_bound := fun label member => Equiv.extendSubtype_mem ambient label member }
  let renamed := canonicalRelabeledOneLayer first sigma
  let renamedBounds := canonicalRelabeled_labelBounds first sigma admissible firstBound
  let physical : PhysicalLabeledMoleculeIso renamed.molecule second.molecule := {
    dataIso := iso
    label_map := by
      intro line
      change second.molecule.labels (iso.incidenceIso.lineEquiv line) = sigma (first.molecule.labels line)
      exact ((Equiv.extendSubtype_apply_of_mem ambient (first.molecule.labels line) (firstBound line)).trans
        (congrArg Subtype.val (names line))).symm }
  have preserving : MeasurePreserving (iso.configurationEquiv d) volume volume := by
    convert volume_measurePreserving_piCongrLeft
      (fun _ : Fin first.molecule.data.incidence.lineCount => PhasePoint d) iso.lineFinEquiv.symm using 1
    funext initial particle
    simpa only [MoleculeDataIso.configurationEquiv_apply, Equiv.symm_apply_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply iso.lineFinEquiv.symm
        (β := fun _ : Fin first.molecule.data.incidence.lineCount => PhasePoint d)
        initial (iso.lineFinEquiv particle)).symm
  filter_upwards [preserving.quasiMeasurePreserving.ae
    (ae_canonicalNativePaperWeight_ambient_eq first firstDeletion firstBounds firstBound hd positive Lambda Gamma tau firstIndex),
    preserving.quasiMeasurePreserving.ae
      (ae_nativePaper_relabel first sigma admissible firstDeletion firstBound hd positive Lambda Gamma tau firstIndex),
    ae_canonicalNativePaperWeight_physical (first := renamed) (second := second) firstDeletion secondDeletion renamedBounds secondBounds physical hd positive Lambda Gamma tau
      (canonicalRelabeledIndex first sigma firstIndex) secondIndex]
    with native original relabeled compared
  exact original.trans (relabeled.trans compared)

end

end Boltzmann.HardSphere.Section5ActualAE.Topological

module

public import Boltzmann.HardSphere.Section5ActualRegularClassMarkedExpansion
public import Boltzmann.HardSphere.Definition514NormalizedAssemblyOrbitAverage
public import Boltzmann.HardSphere.Definition514OrderPreservingIndependentRHSRealization

/-!
# The original marked anchor orbit and its actual ordered assembly

Keep the literal original anchor and marking. Its physical no-link condition
discharges original-link coverage, so the existing forward class choice and
its ordered finite assembly are genuinely marked-isomorphic. Their normalized
full nonroot orbits are reindexed by the existing orbit equivalence. Every
corresponding term is physically transported to the SAME actual anchor owner
used in the original regular class sum, with its actual transported marking.

The input and original-root readers below consume that constructed map. They
do not identify individual signed orbit terms, assert an operator or integral
identity, or assume compatibility of independently chosen root normalizers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical MeasureTheory Boltzmann.Molecule
open Definition514MarkedExactFAtRootIso

noncomputable section

private abbrev Anchor {parameters : Definition57Parameters} {ell s : ℕ}
    (cls : Definition511F parameters ell s) :=
  Definition537PhysicalRegularTailPlacementAnchor cls
    (definition537PhysicalRegularNormalizedAdmissibleTailSubset
      (definition537Definition511FParticleCount cls - s) cls le_rfl)

variable {parameters : Definition57Parameters} {ell s : ℕ}
  (cls : Definition511F parameters ell s) (anchor : Anchor cls)
  (H : {H : Finset ℕ // H ∈ anchor.representative.1.labels.labelSet.powerset})

/-- The fixed original anchor with precisely this original previous subset. -/
def actualRegularAnchorMarked : Definition514MarkedExactFAtRoot parameters ell (Finset.Icc 1 s) where
  molecule := ⟨anchor.representative.1,
    (definition57ExactIsFRepresentativeAtRoot_Icc_iff parameters ell s anchor.representative.1).mpr
      anchor.regular.1⟩
  previousLabels := H.1
  previousLabels_subset := Finset.mem_powerset.mp H.2

/-- The existing independent realization of this anchor's genuine forward
class choice. Its ordered replacement is the one used by the allocation sum. -/
def actualRegularAnchorIndependentRealization :=
  definition514Equation561IndependentRHSRealizationOf
    (definition514Equation561IndependentRHSOfClassChoice
      (definition514Equation561ForwardClassChoice (actualRegularAnchorMarked cls anchor H)))

private abbrev ordered := definition514Equation561OrderPreservingIndependentRHSRealization
  (actualRegularAnchorIndependentRealization cls anchor H)
private abbrev assembly := definition514Equation561ActualPermutationRobustReconstruction
  (ordered cls anchor H)

private theorem anchor_links_covered :
    ∀ link : (actualRegularAnchorMarked cls anchor H).molecule.1.data.incidence.Link,
      ∃ part : Option (Definition514SingleRoot (actualRegularAnchorMarked cls anchor H).molecule H.1),
        (actualRegularAnchorMarked cls anchor H).molecule.1.data.InitialLinkInternalToMoleculeComponents
          (definition514ActualComponentSet (actualRegularAnchorMarked cls anchor H).molecule H.1 part) link := by
  intro link
  have noLinks : anchor.representative.1.data.incidence.linkCount = 0 := anchor.regular.2
  have impossible : (Identity.equivFin link).val < 0 := by
    have upper : (Identity.equivFin link).val < anchor.representative.1.data.incidence.linkCount :=
      (Identity.equivFin link).isLt
    rw [noLinks] at upper
    exact upper
  omega

private def assemblyMarkedIso : Definition514MarkedExactFAtRootIso
    (assembly cls anchor H).ambient (actualRegularAnchorMarked cls anchor H) :=
  definition514MarkedIsoOfEqualClassChoiceOfInternalLinkCoverage
    (assembly cls anchor H).ambient (actualRegularAnchorMarked cls anchor H)
    (definition514Equation561ActualAssembly_forwardClassChoice_eq (ordered cls anchor H))
    (definition514Equation561ActualPermutationRobustReconstruction_links_internal (ordered cls anchor H))
    (anchor_links_covered cls anchor H)

private theorem anchor_particles :
    anchor.representative.1.data.incidence.particleLineNumber = definition537Definition511FParticleCount cls := by
  simpa only [definition510Equation517PhysicalRegularRetainedClassToDefinition511F_mk,
    definition537Definition511FParticleCount_mk] using
      congrArg definition537Definition511FParticleCount anchor.definition511_eq

private theorem anchor_normalized : Definition514QNormalizedLabelSet
    (actualRegularAnchorMarked cls anchor H) := by
  apply (definition514QNormalizedLabelSet_iff_remark513_of_Icc _).mpr
  have labels : anchor.representative.1.labels.labelSet =
      Finset.Icc 1 (definition537Definition511FParticleCount cls) :=
    physicalRetained_labels_of_normalizedTail _
      (definition537_rootIndex_le_definition511FParticleCount cls) le_rfl anchor.tailSubset_eq
  change anchor.representative.1.labels.labelSet =
    Finset.Icc 1 anchor.representative.1.data.incidence.particleLineNumber
  exact labels.trans (congrArg (Finset.Icc 1) (anchor_particles cls anchor).symm)

private theorem assembly_normalized : Definition514QNormalizedLabelSet (assembly cls anchor H).ambient :=
  definition514Equation561CanonicalRHSAssembly_ambient_isNormalized
    (definition514Equation561ForwardClassChoice (actualRegularAnchorMarked cls anchor H))
    (ordered cls anchor H)

/-- A bijection of the COMPLETE original nonroot orbits, with no assertion
that the signed value of an individual permutation is constant. -/
def actualRegularAnchorAssemblyOrbitEquiv :
    NonrootLinePermutation (assembly cls anchor H).ambient.molecule.1 ≃
      NonrootLinePermutation anchor.representative.1 :=
  (assemblyMarkedIso cls anchor H).normalizedOrbitEquiv
    (assembly_normalized cls anchor H) (anchor_normalized cls anchor H)

/-- The full/no-link guard of the reconstructed orbit is exactly the
original anchor's full branch. In particular the original nonfull zero
branch is preserved. -/
theorem actualRegularAnchorAssembly_supported_iff :
    ((assembly cls anchor H).ambient.molecule.1.data.IsFull ∧
      (assembly cls anchor H).ambient.molecule.1.data.incidence.linkCount = 0) ↔
      anchor.representative.1.data.IsFull := by
  let iso := (assemblyMarkedIso cls anchor H).moleculeIso.dataIso
  have noLinks : (assembly cls anchor H).ambient.molecule.1.data.incidence.linkCount = 0 := by
    have count : (assembly cls anchor H).ambient.molecule.1.data.incidence.linkCount =
        anchor.representative.1.data.incidence.linkCount := by
      change (assembly cls anchor H).ambient.molecule.1.data.incidence.linkCount =
        (actualRegularAnchorMarked cls anchor H).molecule.1.data.incidence.linkCount
      simpa using Fintype.card_congr iso.incidenceIso.linkEquiv
    exact count.trans anchor.regular.2
  exact ⟨fun supported => iso.isFull_iff.mpr supported.1,
    fun full => ⟨iso.isFull_iff.mp full, noLinks⟩⟩

/-- Reindexing retains the original inverse-factorial denominator. -/
theorem actualRegularAnchorAssembly_nonrootCount :
    (assembly cls anchor H).ambient.molecule.1.data.layers.nonrootLineNumber =
      definition537Definition511FParticleCount cls - s := by
  calc
    _ = anchor.representative.1.data.layers.nonrootLineNumber :=
      (assemblyMarkedIso cls anchor H).moleculeIso.dataIso.nonrootLineNumber_eq.symm
    _ = anchor.representative.1.data.incidence.particleLineNumber - s :=
      nonrootLineNumber_eq_particleLineNumber_sub_of_rootLabelSet_eq_Icc
        anchor.representative.1 s
        (definition57ExactFAtRoot_rootLabelSet_eq (actualRegularAnchorMarked cls anchor H).molecule)
    _ = _ := congrArg (fun count => count - s) (anchor_particles cls anchor)

variable (two : 2 ≤ parameters.Lambda) (full : anchor.representative.1.data.IsFull)

private abbrev orbitBase (permutation : NonrootLinePermutation anchor.representative.1) :=
  regularAnchorFullSectorClass cls le_rfl anchor full permutation
    (definition537Definition511FParticleCount cls - s) le_rfl
private abbrev orbitPair (permutation : NonrootLinePermutation anchor.representative.1) :=
  fullRegularRetainedPair (s_le_N := Nat.le_add_right s (definition537Definition511FParticleCount cls - s))
    two (orbitBase cls anchor full permutation)
private abbrev orbitSplit (permutation : NonrootLinePermutation anchor.representative.1) :=
  actualRealizedPairSplit two (orbitPair cls anchor two full permutation)
private abbrev orbitSmall (permutation : NonrootLinePermutation anchor.representative.1) :=
  fullRegularRetainedPair_regular
    (s_le_N := Nat.le_add_right s (definition537Definition511FParticleCount cls - s))
    two (orbitBase cls anchor full permutation)
private abbrev orbitRoots (permutation : NonrootLinePermutation anchor.representative.1) :=
  actualRealizedPairSplit_hasPaperRoots two (orbitPair cls anchor two full permutation)
private abbrev orbitOwner (permutation : NonrootLinePermutation anchor.representative.1) :=
  (canonicalSourceSplit (orbitSplit cls anchor two full permutation)).retainedOwnerMolecule
    (orbitSmall cls anchor two full permutation)
private abbrev anchorOrbit (permutation : NonrootLinePermutation anchor.representative.1) :=
  definition514MarkedRelabelByNonrootPermutation (actualRegularAnchorMarked cls anchor H) permutation

private def anchorOwnerPhysical (permutation : NonrootLinePermutation anchor.representative.1) :
    PhysicalLabeledMoleculeIso (anchorOrbit cls anchor H permutation).molecule.1
    (orbitOwner cls anchor two full permutation).1 :=
  (Classical.choice (regularAnchorFullSectorClass_native cls le_rfl anchor full permutation
    (definition537Definition511FParticleCount cls - s) le_rfl two).1).symm.trans
    ((canonicalSourceSplit (orbitSplit cls anchor two full permutation)).realization.retainedPhysicalIsoRetainedWithExternalRoots
        (definition510Equation526PhysicalSplit_retainedRerootStable_of_paperRoots _
          (orbitRoots cls anchor two full permutation)))

private theorem orbit_previous_subset (permutation : NonrootLinePermutation anchor.representative.1) :
    (anchorOrbit cls anchor H permutation).previousLabels ⊆
      (orbitOwner cls anchor two full permutation).1.labels.labelSet := by
  rw [(anchorOwnerPhysical cls anchor H two full permutation).labelSet_eq]
  exact (anchorOrbit cls anchor H permutation).previousLabels_subset

private abbrev actualOrbitMarked (permutation : NonrootLinePermutation anchor.representative.1) :=
  markedActualInputMolecule (orbitSplit cls anchor two full permutation)
    (orbitSmall cls anchor two full permutation) (anchorOrbit cls anchor H permutation).previousLabels
    (orbit_previous_subset cls anchor H two full permutation)

private def anchorOwnerMarkedIso (permutation : NonrootLinePermutation anchor.representative.1) :
    Definition514MarkedExactFAtRootIso (anchorOrbit cls anchor H permutation)
      (actualOrbitMarked cls anchor H two full permutation) where
  moleculeIso := (anchorOwnerPhysical cls anchor H two full permutation).toLabeledMoleculeIso
  previous_mem_map line := by
    change (orbitOwner cls anchor two full permutation).1.labels
      ((anchorOwnerPhysical cls anchor H two full permutation).dataIso.incidenceIso.lineEquiv line) ∈
        (anchorOrbit cls anchor H permutation).previousLabels ↔ _
    rw [(anchorOwnerPhysical cls anchor H two full permutation).label_map]

variable (permutation : NonrootLinePermutation (assembly cls anchor H).ambient.molecule.1)

private abbrev targetPermutation := actualRegularAnchorAssemblyOrbitEquiv cls anchor H permutation
private abbrev assemblyOrbit := definition514MarkedRelabelByNonrootPermutation
  (assembly cls anchor H).ambient permutation

/-- Each reindexed full assembly term maps to the very physical owner of
the original anchor permutation. Every physical label is preserved. -/
def actualRegularAnchorAssemblyOrbitPhysical : PhysicalLabeledMoleculeIso
    (assemblyOrbit cls anchor H permutation).molecule.1
    (actualOrbitMarked cls anchor H two full (targetPermutation cls anchor H permutation)).molecule.1 :=
  ((assemblyMarkedIso cls anchor H).normalizedOrbitTermPhysicalIso
    (assembly_normalized cls anchor H) (anchor_normalized cls anchor H) permutation).trans
    (anchorOwnerPhysical cls anchor H two full (targetPermutation cls anchor H permutation))

/-- The same constructed physical map preserves the actual previous lines;
its target uses the original anchor marking transported by that permutation. -/
def actualRegularAnchorAssemblyOrbitMarkedIso : Definition514MarkedExactFAtRootIso
    (assemblyOrbit cls anchor H permutation)
    (actualOrbitMarked cls anchor H two full (targetPermutation cls anchor H permutation)) :=
  ((assemblyMarkedIso cls anchor H).normalizedOrbitTermOrderIso
    (assembly_normalized cls anchor H) (anchor_normalized cls anchor H) permutation).markedIso.trans
    (anchorOwnerMarkedIso cls anchor H two full (targetPermutation cls anchor H permutation))

/-- This is precisely the previous-label transport used in the original
anchor-mark sum, rather than a new selection of marked components. -/
theorem actualRegularAnchorAssemblyOrbit_previous :
    (actualOrbitMarked cls anchor H two full (targetPermutation cls anchor H permutation)).previousLabels =
      (Section5ErrorMarkedPermutationAverage.marksEquiv anchor.representative.1.labels
        (anchor.representative.1.relabelByNonrootPermutation
          (targetPermutation cls anchor H permutation)).labels
        ⟨H.1, Finset.mem_powerset.mp H.2⟩).1 := rfl

/-- The marked map has the very same all-label-preserving data map as the
constructed physical map, so every component order can be read through it. -/
theorem actualRegularAnchorAssemblyOrbit_label
    (line : (assemblyOrbit cls anchor H permutation).molecule.1.data.incidence.Line) :
    (actualOrbitMarked cls anchor H two full (targetPermutation cls anchor H permutation)).molecule.1.labels
        ((actualRegularAnchorAssemblyOrbitMarkedIso cls anchor H two full permutation).moleculeIso.dataIso.incidenceIso.lineEquiv line) =
      (assemblyOrbit cls anchor H permutation).molecule.1.labels line :=
  (actualRegularAnchorAssemblyOrbitPhysical cls anchor H two full permutation).label_map line

private def assemblyOwnerOrderIso : Definition514MarkedOrderPreservingIso
    (assemblyOrbit cls anchor H permutation)
    (actualOrbitMarked cls anchor H two full (targetPermutation cls anchor H permutation)) where
  markedIso := actualRegularAnchorAssemblyOrbitMarkedIso cls anchor H two full permutation
  order_within_component first second _ less := by
    change (actualOrbitMarked cls anchor H two full (targetPermutation cls anchor H permutation)).molecule.1.labels
        ((actualRegularAnchorAssemblyOrbitPhysical cls anchor H two full permutation).dataIso.incidenceIso.lineEquiv second) <
      (actualOrbitMarked cls anchor H two full (targetPermutation cls anchor H permutation)).molecule.1.labels
        ((actualRegularAnchorAssemblyOrbitPhysical cls anchor H two full permutation).dataIso.incidenceIso.lineEquiv first)
    rw [(actualRegularAnchorAssemblyOrbitPhysical cls anchor H two full permutation).label_map,
      (actualRegularAnchorAssemblyOrbitPhysical cls anchor H two full permutation).label_map]
    exact less

/-- Pointwise readback of the original marked input on each actual anchor
owner. The coherent cumulant is transported on its literal previous labels. -/
theorem actualRegularAnchorAssemblyOrbit_input_readback
    (d : ℕ) (fA : PhasePoint d → ℝ) (cumulant : Definition514RelabelingCoherentCumulant d)
    (initial : Configuration d
      (actualOrbitMarked cls anchor H two full (targetPermutation cls anchor H permutation)).molecule.1.data.incidence.lineCount) :
    definition514MarkedEquation542Input d
        (actualOrbitMarked cls anchor H two full (targetPermutation cls anchor H permutation)) fA
        (cumulant.value (actualOrbitMarked cls anchor H two full
          (targetPermutation cls anchor H permutation)).previousLabels) initial =
      definition514MarkedEquation542Input d (assemblyOrbit cls anchor H permutation) fA
        (cumulant.value (assemblyOrbit cls anchor H permutation).previousLabels)
        ((actualRegularAnchorAssemblyOrbitMarkedIso cls anchor H two full permutation).moleculeIso.dataIso.configurationEquiv d initial) := by
  let iso := assemblyOwnerOrderIso cls anchor H two full permutation
  have law := iso.markedEquation542Input_natural d fA
    (cumulant.value (assemblyOrbit cls anchor H permutation).previousLabels) initial
  rw [← cumulant.value_eq_pullback iso] at law
  exact law

/-- The full physical marked transport reads the SAME original `[s]` root
configuration. It never evaluates a root-AE statement on a chosen slice. -/
theorem actualRegularAnchorAssemblyOrbit_root_readback
    (d : ℕ) (z : Definition514RootLabelConfiguration d (Finset.Icc 1 s)) :
    (actualRegularAnchorAssemblyOrbitMarkedIso cls anchor H two full permutation).moleculeIso.dataIso.rootConfigurationMeasurableEquiv d
        (definition514RootConfigurationOfLabels d
          (actualOrbitMarked cls anchor H two full (targetPermutation cls anchor H permutation)) z) =
      definition514RootConfigurationOfLabels d (assemblyOrbit cls anchor H permutation) z :=
  (assemblyOwnerOrderIso cls anchor H two full permutation).rootConfigurationOfLabels_natural d z

end

end Boltzmann.HardSphere.Section5ActualAE.Topological

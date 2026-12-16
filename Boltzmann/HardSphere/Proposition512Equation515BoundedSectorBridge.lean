module

public import Boltzmann.HardSphere.ExactPenroseEquation529BoundedCarrierExactNaturality
public import Boltzmann.HardSphere.Remark513Equation515NormalizedPhysicalBoundary
public import Boltzmann.HardSphere.TruncatedCorrelation

/-!
# Exact-sector bridge to normalized physical equation (5.15)

A normalized molecule has literal label set `[1, |M|_p]`, so its canonical
ambient sector is exactly `N = |M|_p`.  Physical labeled-molecule
isomorphisms preserve `|M|_p`; consequently the two endpoints used by the
recurrence-local equation-(5.15) boundary select the same sector.

This module turns an `N`-indexed family of bounded Penrose operators into the
legacy total carrier family.  An arbitrary molecule need not be bounded at
its particle-line number: its injective natural-number labels may contain
zero or large gaps.  The total family therefore uses the exact sector only
on the honest bounded branch and uses the zero operator elsewhere.  The
fallback is unreachable on every normalized exact representative, and no
covariance is claimed there.

No equality between operators constructed in different sectors is assumed
or proved.  The final section records the additional stabilization law that
would be needed to replace the exact sector by a larger common cap.  The
current `Definition48GrandCanonicalDynamics` supplies separate data in every
sector but contains no cross-`N` stabilization or locality field.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## Exact bounded sector selected by normalization -/

/-- A normalized exact regular representative, regarded as a bounded
one-layer molecule in the exact ambient sector `N = |M|_p`. -/
def definition57NormalizedExactFToExactBoundedSector
    {ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    (M : Definition57ExactF parameters ell s)
    (normalized : Remark513NormalizedLabelSet M.1) :
    Definition57BoundedOneLayerMolecule
      M.1.data.incidence.particleLineNumber ell := by
  refine ⟨definition57ExactFToOneLayerMolecule parameters ell s M, ?_⟩
  unfold Definition57LabelsInAmbientRange
  intro label labelMem
  rw [definition57ExactFToOneLayerMolecule_molecule, normalized] at labelMem
  exact labelMem

/-- The target of a physical isomorphism belongs to the source's exact
sector.  The only numerical input is preservation of the particle-line
number by the exact molecule-data isomorphism. -/
def definition57NormalizedExactFPhysicalTargetToSourceBoundedSector
    {ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    (source target : Definition57ExactF parameters ell s)
    (sourceNormalized : Remark513NormalizedLabelSet source.1)
    (iso : PhysicalLabeledMoleculeIso source.1 target.1) :
    Definition57BoundedOneLayerMolecule
      source.1.data.incidence.particleLineNumber ell := by
  have targetNormalized : Remark513NormalizedLabelSet target.1 := by
    unfold Remark513NormalizedLabelSet at sourceNormalized ⊢
    rw [iso.labelSet_eq, iso.dataIso.particleLineNumber_eq]
    exact sourceNormalized
  refine ⟨definition57ExactFToOneLayerMolecule parameters ell s target, ?_⟩
  unfold Definition57LabelsInAmbientRange
  intro label labelMem
  rw [definition57ExactFToOneLayerMolecule_molecule, targetNormalized,
    iso.dataIso.particleLineNumber_eq] at labelMem
  exact labelMem

/-- The current grand-canonical data already supplies the dynamics in the
same exact sector selected above.  This packages the alignment only; it does
not construct a Penrose operator from the sector dynamics. -/
def definition57NormalizedExactFGrandCanonicalSectorSelection
    {d ell : ℕ} {parameters48 : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters48)
    (parameters57 : Definition57Parameters) (s : ℕ)
    (M : Definition57ExactF parameters57 ell s)
    (normalized : Remark513NormalizedLabelSet M.1) :
    Σ N : ℕ, Definition48SectorDynamics d N parameters48 ×
      Definition57BoundedOneLayerMolecule N ell :=
  ⟨M.1.data.incidence.particleLineNumber,
    data.sector M.1.data.incidence.particleLineNumber,
    definition57NormalizedExactFToExactBoundedSector
      parameters57 s M normalized⟩

/-! ## An N-indexed family and its total exact-sector extension -/

/-- One bounded carrier-exact Penrose family for every ambient particle
number.  There is deliberately no relation between different indices. -/
abbrev Definition57NIndexedBoundedCarrierExactPenroseFamily
    (d ell : ℕ) :=
  ∀ N : ℕ, Definition57BoundedCarrierExactPenroseFamily d N ell

/-- Extend an `N`-indexed bounded family to the legacy total molecule
carrier.  The selected index is exactly the molecule particle-line number.
Outside the honest bounded branch the result is zero. -/
noncomputable def definition57NIndexedBoundedPenroseExactSectorExtension
    {d ell : ℕ}
    (sectorPenrose :
      Definition57NIndexedBoundedCarrierExactPenroseFamily d ell) :
    Definition57CarrierExactPenroseFamily d ell := by
  classical
  intro M
  let N := M.molecule.data.incidence.particleLineNumber
  exact if bounded : Definition57LabelsInAmbientRange N M then
    sectorPenrose N ⟨M, bounded⟩
  else
    0

/-- On an honestly bounded molecule, the total extension is definitionally
the operator from its exact particle-number sector. -/
theorem definition57NIndexedBoundedPenroseExactSectorExtension_of_bounded
    {d ell : ℕ}
    (sectorPenrose :
      Definition57NIndexedBoundedCarrierExactPenroseFamily d ell)
    (M : Definition57OneLayerMolecule ell)
    (bounded : Definition57LabelsInAmbientRange
      M.molecule.data.incidence.particleLineNumber M) :
    definition57NIndexedBoundedPenroseExactSectorExtension sectorPenrose M =
      sectorPenrose M.molecule.data.incidence.particleLineNumber
        ⟨M, bounded⟩ := by
  classical
  unfold definition57NIndexedBoundedPenroseExactSectorExtension
  rw [dite_eq_left bounded]

/-- On a normalized exact representative, the fallback branch of the total
extension is unreachable. -/
theorem
    definition57NIndexedBoundedPenroseExactSectorExtension_normalizedExactF
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    (sectorPenrose :
      Definition57NIndexedBoundedCarrierExactPenroseFamily d ell)
    (M : Definition57ExactF parameters ell s)
    (normalized : Remark513NormalizedLabelSet M.1) :
    definition57NIndexedBoundedPenroseExactSectorExtension sectorPenrose
        (definition57ExactFToOneLayerMolecule parameters ell s M) =
      sectorPenrose M.1.data.incidence.particleLineNumber
        (definition57NormalizedExactFToExactBoundedSector
          parameters s M normalized) := by
  apply definition57NIndexedBoundedPenroseExactSectorExtension_of_bounded

/-! ## Sectorwise covariance implies the minimal recurrence boundary -/

/-- Fixed-sector equation (5.15) for every `N` implies the minimal normalized
physical covariance used by the recurrence.  A physical isomorphism makes
the two exact-sector indices equal, so no cross-`N` equality is used. -/
theorem definition57ExactFNormalizedPhysicalEquation515_of_exactSectorFamily
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    (sectorPenrose :
      Definition57NIndexedBoundedCarrierExactPenroseFamily d ell)
    (equation515N : ∀ N : ℕ,
      Definition57BoundedEquation515CarrierExact d N ell
        (sectorPenrose N)) :
    Definition57ExactFNormalizedPhysicalEquation515 parameters s
      (definition57NIndexedBoundedPenroseExactSectorExtension
        sectorPenrose) := by
  intro source target sourceNormalized iso
  have targetNormalized : Remark513NormalizedLabelSet target.1 := by
    unfold Remark513NormalizedLabelSet at sourceNormalized ⊢
    rw [iso.labelSet_eq, iso.dataIso.particleLineNumber_eq]
    exact sourceNormalized
  let sourceM :=
    definition57ExactFToOneLayerMolecule parameters ell s source
  let targetM :=
    definition57ExactFToOneLayerMolecule parameters ell s target
  change Remark513NormalizedLabelSet sourceM.molecule at sourceNormalized
  change Remark513NormalizedLabelSet targetM.molecule at targetNormalized
  change PhysicalLabeledMoleculeIso sourceM.molecule targetM.molecule at iso
  let N := sourceM.molecule.data.incidence.particleLineNumber
  have sourceBounded : Definition57LabelsInAmbientRange N sourceM := by
    unfold Definition57LabelsInAmbientRange
    intro label labelMem
    rw [sourceNormalized] at labelMem
    exact labelMem
  have targetBounded : Definition57LabelsInAmbientRange N targetM := by
    unfold Definition57LabelsInAmbientRange
    intro label labelMem
    rw [targetNormalized, iso.dataIso.particleLineNumber_eq] at labelMem
    exact labelMem
  let sourceN : Definition57BoundedOneLayerMolecule N ell :=
    ⟨sourceM, sourceBounded⟩
  let targetN : Definition57BoundedOneLayerMolecule N ell :=
    ⟨targetM, targetBounded⟩
  have covariance := equation515N N sourceN targetN
    (PhysicalLabeledMoleculeIso.toDefinition57OrderPreservingNonrootRelabeling
      iso)
  unfold definition57NIndexedBoundedPenroseExactSectorExtension
  rw [show targetM.molecule.data.incidence.particleLineNumber = N from
    iso.dataIso.particleLineNumber_eq]
  rw [dite_eq_left targetBounded, dite_eq_left sourceBounded]
  exact covariance

/-! ## Direct bridge from N-indexed equation-(5.29) presentations -/

/-- An equation-(5.29) bounded presentation in every particle-number
sector.  No relation between presentations at different indices is stored. -/
abbrev Definition510Equation529NIndexedBoundedCarrierExactPresentation
    (d ell : ℕ) :=
  ∀ N : ℕ,
    Definition510Equation529BoundedCarrierExactPresentation d N ell

/-- The `N`-indexed artificial Penrose family assembled pointwise from
equation (5.29). -/
def definition510Equation529NIndexedBoundedArtificialPenroseFamily
    {d ell : ℕ}
    (presentation :
      Definition510Equation529NIndexedBoundedCarrierExactPresentation
        d ell) :
    Definition57NIndexedBoundedCarrierExactPenroseFamily d ell :=
  fun N ↦ (presentation N).artificialPenroseOperator

/-- Pointwise equation-(5.29) component naturality in every exact sector is
sufficient for the minimal normalized physical equation-(5.15) boundary.
No assembled covariance is supplied as a premise. -/
theorem
    definition57ExactFNormalizedPhysicalEquation515_of_equation529ExactSectors
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    (presentation :
      Definition510Equation529NIndexedBoundedCarrierExactPresentation
        d ell)
    (natural : ∀ N : ℕ,
      Definition510Equation529BoundedCarrierExactComponentNaturality
        (presentation N)) :
    Definition57ExactFNormalizedPhysicalEquation515 parameters s
      (definition57NIndexedBoundedPenroseExactSectorExtension
        (definition510Equation529NIndexedBoundedArtificialPenroseFamily
          presentation)) :=
  definition57ExactFNormalizedPhysicalEquation515_of_exactSectorFamily
    parameters s
    (definition510Equation529NIndexedBoundedArtificialPenroseFamily
      presentation)
    (fun N ↦
      Definition510Equation529BoundedCarrierExactComponentNaturality.artificialPenroseOperator_equation515
        (natural N))

/-! ## The extra law needed to change the ambient cap -/

/-- Regard an `n`-bounded molecule as `N`-bounded when `n ≤ N`. -/
def definition57BoundedOneLayerMolecule_monotone
    {n N ell : ℕ} (h : n ≤ N)
    (M : Definition57BoundedOneLayerMolecule n ell) :
    Definition57BoundedOneLayerMolecule N ell := by
  refine ⟨M.1, ?_⟩
  unfold Definition57LabelsInAmbientRange
  intro label labelMem
  have oldBounds := M.2 labelMem
  exact Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp oldBounds).1,
      (Finset.mem_Icc.mp oldBounds).2.trans h⟩

/-- Exact missing hypothesis for independence of a larger ambient cap:
lifting the same bounded molecule from sector `n` to sector `N` does not
change its normalized-carrier Penrose operator.

This locality law does not follow from the current grand-canonical dynamics,
whose sectors are independent data. -/
def Definition57NIndexedBoundedCarrierExactPenroseSectorStability
    {d ell : ℕ}
    (sectorPenrose :
      Definition57NIndexedBoundedCarrierExactPenroseFamily d ell) : Prop :=
  ∀ {n N : ℕ} (h : n ≤ N)
    (M : Definition57BoundedOneLayerMolecule n ell),
    sectorPenrose N (definition57BoundedOneLayerMolecule_monotone h M) =
      sectorPenrose n M

/-- With sector stability, the exact-sector extension agrees with the
operator obtained from any larger cap.  Without this premise there is no
such conclusion from an arbitrary `N`-indexed family. -/
theorem
    definition57NIndexedBoundedPenroseExactSectorExtension_eq_largerSector
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    (sectorPenrose :
      Definition57NIndexedBoundedCarrierExactPenroseFamily d ell)
    (stable :
      Definition57NIndexedBoundedCarrierExactPenroseSectorStability
        sectorPenrose)
    (M : Definition57ExactF parameters ell s)
    (normalized : Remark513NormalizedLabelSet M.1)
    {N : ℕ} (h : M.1.data.incidence.particleLineNumber ≤ N) :
    definition57NIndexedBoundedPenroseExactSectorExtension sectorPenrose
        (definition57ExactFToOneLayerMolecule parameters ell s M) =
      sectorPenrose N
        (definition57BoundedOneLayerMolecule_monotone h
          (definition57NormalizedExactFToExactBoundedSector
            parameters s M normalized)) := by
  rw [definition57NIndexedBoundedPenroseExactSectorExtension_normalizedExactF
    parameters s sectorPenrose M normalized]
  exact (stable h
    (definition57NormalizedExactFToExactBoundedSector
      parameters s M normalized)).symm

end

end Boltzmann.HardSphere

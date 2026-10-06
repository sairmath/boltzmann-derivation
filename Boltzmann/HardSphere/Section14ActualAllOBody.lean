module

public import Boltzmann.HardSphere.Section14ActualAtomFreeBody

/-!
# Actual BODY on the all-O physical source

When the original molecule contains only O-atoms, every surviving
deleted-cluster adjacency is serial on one original physical line.
Each genuine reconstructed C-cluster therefore has no atoms and at
most one line. Its actual partial dynamics produces its BODY event by
the established atom-free result, on the original physical-input
conull set.

This proves the BODY factor used in the all-O signed source. The
ordered O-contact and allowed-pair factors remain separate original
physical factors.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section14ActualAllOBody

open Classical MeasureTheory Boltzmann.Molecule
open Section14ActualAtomFreeBody Section5ActualAE
open scoped NNReal

noncomputable section

private theorem sameDeletedCluster_line_eq
    {raw : RawIncidence}
    (noC : ∀ atom : raw.Atom, raw.atomKind atom ≠ .C)
    {first second : raw.Edge} (same : raw.SameDeletedCluster first second) :
    raw.lineOfEdge first = raw.lineOfEdge second := by
  induction same with
  | rel first second adjacent =>
      rcases adjacent with collision | serial
      · obtain ⟨atom, _, _, kind, _, _⟩ := collision
        exact (noC atom kind).elim
      · exact raw.lineOfEdge_eq_of_oSerialAdjacent serial
  | refl edge => rfl
  | symm first second _ ih => exact ih.symm
  | trans first second third _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem clusterOfLine_injective
    (M : LabeledMolecule)
    (noC : ∀ atom : M.data.incidence.Atom, M.data.incidence.atomKind atom ≠ .C) :
    Function.Injective (definition57ExactClusterOfLine M) := by
  intro first second same
  have connected := (M.data.incidence.deletedClusterOfEdge_eq_iff
    (M.wellFormed.lineEndWellFormed.bottomEndOf first).1
    (M.wellFormed.lineEndWellFormed.bottomEndOf second).1).mp same
  have owners := sameDeletedCluster_line_eq noC connected
  simpa only [M.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf] using owners

/-- Every actual reconstructed C-cluster in the original all-O
molecule has its genuine BODY event, on a common physical-input
conull set. No particle-count hypothesis on the original is needed. -/
theorem ae_actualAllO_clusterSupportIndicator
    {N ell d : ℕ} (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (noC : ∀ atom : M.molecule.data.incidence.Atom,
      M.molecule.data.incidence.atomKind atom ≠ .C)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : PositiveLayerWidth) :
    Section5ActualAE.Topological.clusterSupportIndicator M boundary hd positive Lambda Gamma tau.1 =ᵐ[volume]
      fun _ => 1 := by
  have each (cluster : Definition57ExactCluster M.molecule) :
      ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
        actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1
          (boundary.clusters.molecule cluster) initial := by
    let localM := boundary.clusters.molecule cluster
    let realizes := boundary.clusters.realizes cluster
    letI : IsEmpty localM.data.incidence.Atom := ⟨fun atom => by
      let source := (realizes.cAtomEquiv ⟨atom, localM.isCMolecule atom⟩).1
      exact noC source.1 source.2⟩
    letI : Subsingleton localM.data.incidence.Line := ⟨fun first second => by
      apply realizes.lineEquiv.injective
      apply Subtype.ext
      apply clusterOfLine_injective M.molecule noC
      exact (realizes.lineEquiv first).property.trans (realizes.lineEquiv second).property.symm⟩
    exact (ae_actualMoleculeEvent_atomFree localM hd positive Lambda Gamma tau).mono
      (fun _ event => actualTopologicalMoleculeEvent_of_footnoteEvent hd positive event)
  filter_upwards [ae_all_iff.mpr each] with initial events
  unfold Section5ActualAE.Topological.clusterSupportIndicator
  exact Finset.prod_eq_one (fun cluster _ => ite_eq_left (events cluster))

end
end Boltzmann.HardSphere.Section14ActualAllOBody

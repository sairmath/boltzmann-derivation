module

public import Boltzmann.HardSphere.ExactPenroseEquation510ClusterReconstructionData

/-!
# The canonical reconstructed cluster molecule

Second stage of the per-molecule equation-(5.10) carrier boundary
inhabitants.  The canonical cluster reconstruction carrier assembles into
a one-layer C-molecule over the ambient particle number: the layer bounds
transport unchanged through the all-O deletion and the canonical
restriction, and the physical labels of the molecule's lines — carried
through the deletion line equivalence and the restriction naming — supply
the particle set and its label equivalence.

Two per-molecule label hypotheses are consumed and stay explicit: the
molecule's line labels lie in the one-based ambient range, and they are
injective.  Both express that the molecule's particle lines name distinct
ambient particles, exactly the ambient-embedding half of the open carrier
boundary; everything else in this file is proved.
-/

@[expose] public section

namespace Boltzmann.Molecule

/-- Layer bounds are unchanged by a complete O-deletion sequence. -/
theorem AllODeletion.bounds_eq {source target : MoleculeData}
    (deletion : AllODeletion source target) :
    source.layers.bounds = target.layers.bounds := by
  induction deletion with
  | done _ _ _ => rfl
  | step first _ ih => exact first.bounds_eq.trans ih

end Boltzmann.Molecule

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction

noncomputable section

variable {N ell : ℕ} (M : Definition57OneLayerMolecule ell)
  (globalDeletion : AllODeletedCMolecule M.molecule.data)
  (cluster : Definition57ExactCluster M.molecule)

/-- The molecule line selected by a line of the reconstructed cluster
carrier, through the restriction naming and the deletion line
equivalence. -/
def definition57ExactClusterSourceLine
    (line : (definition57ExactClusterReconstructionData
      M globalDeletion cluster).incidence.Line) :
    M.molecule.data.incidence.Line :=
  globalDeletion.deletion.lineEquiv.symm
    ((componentRestrictionLineNaming globalDeletion.target
      globalDeletion.wellFormed
      {definition57ExactClusterTargetComponent M globalDeletion
        cluster}).symm line).1

/-- The source-line selection is injective. -/
theorem definition57ExactClusterSourceLine_injective :
    Function.Injective
      (definition57ExactClusterSourceLine M globalDeletion cluster) := by
  intro first second h
  have hsub := Subtype.ext
    (globalDeletion.deletion.lineEquiv.symm.injective h)
  exact (componentRestrictionLineNaming globalDeletion.target
    globalDeletion.wellFormed
    {definition57ExactClusterTargetComponent M globalDeletion
      cluster}).symm.injective hsub

/-- The canonical reconstructed cluster molecule over the ambient particle
number, from the two explicit ambient-label hypotheses. -/
def definition57ExactClusterReconstructionMolecule
    (labelBounds : ∀ line : M.molecule.data.incidence.Line,
      M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : Function.Injective M.molecule.labels) :
    Definition53OneLayerCMolecule N ell where
  data := definition57ExactClusterReconstructionData M globalDeletion cluster
  wellFormed :=
    definition57ExactClusterReconstructionData_wellFormed
      M globalDeletion cluster
  isCMolecule :=
    definition57ExactClusterReconstructionData_isCMolecule
      M globalDeletion cluster
  layer_positive := M.layer_positive
  lowestLayer_eq := by
    show (componentRestrictionData globalDeletion.target
      globalDeletion.wellFormed
      {definition57ExactClusterTargetComponent M globalDeletion
        cluster}).layers.bounds.ellLo = ell
    rw [show (componentRestrictionData globalDeletion.target
        globalDeletion.wellFormed
        {definition57ExactClusterTargetComponent M globalDeletion
          cluster}).layers.bounds = globalDeletion.target.layers.bounds
      from rfl]
    rw [← globalDeletion.deletion.bounds_eq]
    exact M.lowestLayer_eq
  highestLayer_eq := by
    show (componentRestrictionData globalDeletion.target
      globalDeletion.wellFormed
      {definition57ExactClusterTargetComponent M globalDeletion
        cluster}).layers.bounds.ellHi = ell
    rw [show (componentRestrictionData globalDeletion.target
        globalDeletion.wellFormed
        {definition57ExactClusterTargetComponent M globalDeletion
          cluster}).layers.bounds = globalDeletion.target.layers.bounds
      from rfl]
    rw [← globalDeletion.deletion.bounds_eq]
    exact M.highestLayer_eq
  particleSet := Finset.image
    (fun line => ⟨M.molecule.labels
        (definition57ExactClusterSourceLine M globalDeletion cluster line),
      labelBounds _⟩)
    Finset.univ
  lineLabelEquiv := Equiv.ofBijective
    (fun line => ⟨⟨M.molecule.labels
        (definition57ExactClusterSourceLine M globalDeletion cluster line),
      labelBounds _⟩,
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
    (by
      constructor
      · intro first second h
        have hlabel : M.molecule.labels
            (definition57ExactClusterSourceLine
              M globalDeletion cluster first) =
          M.molecule.labels
            (definition57ExactClusterSourceLine
              M globalDeletion cluster second) := by
          have hval := congrArg Subtype.val (congrArg Subtype.val h)
          dsimp only at hval
          exact hval
        exact definition57ExactClusterSourceLine_injective
          M globalDeletion cluster (labelInjective hlabel)
      · rintro ⟨⟨label, hlabel⟩, hmem⟩
        rcases Finset.mem_image.mp hmem with ⟨line, -, hline⟩
        exact ⟨line, Subtype.ext hline⟩)

end

end Boltzmann.HardSphere

module

public import Boltzmann.Estimates.Prop1217CompletedLayerComponentCap
public import Boltzmann.Molecule.Cutting.RefinedLayers

/-!
# The actual owned dense pair layer lies in the completed original range

A nonempty family supplied by the actual refinement retains an endpoint
in the selected thin band. Its physical layer is therefore at or below the
same original cutoff. The existing completed-layer theorem then supplies
the original Gamma cap, including the actual native Choice3 rank. The
zero-bad branch needs no dense layer and is handled separately.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- Nonempty actual owned pair data supply chosen-layer membership and
the original completed Gamma cap; neither is a new success input. -/
theorem q1217_owned_dense_pair_layer_completed_cap
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (one : AtomLayer M.data.layers.bounds) (trace : ODeletionPrefix M.data N.data)
    (completed : trace.IsCompletedOriginalLayerRefinement rfl
      (Finset.univ.filter (fun l : AtomLayer M.data.layers.bounds => l.val ≤ one.val)).toList)
    (R : N.data.layers.Refinement) (lower upper : ThinLayer N.data.layers.bounds)
    (cutoff : upper.layer = AtomLayer.cast trace.bounds_eq one)
    (layer : AtomLayer N.data.layers.bounds)
    (family : Finset (N.data.incidence.Atom × N.data.incidence.Atom))
    (nonempty : family.Nonempty)
    (owned : ∀ pr ∈ family, pr.1 ∈ R.atomsThinIcc lower upper)
    (onLayer : ∀ pr ∈ family, N.data.layers.atomLayer pr.1 = layer) :
    let chosen := Finset.univ.filter (fun l : AtomLayer M.data.layers.bounds => l.val ≤ one.val)
    AtomLayer.cast trace.bounds_eq.symm layer ∈ chosen ∧
      ∀ component : N.data.incidence.BondComponent (N.data.layers.atomsAt layer),
        let A := N.data.incidence.componentOfClass (N.data.layers.atomsAt layer) component
        let F := generalCutOutputData N.data N.wellFormed A true
        N.data.incidence.recollisionNumber N.wellFormed.bondOrientation A ≤
          (parameters.recollisionCap : ℤ) ∧
        (F.incidence.bondCount : ℤ) - ((Finset.univ : Finset F.incidence.Atom).card : ℤ) + 1 ≤
          (parameters.recollisionCap : ℤ) := by
  intro chosen
  obtain ⟨pr, inFamily⟩ := nonempty
  have high := ((R.mem_atomsThinIcc lower upper pr.1).mp (owned pr inFamily)).2.2
  change (N.data.layers.atomLayer pr.1).val < upper.layer.val ∨
    (N.data.layers.atomLayer pr.1).val = upper.layer.val ∧ R.index pr.1 ≤ upper.index at high
  rw [onLayer pr inFamily, cutoff] at high
  have present : AtomLayer.cast trace.bounds_eq.symm layer ∈ chosen := by
    simp only [chosen, Finset.mem_filter, Finset.mem_univ, true_and, AtomLayer.val_cast]
    simp only [AtomLayer.val_cast] at high
    omega
  have castBack : AtomLayer.cast trace.bounds_eq
      (AtomLayer.cast trace.bounds_eq.symm layer) = layer := by
    apply Subtype.ext
    simp only [AtomLayer.val_cast]
  refine ⟨present, ?_⟩
  have caps := q1217_completed_original_layer_component_cap M N member chosen trace completed
    (AtomLayer.cast trace.bounds_eq.symm layer) present
  dsimp only at caps
  rw [castBack] at caps
  exact caps

end Boltzmann.HardSphere

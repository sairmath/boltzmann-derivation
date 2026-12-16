module

public import Boltzmann.Estimates.Prop1217CompletedLayerComponentCap
public import Boltzmann.Molecule.InitialGainRepresentative

/-!
# The completed original layer cap for an initial-gain source

The original source retains the exact physical ClauseA cluster caps and
ClauseC auxiliary forests. Its decorated bottom support need not satisfy
the old undecorated ClauseD. Read only the two actual source clauses used
by the completed-layer theorem and produce its SAME native component cap.

The local temporal-to-raw component proof is the necessary private closure
of the fixed completed-layer cap module. The completed-prefix theorem and
native component rank comparison remain the existing public theorems.
The result is the input needed by the uniform original Choice3 consumer;
it does not assert a final charge, factor or whole physical-Q bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

private theorem temporal_cap_to_raw_layer_component
    (data : MoleculeData) (wf : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (Gamma : ℤ)
    (cap : ∀ component : (data.layerCutMoleculeData wf layer).incidence.MoleculeComponent,
      (data.layerCutMoleculeData wf layer).incidence.moleculeComponentRecollisionNumber
        (data.layerCutMoleculeData_wellFormed wf layer).bondOrientation component ≤ Gamma)
    (c : data.incidence.BondComponent (data.layers.atomsAt layer)) :
    data.incidence.recollisionNumber wf.bondOrientation
      (data.incidence.componentOfClass (data.layers.atomsAt layer) c) ≤ Gamma := by
  let M := data.incidence
  let S := data.layers.atomsAt layer
  let cut := data.layerCutMoleculeData wf layer
  let cutWF := data.layerCutMoleculeData_wellFormed wf layer
  let sole := data.layerCutSoleLayer layer
  let localAtoms := cut.layers.atomsAt sole
  let names := data.layerCutAtomEquivIdentity layer
  let anchor : M.AtomIn S := Quotient.out c
  let B := cut.incidence.def128CompOf localAtoms (names anchor)
  let index : cut.incidence.Atom → ℕ := fun b => if b ∈ B then 0 else 1
  have selected : (Finset.univ.filter fun b => index b = 0) = B := by
    ext b
    simp [index]
  have fiber : ActualLayerThinFiberTransport.namedThinFiber data wf layer index 0 =
      M.componentOfClass S c := by
    unfold ActualLayerThinFiberTransport.namedThinFiber
    rw [selected]
    ext x
    constructor
    · intro member
      obtain ⟨b, inB, same⟩ := Finset.mem_image.mp member
      let original : M.AtomIn S := names.symm b
      obtain ⟨_, _, nativePath⟩ :=
        (cut.incidence.def128_mem_compOf localAtoms (names anchor) b).mp inB
      have sourcePath : M.SameBondComponentWithin S original anchor := by
        apply (data.layerCutSameBondComponentWithin_iff wf layer original anchor).mp
        change cut.incidence.SameBondComponentWithin localAtoms
          ⟨names (names.symm b), _⟩ ⟨names anchor, _⟩
        simpa only [Equiv.apply_symm_apply] using nativePath
      rw [← same]
      apply (M.mem_componentOfClass S c _).mpr
      exact ⟨original.property,
        ((M.bondComponentMk_eq_iff S original anchor).mpr sourcePath).trans (Quotient.out_eq c)⟩
    · intro member
      obtain ⟨inS, owner⟩ := (M.mem_componentOfClass S c x).mp member
      let original : M.AtomIn S := ⟨x, inS⟩
      have sourcePath : M.SameBondComponentWithin S original anchor :=
        (M.bondComponentMk_eq_iff S original anchor).mp (owner.trans (Quotient.out_eq c).symm)
      have nativePath := (data.layerCutSameBondComponentWithin_iff wf layer original anchor).mpr sourcePath
      have inB : names original ∈ B := by
        apply (cut.incidence.def128_mem_compOf localAtoms (names anchor) (names original)).mpr
        exact ⟨(data.layerCutLayerAtomEquiv wf layer original).property,
          (data.layerCutLayerAtomEquiv wf layer anchor).property, nativePath⟩
      exact Finset.mem_image.mpr ⟨names original, inB,
        congrArg Subtype.val (names.symm_apply_apply original)⟩
  have allLocal : localAtoms = Finset.univ := by
    exact data.layerCutLayerData_atomsAt_soleLayer wf layer _
  have Bwhole : B = cut.incidence.def128CompOf Finset.univ (names anchor) := by
    dsimp only [B]
    rw [allLocal]
  have rank := ActualLayerThinFiberTransport.layerCutThinFiber_recollisionNumber_eq
    data wf layer index 0
  rw [fiber, selected, Bwhole, cutWF.def128CompOf_univ_eq_moleculeComponentAtoms] at rank
  exact rank.trans_le (cap _)

/-- The actual decorated source produces both completed-layer component
caps from its original ClauseA and ClauseC, without old ClauseD or a
target component-cap hypothesis. All layer and component names are those
of the SAME original prefix. -/
theorem q1217_initialGain_completed_original_layer_component_cap
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
    (chosen : Finset (AtomLayer M.data.layers.bounds)) (trace : ODeletionPrefix M.data N.data)
    (completed : trace.IsCompletedOriginalLayerRefinement rfl chosen.toList)
    (layer : AtomLayer M.data.layers.bounds) (present : layer ∈ chosen)
    (component : N.data.incidence.BondComponent
      (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))) :
    let A := N.data.incidence.componentOfClass
      (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)) component
    let F := generalCutOutputData N.data N.wellFormed A true
    N.data.incidence.recollisionNumber N.wellFormed.bondOrientation A ≤
        (parameters.recollisionCap : ℤ) ∧
      (F.incidence.bondCount : ℤ) - ((Finset.univ : Finset F.incidence.Atom).card : ℤ) + 1 ≤
        (parameters.recollisionCap : ℤ) := by
  intro A F
  have temporalCap := actualCompletedOriginalLayers_componentRecollision_le M N trace chosen.toList
    completed chosen.nodup_toList (fun ell _ => member.2.2.2.2.2.1.1 ell)
    (parameters.recollisionCap : ℤ) (Int.natCast_nonneg _)
    (fun ell _ cluster => ((member.2.2.2.1 ell).2.2 cluster).2)
  have rawCap := temporal_cap_to_raw_layer_component N.data N.wellFormed
    (AtomLayer.cast trace.bounds_eq layer) (parameters.recollisionCap : ℤ)
    (temporalCap layer (by simpa using present)) component
  exact ⟨rawCap, (q1217_original_component_native_rank_le N.data N.wellFormed
    (AtomLayer.cast trace.bounds_eq layer) component).trans rawCap⟩

end Boltzmann.HardSphere

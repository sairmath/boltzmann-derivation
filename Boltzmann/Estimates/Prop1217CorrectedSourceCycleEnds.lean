module

public import Boltzmann.Estimates.Prop1217ActualThinBandCycleEnds
public import Boltzmann.Molecule.ActualODeletionPrefix
public import Boltzmann.Molecule.ActualOffLayerAuxiliary
public import Boltzmann.Molecule.InitialGainRepresentative

/-!
# The corrected source produces the actual cycle endpoint input

The author correction changes only bottom support in Definition 3.20.
Its unchanged exact layer forest clause passes through every actual
O-deletion in the given prefix: at the deletion layer an edge is erased,
and at every other layer the exact graph is isomorphic. The existing
thin-band output then supplies CycleEnds for the actual Lemma 12.6 use.
Neither target forests nor target cycle endpoints are new premises.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- Exact source layer forests survive the given finite actual prefix,
including prefixes which still have O-atoms at their endpoint. -/
theorem q1217_actual_prefix_exact_layer_forests
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    (forest : ∀ layer, source.ExactLayerClusterGraphIsForest trace.source_wellFormed layer) :
    ∀ layer, target.ExactLayerClusterGraphIsForest trace.target_wellFormed layer := by
  induction trace with
  | done data wf => exact forest
  | @step source middle target first rest ih =>
      apply ih
      intro layer
      let oldLayer := AtomLayer.cast first.bounds_eq.symm layer
      have roundtrip : AtomLayer.cast first.bounds_eq oldLayer = layer := by
        apply Subtype.ext
        simp only [oldLayer, AtomLayer.val_cast]
      have old : source.ExactLayerClusterGraphIsForest first.sourceWellFormed oldLayer :=
        forest oldLayer
      have next : middle.ExactLayerClusterGraphIsForest first.targetWellFormed
          (AtomLayer.cast first.bounds_eq oldLayer) := by
        by_cases same : source.layers.atomLayer first.site.atom = oldLayer
        · exact first.exactLayerClusterGraphIsForest_target oldLayer same old
        · exact (first.exactLayerClusterGraphIsForest_iff_of_site_ne oldLayer same).mp old
      simpa only [roundtrip] using next

/-- Corrected Definition 3.20 membership, the given actual prefix and its
actual thin parent order produce CycleEnds on the SAME free output. The
gain set is not altered and no scalar is paid here. -/
theorem q1217_corrected_source_actual_thin_band_cycle_ends
    (parameters : MoleculeData.Definition320Parameters) (source : InitialGainMolecule)
    (member : source.ExactIsFRepresentative parameters)
    {target : MoleculeData} (trace : ODeletionPrefix source.molecule.data target)
    (R : target.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, target.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer target.layers.bounds) :
    let free := generalCutOutputData target trace.target_wellFormed
      (R.atomsThinIcc lower upper) true
    free.incidence.CycleEndsAreCAtoms free.layers := by
  obtain ⟨_, _, _, _, _, clauseC, _⟩ := member
  exact q1217_actual_thin_band_cycle_ends target trace.target_wellFormed
    (q1217_actual_prefix_exact_layer_forests trace clauseC.1) R empty ordered lower upper

end Boltzmann.HardSphere

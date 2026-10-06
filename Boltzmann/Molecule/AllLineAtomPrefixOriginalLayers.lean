module

public import Boltzmann.Molecule.AllLineAtomPrefixParentAcyclic
public import Boltzmann.Molecule.AllLineAtomPrefixTraversalCoverage
public import Boltzmann.Molecule.Layering

/-!
# Actual all-line prefix layers with the FULL ORIGINAL bounds

Locked source: arXiv:2408.07818v3, Definitions 3.1(1a),(2),(5c),
3.3 and 3.5--3.6, printed pages 25--27, and Definition 8.1(3),
printed pages 67--68. The actual all-line raw atom prefix admits a
conservative layer assignment on the FULL ORIGINAL layer interval.
Every original line retains its literal original start and finish layer,
including the original root sentinel. Each named retained atom reads
the layer of its actual inverse-named original atom.

Both layer well-formedness fields follow from the original layer data:
actual target Parent reflects to original Parent, and actual retained
atom-on-line incidence is equivalent to original incidence. No target
layer condition, descendant closure or complete source well-formedness
is supplied. The empty selected set and all original synthetic-empty
lines remain present. No lifespan ordering is imposed on atom-free lines.

These are ORIGINAL-BOUNDS data, not a shortened prefix layer convention.
This does not assign initial links or identify Footnote 6's terminal
bands, a prefix reduction, history oracle or prescribed dynamics.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

/-- Keep the complete original bounds and all original line lifespans;
retained atom layers are read through the actual inverse finite naming. -/
def allLineAtomPrefixOriginalBoundsLayerData (data : MoleculeData)
    (selected : AtomSubmolecule data) :
    LayerData (data.allLineAtomPrefixRawIncidence selected) where
  bounds := data.layers.bounds
  atomLayer atom := data.layers.atomLayer
    ((data.allLineAtomPrefixAtomEquivIdentity selected).symm atom).1
  startLayer := data.layers.startLayer
  finishLayer := data.layers.finishLayer

/-- Bounds and both entire line-layer functions remain literally original,
with the same line identities and the same root-sentinel value. -/
theorem allLineAtomPrefixOriginalBoundsLayerData_readers
    (data : MoleculeData) (selected : AtomSubmolecule data) :
    (data.allLineAtomPrefixOriginalBoundsLayerData selected).bounds = data.layers.bounds ∧
      (data.allLineAtomPrefixOriginalBoundsLayerData selected).startLayer = data.layers.startLayer ∧
      (data.allLineAtomPrefixOriginalBoundsLayerData selected).finishLayer = data.layers.finishLayer :=
  ⟨rfl, rfl, rfl⟩

/-- A genuinely retained atom keeps its exact original physical layer. -/
theorem allLineAtomPrefixOriginalBoundsLayerData_atomLayer_naming
    (data : MoleculeData) (selected : AtomSubmolecule data)
    (atom : RetainedSubmoleculeAtom data selected) :
    (data.allLineAtomPrefixOriginalBoundsLayerData selected).atomLayer
        (data.allLineAtomPrefixAtomEquivIdentity selected atom) =
      data.layers.atomLayer atom.1 := by
  simp only [allLineAtomPrefixOriginalBoundsLayerData, Equiv.symm_apply_apply]

/-- The complete actual layer certificate follows from original layer
well-formedness alone, even without descendant closure of the selection. -/
theorem allLineAtomPrefixOriginalBoundsLayerData_wellFormed
    (data : MoleculeData) (selected : AtomSubmolecule data)
    (h : data.layers.WellFormed) :
    (data.allLineAtomPrefixOriginalBoundsLayerData selected).WellFormed := by
  constructor
  · intro parent child relation
    exact h.parentLayersMonotone
      (data.allLineAtomPrefixRawIncidence_parent_decode selected parent child relation)
  · intro atom line onLine
    obtain ⟨retained, rfl⟩ :=
      (data.allLineAtomPrefixAtomEquivIdentity selected).surjective atom
    have originalOnLine :=
      (data.allLineAtomPrefixRawIncidence_atomOnLine_naming_iff
        selected retained line).mp onLine
    simpa only [allLineAtomPrefixOriginalBoundsLayerData, Equiv.symm_apply_apply] using
      h.atomsWithinLifespans originalOnLine

end

end Boltzmann.Molecule.MoleculeData

module

public import Boltzmann.Molecule.LayerCutMolecule
public import Boltzmann.Molecule.Classification

/-!
# C and full structure on the actual native temporal layer cut

The atom kind is read from the original retained atom. Fullness uses the
original ordinary sub-molecule edge-form specification: inherited ends retain
their status, a cut bond becomes a free end, and a layer-empty line has an
empty end. In particular, this is not the asymmetric free/fixed cutting
operation, and no absence of empty lines or initial links is inferred.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

/-- Every atom in the actual native temporal layer cut retains its original
C-kind. No target molecule, carrier correspondence, or C certificate is assumed. -/
theorem toy_layerCut_isCMolecule (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.incidence.IsCMolecule) (layer : AtomLayer data.layers.bounds) :
    (data.layerCutMoleculeData hdata layer).incidence.IsCMolecule := by
  intro atom
  exact hC ((data.layerCutAtomEquivIdentity layer).symm atom).1

/-- Fullness transfers to the actual native layer cut. The source hypothesis
excludes inherited fixed ends; new boundary ends are free and actual induced
empty lines remain empty ends. No C or zero-link hypothesis is required. -/
theorem toy_layerCut_isFull (data : MoleculeData) (hdata : data.WellFormed)
    (hfull : data.incidence.IsFull) (layer : AtomLayer data.layers.bounds) :
    (data.layerCutMoleculeData hdata layer).incidence.IsFull := by
  apply (data.layerCutMoleculeData hdata layer).incidence.isFull_iff_no_fixedEnd.mpr
  intro edge
  change data.layerCutEdgeForm layer
    ((data.layerCutEdgeEquivIdentity layer).symm edge) ≠ .nonemptyEnd .fixed
  cases (data.layerCutEdgeEquivIdentity layer).symm edge with
  | inl retained =>
      change data.layerIncidentEdgeForm layer retained ≠ .nonemptyEnd .fixed
      have excludes : ∀ form,
          AtomSubmoleculeInducedEdgeForm data (data.layers.atomsAt layer) retained.1 form →
          form ≠ .nonemptyEnd .fixed := by
        intro form specified
        cases specified with
        | internalBond _ => simp
        | crossingBond _ => simp
        | inheritedEnd _ _ =>
            exact data.incidence.isFull_iff_no_fixedEnd.mp hfull retained.1
      exact excludes _ (data.layerIncidentEdgeForm_spec layer retained)
  | inr emptyLine =>
      simp only [layerCutEdgeForm_inr, ne_eq, reduceCtorEq, not_false_eq_true]

end Boltzmann.Molecule.MoleculeData

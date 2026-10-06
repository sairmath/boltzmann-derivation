module

public import Boltzmann.Estimates.Prop1217OriginalLayerComponentGeometry
public import Boltzmann.Molecule.Cutting.StrongDegeneracy

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem layer_parent_path (data : MoleculeData) (wf : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) {a b : data.incidence.Atom}
    (path : Relation.TransGen data.incidence.Parent a b) :
    ∀ ha : a ∈ data.layers.atomsAt layer, ∀ hb : b ∈ data.layers.atomsAt layer,
      data.incidence.SameBondComponentWithin (data.layers.atomsAt layer) ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction path using Relation.TransGen.trans_induction_on with
  | single edge =>
      intro ha hb
      exact Relation.EqvGen.rel _ _ (Or.inl edge)
  | @trans a b c first last ih₁ ih₂ =>
      intro ha hc
      have above := wf.layerWellFormed.atomLayer_le_of_precedes first
      have below := wf.layerWellFormed.atomLayer_le_of_precedes last
      rw [(data.layers.mem_atomsAt layer a).mp ha] at above
      rw [(data.layers.mem_atomsAt layer c).mp hc] at below
      have hb : b ∈ data.layers.atomsAt layer :=
        (data.layers.mem_atomsAt layer b).mpr (Subtype.ext (le_antisymm above below))
      exact Relation.EqvGen.trans _ _ _ (ih₁ ha hb) (ih₂ hb hc)

/-- Both endpoints of the real primitive pair occur in its literal
first-endpoint original physical-layer restricted bond component. -/
theorem q1217_original_layer_primitive_pair_component
    (data : MoleculeData) (wf : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (n n' : data.incidence.Atom) (atLayer : data.layers.atomLayer n = layer)
    (primitive : data.incidence.PrimitivePair data.layers n n') :
    let member := (data.layers.mem_atomsAt layer n).mpr atLayer
    let component := data.incidence.atomBondComponent (data.layers.atomsAt layer) ⟨n, member⟩
    n ∈ data.incidence.componentOfClass (data.layers.atomsAt layer) component ∧
      n' ∈ data.incidence.componentOfClass (data.layers.atomsAt layer) component := by
  intro member component
  have member' : n' ∈ data.layers.atomsAt layer :=
    (data.layers.mem_atomsAt layer n').mpr (primitive.1.symm.trans atLayer)
  have path := data.incidence.precedes_of_ovParent wf.linePathWellFormed primitive.2.1
  have same := layer_parent_path data wf layer path member member'
  constructor
  · exact (data.incidence.mem_componentOfClass (data.layers.atomsAt layer) component n).mpr
      ⟨member, rfl⟩
  · apply (data.incidence.mem_componentOfClass (data.layers.atomsAt layer) component n').mpr
    exact ⟨member', ((data.incidence.bondComponentMk_eq_iff _ _ _).mpr same).symm⟩

end Boltzmann.HardSphere

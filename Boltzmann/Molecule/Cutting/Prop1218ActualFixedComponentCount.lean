module

public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedComponents

/-!
# Original layer components cannot disappear under actual materialization

The retained native atom equivalence is onto each original retained layer.
Its native component paths decode to surviving original paths and hence to
ambient original paths. The induced quotient map is therefore surjective,
so native materialization can split components but cannot reduce their count.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- The actual retained native layer has at least the original layer's
ambient component number, using a literal surjective quotient decoder. -/
theorem p1218_actual_fixed_layer_component_count_le
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (hbond : data.incidence.BondOrientationWellFormed)
    (S L : Finset data.incidence.Atom) (inside : L ⊆ S) :
    let F := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ L)
    data.incidence.bondComponentNumber L ≤ F.incidence.bondComponentNumber B := by
  intro F atoms B
  let M := data.incidence
  let equiv := p1218_actual_fixed_atomIn_equiv data wf S L inside
  let map : F.incidence.BondComponent B → M.BondComponent L :=
    Quotient.lift (fun a => M.atomBondComponent L (equiv a)) (by
      intro a b connected
      apply (M.bondComponentMk_eq_iff L _ _).mpr
      exact M.sameBondComponentWithin_of_postCutSameComponentWithin
        ((p1218_actual_fixed_postCut_component_iff data wf regular hbond S L inside a b).mp connected))
  have onto : Function.Surjective map := by
    intro c
    refine Quotient.inductionOn c ?_
    intro a
    refine ⟨F.incidence.atomBondComponent B (equiv.symm a), ?_⟩
    change M.atomBondComponent L (equiv (equiv.symm a)) = M.atomBondComponent L a
    rw [equiv.apply_symm_apply]
  have count := Fintype.card_le_of_surjective map onto
  rwa [M.def128_card_bondComponent L, F.incidence.def128_card_bondComponent B] at count

/-- In particular, the original lower component source bound remains
valid for the actual whole native UD partition. -/
theorem p1218_actual_fixed_lower_component_count_le
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (hbond : data.incidence.BondOrientationWellFormed) (U : data.incidence.proposition1217UD) :
    let F := generalCutOutputData data wf U.stateᶜ false
    let W := p1218_actual_fixed_partition data wf U
    data.incidence.bondComponentNumber U.lower ≤ F.incidence.bondComponentNumber W.lower :=
  p1218_actual_fixed_layer_component_count_le data wf regular hbond U.state U.lower
    (proposition1217_lower_subset_state U)

end Boltzmann.Molecule.RawIncidence

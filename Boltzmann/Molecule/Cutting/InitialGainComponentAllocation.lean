module

public import Boltzmann.Molecule.Cutting.InitialGainAllocation
public import Boltzmann.Molecule.ComponentRestriction

/-!
# Complete-component allocation retains empty initial gains

An original bottom edge has one complete molecule component. Filtering
the original selected gain set by that component partitions all literal
epsilon factors, including atom-free empty components. This is the payment
identity consumed by the existing actual component integral estimates.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.InitialGainComponentAllocation

open Classical
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

variable {data : MoleculeData}

def paid (gain : InitialGainSet data) (component : data.incidence.MoleculeComponent) :
    Finset data.incidence.BottomEnd :=
  gain.ends.filter fun bottom => data.incidence.moleculeComponentOfEdge bottom.1 = component

def components (gain : InitialGainSet data) : Finset data.incidence.MoleculeComponent :=
  gain.ends.image fun bottom => data.incidence.moleculeComponentOfEdge bottom.1

def factor (gain : InitialGainSet data) (d : ℕ) (epsilon : ℝ)
    (component : data.incidence.MoleculeComponent) : ℝ :=
  InitialGainAllocation.weight d epsilon (paid gain component)

@[simp] theorem mem_paid (gain : InitialGainSet data)
    (component : data.incidence.MoleculeComponent) (bottom : data.incidence.BottomEnd) :
    bottom ∈ paid gain component ↔ bottom ∈ gain.ends ∧
      data.incidence.moleculeComponentOfEdge bottom.1 = component := by
  simp [paid]

theorem disjoint (gain : InitialGainSet data)
    {first second : data.incidence.MoleculeComponent} (distinct : first ≠ second) :
    Disjoint (paid gain first) (paid gain second) := by
  apply Finset.disjoint_left.mpr
  intro bottom atFirst atSecond
  exact distinct (((mem_paid gain first bottom).mp atFirst).2.symm.trans
    ((mem_paid gain second bottom).mp atSecond).2)

/-- The product uses the existing component-of-edge map, so empty ends
are included automatically instead of being discarded by an atom index. -/
theorem factor_partition (gain : InitialGainSet data) (d : ℕ) (epsilon : ℝ) :
    (∏ component ∈ components gain, factor gain d epsilon component) =
      gain.factor d epsilon := by
  have maps : ∀ bottom ∈ gain.ends,
      data.incidence.moleculeComponentOfEdge bottom.1 ∈ components gain := by
    intro bottom belongs
    exact Finset.mem_image.mpr ⟨bottom, belongs, rfl⟩
  simpa only [factor, paid, InitialGainAllocation.weight, InitialGainSet.factor,
    Finset.prod_const] using
    (Finset.prod_fiberwise_of_maps_to maps
      (fun _ : data.incidence.BottomEnd => initialLinkFarFactor d epsilon))

theorem factor_nonneg (gain : InitialGainSet data) (d : ℕ) {epsilon : ℝ}
    (positive : 0 < epsilon) (component : data.incidence.MoleculeComponent) :
    0 ≤ factor gain d epsilon component :=
  pow_nonneg (initialLinkFarFactor_pos positive).le _

/-- A genuinely marked component gets one epsilon^upsilon from its exact
share of the original source factor. No good conclusion is assumed. -/
theorem factor_le_gain (gain : InitialGainSet data) (d : ℕ) {epsilon : ℝ}
    (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (component : data.incidence.MoleculeComponent)
    (marked : (paid gain component).Nonempty) :
    factor gain d epsilon component ≤ initialLinkFarFactor d epsilon :=
  InitialGainAllocation.weight_le_one_gain d positive small marked

/-- In particular a selected original empty edge really contributes to
its own complete component, without an atom or a fake link partner. -/
theorem own_component_nonempty (gain : InitialGainSet data)
    {bottom : data.incidence.BottomEnd} (marked : bottom ∈ gain.ends) :
    (paid gain (data.incidence.moleculeComponentOfEdge bottom.1)).Nonempty :=
  ⟨bottom, (mem_paid gain _ bottom).mpr ⟨marked, rfl⟩⟩

end
end Boltzmann.Molecule.InitialGainComponentAllocation

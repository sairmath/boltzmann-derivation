module

public import Boltzmann.Molecule.Cutting.Prop1215ActualFreeIsolatedFamily
public import Boltzmann.Molecule.Cutting.Prop1218ActualFreeOutputDeletion
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedLayerFull

/-!
# Original full-region budgets after convex free materialization

A full native component of a retained region has the same literal source
component. Free materialization preserves degrees on the whole selected
output, so that component is full in the source whole molecule. This
injects the native full-component family into the original one.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Classical MoleculeData.GeneralCutComponents

/-- Full components of a retained region after an actual convex free cut
inject into full components of that same source region in the whole state. -/
theorem q1215_actual_free_convex_full_region_count_le
    (data : MoleculeData) (wf : data.WellFormed)
    (A K : Finset data.incidence.Atom) (inside : K ⊆ A)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen data.incidence.Parent a c → Relation.TransGen data.incidence.Parent c b → c ∈ A) :
    let free := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ K)
    Nat.card {c : free.incidence.BondComponent B //
      free.incidence.r106IsFullIn Finset.univ (free.incidence.componentOfClass B c)} ≤
    Nat.card {c : data.incidence.BondComponent K //
      data.incidence.r106IsFullIn Finset.univ (data.incidence.componentOfClass K c)} := by
  intro free atoms B
  let M := data.incidence
  let F := free.incidence
  let equiv := q1215_actual_free_convex_component_equiv data wf A K inside convex
  let source := {c : F.BondComponent B // F.r106IsFullIn Finset.univ (F.componentOfClass B c)}
  let target := {c : M.BondComponent K // M.r106IsFullIn Finset.univ (M.componentOfClass K c)}
  have degree (a : F.Atom) : F.degreeIn Finset.univ a = M.degreeIn Finset.univ (atoms a).val := by
    have law := p1218_actual_free_output_degree_sdiff data wf A ∅ (Finset.empty_subset _) a
    simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true, Finset.sdiff_empty] using law
  have full (c : source) : M.r106IsFullIn Finset.univ (M.componentOfClass K (equiv c.val)) := by
    intro a member
    have inA := inside (M.componentOfClass_subset K (equiv c.val) member)
    let b := atoms.symm ⟨a, decide_eq_true inA⟩
    have decoded : (atoms b).val = a := congrArg Subtype.val (atoms.apply_symm_apply _)
    have nativeMember : b ∈ F.componentOfClass B c.val :=
      (q1215_actual_free_convex_component_members data wf A K inside convex c.val b).mpr (decoded.symm ▸ member)
    rw [← decoded, ← degree]
    exact c.property b nativeMember
  let map : source → target := fun c => ⟨equiv c.val, full c⟩
  apply Nat.card_le_card_of_injective map
  intro c d equal
  exact Subtype.ext (equiv.injective (congrArg Subtype.val equal))

end Boltzmann.HardSphere

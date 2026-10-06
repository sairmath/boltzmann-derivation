module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourPhysicalWeakDegeneracy

/-!
# Exact weak-pair witnesses on actual free outputs

Whole-state ov-parenthood is reflected by the literal output decoder.
Together with the unchanged atom clocks and scale this preserves the
original Definition 12.16 pair predicate in both directions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

private theorem whole_parent (M : RawIncidence) {a b : M.Atom}
    (different : a ≠ b) (parent : M.OvParent a b) : M.OvParentIn Finset.univ a b := by
  obtain ⟨upper, lower, up, low, chain⟩ := parent
  obtain ⟨port, owner, side, edge⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp up
  refine ⟨port, owner, side, fun _ _ => Finset.mem_univ _, different.symm,
    Or.inl ⟨side, lower, low, ?_⟩⟩
  rwa [edge]

/-- The same two retained identities form a native weak pair exactly
when they form an original weak pair, using the actual physical data. -/
theorem q1217_actual_free_weak_pair_iff
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    {d : ℕ} (D : data.incidence.SplittingData d) :
    let free := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let nativeD := p1218_actual_output_splittingData data wf A true D
    ∀ a b : free.incidence.Atom,
      free.incidence.definition1216WeaklyDegeneratePair nativeD a b ↔
        data.incidence.definition1216WeaklyDegeneratePair D (atoms a).val (atoms b).val := by
  intro free atoms nativeD a b
  obtain ⟨kinds, _, _, _, _⟩ := p1218_actual_output_literal_decoders data wf A true
  constructor
  · rintro ⟨different, adjacent, first, second, close⟩
    refine ⟨fun same => different (atoms.injective (Subtype.ext same)), ?_,
      (kinds a).symm.trans first, (kinds b).symm.trans second, close⟩
    rcases adjacent with forward | backward
    · exact Or.inl (data.incidence.ovParent_of_ovParentIn
        ((p1218_actual_free_ovParent_iff data wf A a b).mp (whole_parent free.incidence different forward)))
    · exact Or.inr (data.incidence.ovParent_of_ovParentIn
        ((p1218_actual_free_ovParent_iff data wf A b a).mp (whole_parent free.incidence different.symm backward)))
  · rintro ⟨different, adjacent, first, second, close⟩
    refine ⟨fun same => different (congrArg (fun n => (atoms n).val) same), ?_,
      (kinds a).trans first, (kinds b).trans second, close⟩
    rcases adjacent with forward | backward
    · exact Or.inl (free.incidence.ovParent_of_ovParentIn
        ((p1218_actual_free_ovParent_iff data wf A a b).mpr (whole_parent data.incidence different forward)))
    · exact Or.inr (free.incidence.ovParent_of_ovParentIn
        ((p1218_actual_free_ovParent_iff data wf A b a).mpr (whole_parent data.incidence different.symm backward)))

end Boltzmann.HardSphere

module

public import Boltzmann.Estimates.Prop1217ActualOutputOriginalLink

/-!
# An actual retained endpoint pair has its actual internal raw link

When both endpoints of an original raw link occur in a whole-component
restriction, that very link belongs to the restriction's internal-link
carrier.  Its genuine link equivalence produces the exact target pair.
No edge-degree bound or OWN replacement enters this argument.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- Construct the genuine target raw link from an original raw link
whose endpoints are the actual readers of two retained target ends. -/
theorem q1217_actual_restriction_link_from_pair
    {source target : MoleculeData} {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (first second : target.incidence.BottomEnd) (link : source.incidence.Link)
    (pair : source.links.linkEnds link =
      Sym2.mk (R.bottomEndEquiv.symm first).val (R.bottomEndEquiv.symm second).val) :
    ∃ native : target.incidence.Link, target.links.linkEnds native = Sym2.mk first second := by
  classical
  have internal : source.InitialLinkInternalToMoleculeComponents components link := by
    intro ending incident
    change ending ∈ source.links.linkEnds link at incident
    rw [pair, Sym2.mem_iff] at incident
    rcases incident with rfl | rfl
    · exact (R.bottomEndEquiv.symm first).property
    · exact (R.bottomEndEquiv.symm second).property
  let retained : ComponentRestrictionLink source components :=
    ⟨link, (source.mem_initialLinksInternalToMoleculeComponents_iff components link).mpr internal⟩
  have retainedPair : retained.linkEnds =
      Sym2.mk (R.bottomEndEquiv.symm first) (R.bottomEndEquiv.symm second) := by
    apply Sym2.map.injective (f := fun e : ComponentRestrictionBottomEnd source components => e.val)
      Subtype.val_injective
    rw [ComponentRestrictionLink.linkEnds_map_val, Sym2.map_mk]
    exact pair
  refine ⟨R.linkEquiv retained, ?_⟩
  rw [R.linkEnds_map, retainedPair, Sym2.map_mk, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end Boltzmann.HardSphere

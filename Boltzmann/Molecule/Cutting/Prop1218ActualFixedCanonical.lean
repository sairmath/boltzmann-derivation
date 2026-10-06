module

public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedUDGeometry

/-!
# Canonical UD structure on the actual retained whole molecule

The existing native partition theorem supplies forests, no degree two,
no reverse parent and upper no-top. Literal fixed C-port decoding also
transfers the source lower no-bottom condition, completing the canonical
native structure without an extra whole-state premise on the source.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- Materialize the same current canonical UD state as an actual native
whole molecule. Both C-fixed-end conditions use exact literal port forms. -/
theorem p1218_actual_fixed_partition_canonical
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    {hbond : data.incidence.BondOrientationWellFormed} (U : data.incidence.proposition1217UD)
    (canonical : data.incidence.proposition1217IsCanonicalUD hbond U) :
    let F := generalCutOutputData data wf U.stateᶜ false
    let native := (generalCutOutputData_wellFormed data wf U.stateᶜ false).linePathWellFormed.bondOrientation
    let W := p1218_actual_fixed_partition data wf U
    F.incidence.proposition1217IsCanonicalUD native W := by
  intro F native W
  let M := data.incidence
  let ports := generalCutOutputPortEquiv data wf U.stateᶜ false
  obtain ⟨ud, noTop⟩ := p1218_actual_fixed_partition_isUD data wf regular U canonical.1 canonical.2.1
  refine ⟨ud, noTop, ?_⟩
  obtain ⟨kind, owner, _, sides, _⟩ := p1218_actual_output_literal_decoders data wf U.stateᶜ false
  intro p lower isC bottom fixed
  have originalLower : M.portAtom (ports p).val ∈ U.lower := by
    rw [owner]
    exact (Finset.mem_filter.mp lower).2
  have originalC : M.atomKind (M.portAtom (ports p).val) = .C := by
    rw [owner, ← kind]
    exact isC
  have law := p1218_actual_fixed_cPort_fixed_sdiff_iff data wf U.state ∅ p
    (Finset.notMem_empty _) originalC
  have same : F.incidence.portForm W.state p = .nonemptyEnd .fixed ↔
      M.portForm U.state (ports p).val = .nonemptyEnd .fixed := by
    change F.incidence.portForm Finset.univ p = .nonemptyEnd .fixed ↔ _
    simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true, Finset.sdiff_empty] using law
  exact canonical.2.2 (ports p).val originalLower originalC
    ((sides p).symm.trans bottom) (same.mp fixed)

end Boltzmann.Molecule.RawIncidence

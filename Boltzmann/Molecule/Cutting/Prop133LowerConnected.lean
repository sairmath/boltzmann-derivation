module

public import Boltzmann.Molecule.Cutting.Prop132OriginalGoodGain

/-!
# Reduction 2 supplies the original full-lower connecting condition

Every original lower component has a boundary bond by Reduction 2(ii).
When that component is full in the whole source state, this same bond's
maximal segment is intact. This gives the actual connecting condition
needed by the complete original 2CONNUP construction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Reduction 2(ii) implies that each full original lower component has
an actual intact bond to the original upper layer. -/
theorem p133_lower_condition_full_connected
    (path : M.LinePathWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (condition : M.proposition1217LowerComponentsCondition U)
    (c : M.BondComponent U.lower)
    (full : M.r106IsFullIn U.state (M.componentOfClass U.lower c)) :
    (M.udIntactBondsBetween hbond U.state (M.componentOfClass U.lower c) U.upper).Nonempty := by
  classical
  let b : M.AtomIn U.lower := Quotient.out c
  have represented : M.atomBondComponent U.lower b = c := Quotient.out_eq c
  have crossing : ∃ e : M.Edge, ∃ n : M.Atom,
      M.proposition1217LowerEndpoint U e n ∧ M.proposition1217SameLowerComponent U n b.1 := by
    rcases condition b.1 b.2 with pair | single
    · obtain ⟨e, _, _, endpoint, _⟩ := pair
      exact ⟨e, endpoint⟩
    · exact single.1
  obtain ⟨e, n, endpoint, same⟩ := crossing
  have inComponent := (p1218_sameLowerComponent_iff_mem b.2).mp same
  change n ∈ M.componentOfClass U.lower (M.atomBondComponent U.lower b) at inComponent
  rw [represented] at inComponent
  have intact := M.r106_segmentIntact_of_isFullIn path top bottom full inComponent
    (p1218_lowerEndpoint_mem_segmentAtoms endpoint)
  obtain ⟨_, m, upper, via⟩ := endpoint
  rcases via with via | via
  · let edge : M.BondEdge := ⟨e, via.1⟩
    refine ⟨edge, (M.ud_mem_udIntactBondsBetween hbond U.state _ _ edge).mpr ⟨Or.inr ?_, intact⟩⟩
    exact ⟨hbond.eq_parentAtom_of_parentVia via ▸ upper,
      hbond.eq_childAtom_of_parentVia via ▸ inComponent⟩
  · let edge : M.BondEdge := ⟨e, via.1⟩
    refine ⟨edge, (M.ud_mem_udIntactBondsBetween hbond U.state _ _ edge).mpr ⟨Or.inl ?_, intact⟩⟩
    exact ⟨hbond.eq_parentAtom_of_parentVia via ▸ inComponent,
      hbond.eq_childAtom_of_parentVia via ▸ upper⟩

end Boltzmann.Molecule.RawIncidence

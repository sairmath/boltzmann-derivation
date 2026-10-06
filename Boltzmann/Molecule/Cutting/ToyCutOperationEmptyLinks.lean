module

public import Boltzmann.Molecule.Cutting.ToyCutOperation
public import Boltzmann.Molecule.Cutting.ToyCutEmptyOutputs

/-!
# Empty-edge and initial-link exclusion on actual cut outputs

Every empty output edge decodes to an original empty edge. Every internal
output link decodes through the native component restriction to an original
link. These actual maps prove preservation of the respective empty carriers;
no inference from atom count, shape, or a supplied output certificate is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

/-- A source with no empty edges has no empty edge in either actual output. -/
theorem toyCutOutput_emptyEndEdges (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) (side : Bool)
    (hempty : data.incidence.emptyEndEdges = ∅) :
    (data.toyCutOutput hdata A side).incidence.emptyEndEdges = ∅ := by
  classical
  apply Finset.eq_empty_of_forall_notMem
  intro edge member
  have form := ((data.toyCutOutput hdata A side).incidence.mem_emptyEndEdges edge).mp member
  rw [RawIncidence.toyCutOutput_edgeForm] at form
  have original := ((data.incidence.toyCutRaw_empty_iff A
    hdata.linePathWellFormed.emptyEndArity _).mp form).1
  have originalMember := (data.incidence.mem_emptyEndEdges _).mpr original
  rw [hempty] at originalMember
  exact Finset.notMem_empty _ originalMember

/-- Every internal output link is an actual original link, so zero source
link count gives zero link count on either standalone cut output. -/
theorem toyCutOutput_linkCount (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) (side : Bool)
    (hlinks : data.incidence.linkCount = 0) :
    (data.toyCutOutput hdata A side).incidence.linkCount = 0 := by
  classical
  have noLink (link : (data.toyCutOutput hdata A side).incidence.Link) : False := by
    let original := (data.incidence.toyCutOutputRealization A
      (data.toyCutLayers hdata A) (data.toyCutLinks hdata A)
      (data.toyCutData_wellFormed hdata A) side).linkEquiv.symm link
    have bound : original.val.val.val < data.incidence.linkCount := original.val.val.isLt
    exact Nat.not_lt_zero _ (bound.trans_le (le_of_eq hlinks))
  rw [← (data.toyCutOutput hdata A side).incidence.card_linkFinset]
  exact Finset.card_eq_zero.mpr
    (Finset.eq_empty_of_forall_notMem fun link _ => noLink link)

end Boltzmann.Molecule.MoleculeData

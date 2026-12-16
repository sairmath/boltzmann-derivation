module

public import Boltzmann.Molecule.Cutting.Prop1215CurrentZeroComponentIsolation
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoComponentSets

/-!
# Exact finite transports for current-component cleanup

Source: Definition 12.14(iii) and Proposition 12.15(3b), pp.145--148.
Deleting an entire current lower component erases exactly that component
from the finite current-component family. If its actual upper attachment
count is zero, each other component retains exactly its original intact
BondEdge set to the same upper carrier, not just its cardinality.

These are the two one-step transports used by finite zero-component cleanup.
No cleanup recursion, new Option 1 transition or residual is constructed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Removing a whole current lower component erases exactly one member of
the original finite family; no surviving fragment of that component remains. -/
theorem q1215_currentLowerComponent_erase
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ x ∈ U.lower, ∀ y ∈ U.upper, ¬ M.Parent x y)
    {a : M.Atom} (ha : a ∈ U.lower) :
    let K := M.proposition1218StageTwoLowerComponent U.state U.lower a
    M.proposition1218StageTwoLowerComponents (U.state \ K) (U.lower ∩ (U.state \ K)) =
      (M.proposition1218StageTwoLowerComponents U.state U.lower).erase K := by
  classical
  let K := M.proposition1218StageTwoLowerComponent U.state U.lower a
  have empty : K ∩ (U.state \ K) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x member
    obtain ⟨inside, outside⟩ := Finset.mem_inter.mp member
    exact (Finset.mem_sdiff.mp outside).2 inside
  have decomposition := p1218_lowerComponents_cut_decomposition hpath hno ha
    (T := U.state \ K) Finset.sdiff_subset (Finset.Subset.refl _)
  change M.proposition1218StageTwoLowerComponents (U.state \ K)
      (U.lower ∩ (U.state \ K)) =
    (M.proposition1218StageTwoLowerComponents U.state U.lower).erase K ∪
      (K ∩ (U.state \ K)).image
        (M.proposition1218StageTwoLowerComponent (U.state \ K)
          (U.lower ∩ (U.state \ K))) at decomposition
  simpa only [empty, Finset.image_empty, Finset.union_empty] using decomposition

/-- Every other original current component retains exactly the same actual
upper-attachment BondEdges after the zero-attachment component is removed. -/
theorem q1215_currentZeroComponent_other_intactBonds
    (hpath : M.LinePathWellFormed) (hbond : M.BondOrientationWellFormed)
    {U : M.proposition1217UD} {a : M.Atom}
    (zero : (M.udIntactBondsBetween hbond U.state
      (M.proposition1218StageTwoLowerComponent U.state U.lower a) U.upper).card = 0)
    {D : Finset M.Atom}
    (member : D ∈ M.proposition1218StageTwoLowerComponents U.state U.lower)
    (different : D ≠ M.proposition1218StageTwoLowerComponent U.state U.lower a) :
    M.udIntactBondsBetween hbond
        (U.state \ M.proposition1218StageTwoLowerComponent U.state U.lower a) D U.upper =
      M.udIntactBondsBetween hbond U.state D U.upper := by
  classical
  let K := M.proposition1218StageTwoLowerComponent U.state U.lower a
  obtain ⟨b, _, component⟩ := (p1218_mem_lowerComponents U.state U.lower D).mp member
  have outside : D ⊆ U.state \ K := by
    intro x hx
    have inComponent : x ∈ M.proposition1218StageTwoLowerComponent U.state U.lower b :=
      component.symm ▸ hx
    refine Finset.mem_sdiff.mpr
      ⟨proposition1217_lower_subset_state U
        (p1218_lowerComponent_subset U.state U.lower b inComponent), ?_⟩
    intro inside
    exact different
      (component.symm.trans (p1218_lowerComponent_eq_of_overlap inComponent inside))
  ext e
  rw [M.ud_mem_udIntactBondsBetween, M.ud_mem_udIntactBondsBetween]
  constructor
  · rintro ⟨ends, intact⟩
    exact ⟨ends, intact.mono Finset.sdiff_subset⟩
  · rintro ⟨ends, intact⟩
    refine ⟨ends, ?_⟩
    have segmentEnds := M.r106_mem_segmentAtoms_of_parentVia
      (hbond.parentVia_endpoints e)
    rcases ends with ⟨parent, _⟩ | ⟨_, child⟩
    · exact (q1215_currentZeroComponent_intact_outside hpath hbond zero
        (T := U.state \ K) Finset.sdiff_subset (Finset.Subset.refl _)
        (outside parent) segmentEnds.1).mpr intact
    · exact (q1215_currentZeroComponent_intact_outside hpath hbond zero
        (T := U.state \ K) Finset.sdiff_subset (Finset.Subset.refl _)
        (outside child) segmentEnds.2).mpr intact

end Boltzmann.Molecule.RawIncidence

module

public import Boltzmann.Molecule.Cutting.Prop132ActualRoundGeometry

/-!
# Original crowded L1 equals the broken family at actual loop entry

Use the literal crowded cut atoms and the very same subsequent cleanup
trace. The crowded remainder is exactly the source partition after those
free cuts. Its proved stage invariant makes cleanup preserve all original
crossing labels. Thus the loop-entry broken family is the original L1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The original L1 touched by the actual crowded cuts is exactly the
original M1/M2 label complement after their actual prescribed cleanup. -/
theorem p132_preprocessing_broken_labels_eq
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {source : M.proposition1217UD}
    (inv : M.proposition1218StageOneInvariant hbond source)
    {A : ℝ} {actions : List (M.Edge × M.Atom)} {T S : Finset M.Atom}
    (crowded : M.proposition132CrowdedTrace (M.proposition132LowerTwoConnections source)
      A source.state actions T)
    {cuts : List M.Atom} (cleanup : M.Section15MaintrDegreeTwoRun T T cuts S) :
    M.proposition1218StageThreeUpperCrossingSegments source (actions.map Prod.snd).toFinset =
      M.proposition132CrossingLabels source \ M.proposition132IntactLabels source S := by
  classical
  let B := (actions.map Prod.snd).toFinset
  let W := source.afterFreeCut B
  have state : W.state = T := crowded.remaining_eq.symm
  have actual : M.Section15MaintrDegreeTwoRun T W.state cuts S := by rw [state]; exact cleanup
  have stage := inv.afterFreeCutLowerTwoConnections path noTwo top crowded.cuts_subset.1
  have intact := p132_degreeTwoRun_intact_labels_eq path acyclic regular top bottom
    source W rfl rfl stage actual
  rw [intact]
  have selected : B ⊆ M.proposition132Connections source :=
    crowded.cuts_subset.1.trans Finset.subset_union_right
  have broken := p132_broken_crossing_family_eq source (M.proposition132Connections source) B selected
  rw [broken]
  change (M.proposition1218StageThreeUpperCrossingSegments source (M.proposition132Connections source)).filter
      (fun label => ¬ ∃ e : M.Edge, M.maximalOvSegmentOf e = label ∧ M.SegmentIntact (source.state \ B) e) =
    M.proposition132CrossingLabels source \ M.proposition132IntactLabels source (source.state \ B)
  ext label
  simp only [proposition132CrossingLabels, proposition132IntactLabels, Finset.mem_filter, Finset.mem_sdiff]
  constructor
  · rintro ⟨member, absent⟩
    exact ⟨member, fun both => absent both.2⟩
  · rintro ⟨member, absent⟩
    exact ⟨member, fun intact => absent ⟨member, intact⟩⟩

end Boltzmann.Molecule.RawIncidence

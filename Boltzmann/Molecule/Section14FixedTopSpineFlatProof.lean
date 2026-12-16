module

public import Boltzmann.Molecule.Section14FixedTopSpineFlatProofFold
public import Boltzmann.Molecule.Section14FixedTopSpineFlatProofLeaf
public import Boltzmann.Molecule.Section14FixedTopSpineFlatProofOSite
public import Boltzmann.Molecule.Section14FixedTopBottomPeelGeometry

/-!
# The flat per-terminal form of a sided spine: proof of F1 (node B4f)

Locked arXiv:2408.07818v3, Definition 8.16 and (8.7), Proposition 8.14 and the
tree induction of Proposition 8.18 (printed pp. 72--74), for the sided spines of
Section 14.3 Point 5 (printed pp. 176--177).

`sidedSpineFlat : SidedSpineFlatStatement` (F1). For a sided spine of a fixed-top
molecule without empty ends whose innermost free molecule has at most one atom,
at EVERY fixed tuple and EVERY initial terminal tuple, the ε-normalized integral
of a measurable test against the spine kernel is the ordered integral of the
terminal laws in the terminal execution order.

Induction on the spine, generalizing the fixed tuple, the test and the inputs:

* innermost molecule: one atom (`kindLeaf_flat`, top law) or none
  (`zeroLeaf_flat`);
* a peel: the genuine cut step is flat (`topStep_flat`) from the induction
  hypothesis on the free output (fixed-top and without empty ends again) and the
  one-atom leaf identity (`singleLeaf_flat`) of the peel's kind. Each leaf law
  reads back its fixed tuple: the top leaf is fixed-top
  (`fixedOutput_fixedEndsAreTop`), the bottom leaf is fixed-bottom
  (`parentless_fixedOutput_fixedEndsAreBottom`), and the O-site leaf is read
  back by its O-site law (`oSiteLeafKernel_ae_readback` with `oSiteLeaf_topFree`).

Pure unfolding: no step law (`FixedTopBottomPeelStatement`,
`FixedTopOSitePeelStatement`) and no estimate is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FixedTopSpineFlatProof

open Classical MeasureTheory ProbabilityTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open Section14SelectedNativeIntegration ActualTerminalExecutionOrder
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MixedFixedRootComposition MixedFixedRootCompositionTopFixed Section14FixedTopCutStepLaw
open ActualNativeFreeSpine
open scoped ENNReal

noncomputable section

section PeelLeaves

variable (data : MoleculeData) (wf : data.WellFormed) (site : data.incidence.Atom)

/-- The fixed output of a single-site cut has exactly one atom. -/
theorem peelLeaf_atom :
    ∃ atom : (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.Atom,
      ∀ other, other = atom := by
  have card : Fintype.card
      (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.Atom = 1 := by
    rw [Identity.card]
    exact leaf_atomCount data wf site
  exact Fintype.card_eq_one_iff.mp card

/-- The atom of the fixed output of a single-site cut has the kind of the site. -/
theorem peelLeaf_atomKind
    (atom : (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.Atom) :
    (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.atomKind atom =
      data.incidence.atomKind site := by
  have mapped := (generalCutOutputRealization data wf (Finset.univ.erase site) false).atomKind_map
    ((generalCutOutputRealization data wf (Finset.univ.erase site) false).atomEquiv.symm atom)
  rw [Equiv.apply_symm_apply] at mapped
  exact mapped.trans (congrArg data.incidence.atomKind (fixedOutput_atom_site data wf site atom))

/-- The O-site leaf law reads back its fixed tuple. -/
theorem oSiteLeaf_readback (fixedAreTop : FixedEndsAreTop data) (oSite : OSitePeel data site)
    (d : ℕ) (epsilon : ℝ)
    (fixed : Definition73FixedPhaseConfiguration d
      (generalCutOutputData data wf (Finset.univ.erase site) false).incidence) :
    ∀ᵐ state ∂kindKernel (generalCutOutputData data wf (Finset.univ.erase site) false)
        (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false) .oSite d epsilon
        fixed,
      definition73RestrictFixedPhase d
        (generalCutOutputData data wf (Finset.univ.erase site) false).incidence state.1 = fixed := by
  obtain ⟨atom, onlyAtom⟩ := peelLeaf_atom data wf site
  exact oSiteLeafKernel_ae_readback _ _ atom onlyAtom
    ((peelLeaf_atomKind data wf site atom).trans oSite.1)
    (Section14SingleAtomLeafFactory.generalCutOutput_false_noEmpty data wf _)
    (oSiteLeaf_topFree data wf site fixedAreTop oSite atom) d epsilon fixed

end PeelLeaves

end

end Boltzmann.Molecule.Section14FixedTopSpineFlatProof

namespace Boltzmann.Molecule.Section14FixedTopCutStepLaw

open Classical MeasureTheory ProbabilityTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open Section14SelectedNativeIntegration ActualTerminalExecutionOrder
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MixedFixedRootComposition MixedFixedRootCompositionTopFixed
open ActualNativeFreeSpine Section14FixedTopSpineFlatProof
open scoped ENNReal

noncomputable section

/-- **F1 holds.** For a sided spine of a fixed-top molecule without empty ends whose
innermost free molecule has at most one atom, at EVERY fixed tuple and EVERY initial
terminal tuple, the ε-normalized spine integral of a measurable test is the ordered
integral of the terminal laws in the terminal execution order. -/
theorem sidedSpineFlat : SidedSpineFlatStatement := by
  intro data wf tree spine
  induction spine with
  | leaf data dataWf =>
      intro noEmpty fixedAreTop small d _ epsilon he fixed G hG inputs
      by_cases components : Nonempty data.incidence.MoleculeComponent
      · obtain ⟨component⟩ := components
        exact (kindLeaf_flat data dataWf small noEmpty component d .top he fixed
          (Section14SingleAtomLeafFactory.fixedSideKernel_ae_readback data dataWf
            (canonicalFamily dataWf) .top fixedAreTop d epsilon fixed) G inputs).symm
      · letI : IsEmpty data.incidence.MoleculeComponent := not_nonempty_iff.mp components
        letI : IsEmpty data.incidence.Atom := ⟨fun atom => isEmptyElim
          (data.incidence.moleculeComponentOfAtom dataWf.atomsHaveTwoBottomPorts atom)⟩
        have zero : data.incidence.atomCount = 0 := by
          simpa only [Identity.card] using (Fintype.card_eq_zero (α := data.incidence.Atom))
        exact zeroLeaf_flat data dataWf zero noEmpty d epsilon _ fixed G hG inputs
  | @peelTop data dataWf site childless free next ih =>
      intro noEmpty fixedAreTop small d hd epsilon he fixed G hG inputs
      exact topStep_flat (Finset.univ.erase site) free _ he (sidedSpineKernel next d epsilon)
        (kindKernel _ (generalCutOutputData_wellFormed data dataWf (Finset.univ.erase site) false)
          .top d epsilon)
        (sidedSpineTerminalKernel (SidedSpine.peelTop site childless free next) d epsilon)
        (fun fixed' G' hG' inputs' =>
          ih (ActualEmptyCutCollapse.generalCutOutput_noEmpty data dataWf noEmpty _ true)
            (freeOutput_fixedEndsAreTop data dataWf site fixedAreTop) small d hd epsilon he
            fixed' G' hG' inputs')
        (fun leafFixed Q _ leafInputs =>
          singleLeaf_flat _ _ (leaf_atomCount data dataWf site)
            (Section14SingleAtomLeafFactory.generalCutOutput_false_noEmpty data dataWf _) d .top he
            leafFixed
            (Section14SingleAtomLeafFactory.fixedSideKernel_ae_readback _ _ _ .top
              (fixedOutput_fixedEndsAreTop data dataWf site childless fixedAreTop) d epsilon
              leafFixed) Q leafInputs)
        fixed G hG inputs
  | @peelBottom data dataWf site parentless noFixed free next ih =>
      intro noEmpty fixedAreTop small d hd epsilon he fixed G hG inputs
      exact topStep_flat (Finset.univ.erase site) free _ he (sidedSpineKernel next d epsilon)
        (kindKernel _ (generalCutOutputData_wellFormed data dataWf (Finset.univ.erase site) false)
          .bottom d epsilon)
        (sidedSpineTerminalKernel (SidedSpine.peelBottom site parentless noFixed free next) d
          epsilon)
        (fun fixed' G' hG' inputs' =>
          ih (ActualEmptyCutCollapse.generalCutOutput_noEmpty data dataWf noEmpty _ true)
            (freeOutput_fixedEndsAreTop data dataWf site fixedAreTop) small d hd epsilon he
            fixed' G' hG' inputs')
        (fun leafFixed Q _ leafInputs =>
          singleLeaf_flat _ _ (leaf_atomCount data dataWf site)
            (Section14SingleAtomLeafFactory.generalCutOutput_false_noEmpty data dataWf _) d .bottom
            he leafFixed
            (Section14SingleAtomLeafFactory.fixedSideKernel_ae_readback _ _ _ .bottom
              (Section14FixedTopBottomPeel.parentless_fixedOutput_fixedEndsAreBottom data dataWf
                site parentless noFixed) d epsilon leafFixed) Q leafInputs)
        fixed G hG inputs
  | @peelO data dataWf site oSite free next ih =>
      intro noEmpty fixedAreTop small d hd epsilon he fixed G hG inputs
      exact topStep_flat (Finset.univ.erase site) free _ he (sidedSpineKernel next d epsilon)
        (kindKernel _ (generalCutOutputData_wellFormed data dataWf (Finset.univ.erase site) false)
          .oSite d epsilon)
        (sidedSpineTerminalKernel (SidedSpine.peelO site oSite free next) d epsilon)
        (fun fixed' G' hG' inputs' =>
          ih (ActualEmptyCutCollapse.generalCutOutput_noEmpty data dataWf noEmpty _ true)
            (freeOutput_fixedEndsAreTop data dataWf site fixedAreTop) small d hd epsilon he
            fixed' G' hG' inputs')
        (fun leafFixed Q _ leafInputs =>
          singleLeaf_flat _ _ (leaf_atomCount data dataWf site)
            (Section14SingleAtomLeafFactory.generalCutOutput_false_noEmpty data dataWf _) d .oSite
            he leafFixed (oSiteLeaf_readback data dataWf site fixedAreTop oSite d epsilon leafFixed)
            Q leafInputs)
        fixed G hG inputs

end

end Boltzmann.Molecule.Section14FixedTopCutStepLaw

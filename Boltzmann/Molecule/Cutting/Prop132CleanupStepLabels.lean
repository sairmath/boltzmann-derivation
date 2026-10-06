module

public import Boltzmann.Molecule.Cutting.Prop132ActualRoundGeometry

/-!
# Zero original crossing-label loss at each literal cleanup step

The existing degree-two trace is replayed on its changing exact UD
partition. Each individual recorded singleton preserves the original
M1/M2 intact-label family, not merely the final cleanup endpoint.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Every singleton in the literal whole-state degree-two trace has zero
newly broken original crossing labels. All intermediate geometry and
source carrier identities are propagated by the actual cleanup. -/
theorem p132_degreeTwoRun_each_label_loss_empty
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} (source : M.proposition1217UD)
    {B S T : Finset M.Atom} {cuts : List M.Atom}
    (trace : M.Section15MaintrDegreeTwoRun B S cuts T) :
    ∀ W : M.proposition1217UD, W.state = S →
      W.upper = source.upper ∩ W.state → W.lower = source.lower ∩ W.state →
      M.proposition1218StageOneInvariant hbond W →
      ∀ sa ∈ M.proposition1218DegreeTwoSteps S cuts,
        M.proposition132BrokenAtCut source sa.1 sa.2 = ∅ := by
  classical
  induction trace with
  | nil S => intro W state upper lower inv sa member; simp [proposition1218DegreeTwoSteps] at member
  | @cons S T n rest member degree tail ih =>
      intro W state upper lower inv sa entry
      have alive : n ∈ W.state := state.symm ▸ (Finset.mem_inter.mp member).2
      have nDegree : M.degreeIn W.state n = 2 := state.symm ▸ degree
      have single : M.Section15MaintrDegreeTwoRun B W.state [n] (W.state \ {n}) := by
        rw [state]
        exact .cons member degree (.nil _)
      have retained := p132_degreeTwoRun_intact_labels_eq path acyclic regular top bottom
        source W upper lower inv single
      change sa ∈ (S, {n}) :: M.proposition1218DegreeTwoSteps (S \ {n}) rest at entry
      rcases List.mem_cons.mp entry with equal | later
      · subst sa
        change M.proposition132IntactLabels source S \ M.proposition132IntactLabels source (S \ {n}) = ∅
        rw [← state, retained, Finset.sdiff_self]
      · let next := W.afterFreeCut {n}
        have nextState : next.state = S \ {n} := by change W.state \ {n} = S \ {n}; rw [state]
        have nextUpper : next.upper = source.upper ∩ next.state := by
          change W.upper ∩ (W.state \ {n}) = source.upper ∩ (W.state \ {n})
          rw [upper, Finset.inter_assoc, Finset.inter_eq_right.mpr Finset.sdiff_subset]
        have nextLower : next.lower = source.lower ∩ next.state := by
          change W.lower ∩ (W.state \ {n}) = source.lower ∩ (W.state \ {n})
          rw [lower, Finset.inter_assoc, Finset.inter_eq_right.mpr Finset.sdiff_subset]
        exact ih next nextState nextUpper nextLower
          (inv.erase_degreeTwo path acyclic regular top bottom alive nDegree) sa later

end Boltzmann.Molecule.RawIncidence

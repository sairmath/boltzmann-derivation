module

public import Boltzmann.HardSphere.Section5ActualComponentFlow
public import Boltzmann.HardSphere.Section5ActualAEInteractionSwap

/-!
# The original strict component-pair convention

The actual UNION representative is unchanged by reversing two component
slots, including its exceptional extension. This proves the equivalence
between both orientations and the paper's strict one-based `j < j'` pairs
without another exceptional set or a supplied symmetry assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE
open Classical Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (Lambda Gamma : ℕ)

private theorem equalSubset_conjugate
    (first second : Definition51ParticleSubset N) (same : first = second)
    (labels : Definition51SubsetLabel first ≃ Definition51SubsetLabel second)
    (physical : ∀ label, (labels label).1 = label.1)
    (initial : Definition51FullConfiguration d N) :
    TrajectoryConjugate
      (subsetRawTrajectory hd positive Lambda Gamma first (definition51RestrictConfiguration first initial))
      (subsetRawTrajectory hd positive Lambda Gamma second (definition51RestrictConfiguration second initial))
      ((Fintype.equivFin _).symm.trans (labels.trans (Fintype.equivFin _))) := by
  subst second
  have labelsEq : labels = Equiv.refl _ := Equiv.ext (fun label => Subtype.ext (physical label))
  subst labels
  intro time particle
  simp only [Equiv.trans_apply, Equiv.refl_apply, Equiv.apply_symm_apply]

/-- The actual pair-UNION paths agree through the identity on physical
labels when the two component slots are reversed, for EVERY input. -/
theorem unionPartialTrajectory_swap
    (molecules : Definition53DisjointMoleculePair N ell)
    (initial : Definition51FullConfiguration d N) :
    TrajectoryConjugate
      (unionPartialTrajectory hd positive Lambda Gamma molecules initial)
      (unionPartialTrajectory hd positive Lambda Gamma
        (definition53SwapDisjointMoleculePair molecules) initial)
      (definition53SwapUnionIndexEquiv molecules) :=
  equalSubset_conjugate hd positive Lambda Gamma _ _
    (definition53SwapDisjointMoleculePair_unionParticleSet molecules).symm
    (definition53SwapUnionCastEquiv molecules)
    (definition53SwapUnionCastEquiv_coe molecules) initial

private theorem swap_firstLabel (molecules : Definition53DisjointMoleculePair N ell)
    (label : Definition51SubsetLabel molecules.first.particleSet) :
    definition53SwapUnionIndexEquiv molecules
        (molecules.unionLabelEquivFin (molecules.firstLabelInUnion label)) =
      (definition53SwapDisjointMoleculePair molecules).unionLabelEquivFin
        ((definition53SwapDisjointMoleculePair molecules).secondLabelInUnion label) := by
  simp only [definition53SwapUnionIndexEquiv, Definition53DisjointMoleculePair.unionLabelEquivFin,
    Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

private theorem swap_secondLabel (molecules : Definition53DisjointMoleculePair N ell)
    (label : Definition51SubsetLabel molecules.second.particleSet) :
    definition53SwapUnionIndexEquiv molecules
        (molecules.unionLabelEquivFin (molecules.secondLabelInUnion label)) =
      (definition53SwapDisjointMoleculePair molecules).unionLabelEquivFin
        ((definition53SwapDisjointMoleculePair molecules).firstLabelInUnion label) := by
  simp only [definition53SwapUnionIndexEquiv, Definition53DisjointMoleculePair.unionLabelEquivFin,
    Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

private theorem noCross_swap_forward (tau : ℝ≥0)
    (molecules : Definition53DisjointMoleculePair N ell)
    (initial : Definition51FullConfiguration d N)
    (noCross : NoCrossCollision hd positive Lambda Gamma tau molecules initial) :
    NoCrossCollision hd positive Lambda Gamma tau
      (definition53SwapDisjointMoleculePair molecules) initial := by
  intro time window first second collision
  obtain ⟨normal, collision⟩ := (particlePairCollisionAt_distinctParticlePair_iff _).mp collision
  have paths := unionPartialTrajectory_swap hd positive Lambda Gamma molecules initial
  have transported := paths.collisionAtPair_iff epsilon time
    (molecules.unionLabelEquivFin (molecules.firstLabelInUnion second))
    (molecules.unionLabelEquivFin (molecules.secondLabelInUnion first)) (-normal)
  rw [swap_firstLabel, swap_secondLabel] at transported
  apply noCross time window second first
  exact (particlePairCollisionAt_distinctParticlePair_iff _).mpr
    ⟨-normal, transported.mpr collision.swap⟩

/-- Original actual pair-UNION no-cross is symmetric on the CLOSED window,
pointwise even on exceptional inputs. -/
theorem noCrossCollision_swap (tau : ℝ≥0)
    (molecules : Definition53DisjointMoleculePair N ell)
    (initial : Definition51FullConfiguration d N) :
    NoCrossCollision hd positive Lambda Gamma tau molecules initial ↔
      NoCrossCollision hd positive Lambda Gamma tau
        (definition53SwapDisjointMoleculePair molecules) initial := by
  constructor
  · exact noCross_swap_forward hd positive Lambda Gamma tau molecules initial
  · exact noCross_swap_forward hd positive Lambda Gamma tau
      (definition53SwapDisjointMoleculePair molecules) initial

variable {k : ℕ} {IsComponent : Definition55ComponentRealizationPredicate N ell}
  {ambient : Definition55FullOneLayerCMolecule N ell}
  (family : Definition55IndexedComponentFamily (k := k) IsComponent ambient)

/-- The paper's original strict one-based component-pair condition. -/
def orderedComponentPairNoCross (tau : ℝ≥0)
    (initial : Definition51FullConfiguration d N) : Prop :=
  ∀ (first second : Definition55ComponentLabel k) (ordered : first < second),
    NoCrossCollision hd positive Lambda Gamma tau
      (family.pair first second (ne_of_lt ordered)) initial

/-- Both pair orientations and the paper's strict pair convention agree
pointwise; this does not consume a new dynamics hypothesis. -/
theorem componentPairNoCross_iff_ordered (tau : ℝ≥0)
    (initial : Definition51FullConfiguration d N) :
    componentPairNoCross hd positive Lambda Gamma family tau initial ↔
      orderedComponentPairNoCross hd positive Lambda Gamma family tau initial := by
  constructor
  · intro all first second ordered
    exact all first second (ne_of_lt ordered)
  · intro ordered first second different
    rcases lt_or_gt_of_ne different with increasing | decreasing
    · exact ordered first second increasing
    · exact (noCrossCollision_swap hd positive Lambda Gamma tau
        (family.pair second first (ne_of_lt decreasing)) initial).mp
          (ordered second first decreasing)

/-- The two original conditions of Lemma 5.6 with `1 ≤ j < j' ≤ k`. -/
def orderedComponentConditions (tau : ℝ≥0)
    (initial : Definition51FullConfiguration d N) : Prop :=
  (∀ index : Definition55ComponentLabel k,
    actualTopologicalMoleculeEvent hd positive Lambda Gamma tau (family.component index) initial) ∧
  orderedComponentPairNoCross hd positive Lambda Gamma family tau initial

/-- The original strict-pair support is exactly the proved component
support, for all physical inputs. -/
theorem componentConditions_iff_ordered (tau : ℝ≥0)
    (initial : Definition51FullConfiguration d N) :
    componentConditions hd positive Lambda Gamma family tau initial ↔
      orderedComponentConditions hd positive Lambda Gamma family tau initial :=
  and_congr Iff.rfl (componentPairNoCross_iff_ordered hd positive Lambda Gamma family tau initial)

end
end Boltzmann.HardSphere.Section5ActualAE

module

public import Boltzmann.HardSphere.Section5TopologicalPenroseSource
public import Boltzmann.Molecule.CMoleculeCSkeleton

/-!
# Original possible overlaps are determined by contact time and particle pair

Use one family of actual component BODY witnesses. Maximal-piece uniqueness
on each C-component identifies its original edge from a time and particle.
Disjoint physical component labels determine the component itself. Thus the
original possible-overlap identity is recovered from its contact time and
unordered physical pair. This is pointwise and includes empty-line edges;
no contact-time injectivity or new source equivalence is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d N ell k : ℕ} {hd : 2 ≤ d} {epsilon : ℝ} {positive : 0 < epsilon}
  {Lambda Gamma : ℕ} {tau : ℝ≥0} {initial : Definition51FullConfiguration d N}
  {ambient : Definition55FullOneLayerCMolecule N ell}

private theorem component_entry_eq
    (family : Definition55IndexedComponentFamily (k := k)
      (Definition55ExactComponentRealization N ell) ambient)
    (witnesses : (index : Definition55ComponentLabel k) →
      ActualMoleculeWitness hd positive Lambda Gamma tau (family.component index) initial)
    (first second : Σ index : Definition55ComponentLabel k, (family.component index).data.incidence.Edge)
    (time : ℝ≥0)
    (firstMember : time ∈ ((witnesses first.1).reduction.segmentPieceEquiv
      ((family.component first.1).data.incidence.maximalOvSegmentOf first.2)).1.times)
    (secondMember : time ∈ ((witnesses second.1).reduction.segmentPieceEquiv
      ((family.component second.1).data.incidence.maximalOvSegmentOf second.2)).1.times)
    (sameLabel : (family.component first.1).particleLabel
        ((family.component first.1).data.incidence.lineOfEdge first.2) =
      (family.component second.1).particleLabel
        ((family.component second.1).data.incidence.lineOfEdge second.2)) : first = second := by
  rcases first with ⟨firstIndex, firstEdge⟩
  rcases second with ⟨secondIndex, secondEdge⟩
  have sameIndex : firstIndex = secondIndex := by
    by_contra different
    exact Finset.disjoint_left.mp (family.particleSets_disjoint _ _ different)
      ((family.component firstIndex).particleLabel_mem _)
      (sameLabel.symm ▸ (family.component secondIndex).particleLabel_mem _)
  subst secondIndex
  have sameLine : (family.component firstIndex).data.incidence.lineOfEdge firstEdge =
      (family.component firstIndex).data.incidence.lineOfEdge secondEdge :=
    (family.component firstIndex).lineLabelEquiv.injective (Subtype.ext sameLabel)
  have pieces := maximalTrajectoryLinearPiece_eq_of_mem
    ((witnesses firstIndex).reduction.segmentPieceEquiv
      ((family.component firstIndex).data.incidence.maximalOvSegmentOf firstEdge))
    ((witnesses firstIndex).reduction.segmentPieceEquiv
      ((family.component firstIndex).data.incidence.maximalOvSegmentOf secondEdge))
    (by
      rw [(witnesses firstIndex).particleLines, (witnesses firstIndex).particleLines]
      exact congrArg Identity.equivFin sameLine)
    firstMember secondMember
  have segments := (witnesses firstIndex).reduction.segmentPieceEquiv.injective pieces
  have edges := (family.component firstIndex).isCMolecule.cSkeletonEdgeEquivEdge.symm.injective segments
  exact congrArg (Sigma.mk firstIndex) edges

variable (base : Definition55FullOneLayerCMolecule N ell)

private def entry (edge : base.1.data.incidence.Edge) :
    Σ index : Definition55ComponentLabel (definition55AmbientComponentCount base),
      ((definition55CanonicalIndexedComponentFamily base).component index).data.incidence.Edge :=
  ⟨definition510Equation527ComponentIndexOfEdge (definition55CanonicalIndexedComponentFamily base) edge,
    componentEdge base edge⟩

private theorem entry_injective : Function.Injective (entry base) := by
  intro first second equal
  let decode := fun indexed : Σ index : Definition55ComponentLabel (definition55AmbientComponentCount base),
      ((definition55CanonicalIndexedComponentFamily base).component index).data.incidence.Edge =>
    ((definition55Canonical_componentRestriction base indexed.1).edgeEquiv.symm indexed.2).1
  have read (edge : base.1.data.incidence.Edge) : decode (entry base edge) = edge := by
    dsimp only [decode, entry, componentEdge]
    rw [Equiv.symm_apply_apply]
  exact (read first).symm.trans ((congrArg decode equal).trans (read second))

/-- One actual component witness family supplies every original pair
context, retaining both original component edges and their complete pieces. -/
def canonicalOverlapContext
    (witnesses : (index : Definition55ComponentLabel (definition55AmbientComponentCount base)) →
      ActualMoleculeWitness hd positive Lambda Gamma tau
        ((definition55CanonicalIndexedComponentFamily base).component index) initial)
    (overlap : Definition510PossibleOverlap base) :
    EdgeContext hd positive Lambda Gamma tau (possibleOverlapMolecules base overlap) initial :=
  ⟨witnesses (entry base overlap.firstEdge).1, witnesses (entry base overlap.secondEdge).1⟩

/-- Actual contacts on the original edge carriers have no multiplicity at
one time and one physical pair. Both orientations are handled using the
original possible-overlap injection; no enumeration of schedules appears. -/
theorem possibleOverlap_eq_of_same_contact_time_pair
    (witnesses : (index : Definition55ComponentLabel (definition55AmbientComponentCount base)) →
      ActualMoleculeWitness hd positive Lambda Gamma tau
        ((definition55CanonicalIndexedComponentFamily base).component index) initial)
    (first second : Definition510PossibleOverlap base) (time : ℝ≥0)
    (firstContact : EdgePrecollisionAt (canonicalOverlapContext base witnesses first)
      (componentEdge base first.firstEdge) (componentEdge base first.secondEdge) time)
    (secondContact : EdgePrecollisionAt (canonicalOverlapContext base witnesses second)
      (componentEdge base second.firstEdge) (componentEdge base second.secondEdge) time)
    (samePair : Sym2.mk (base.1.particleLabel (base.1.data.incidence.lineOfEdge first.firstEdge))
        (base.1.particleLabel (base.1.data.incidence.lineOfEdge first.secondEdge)) =
      Sym2.mk (base.1.particleLabel (base.1.data.incidence.lineOfEdge second.firstEdge))
        (base.1.particleLabel (base.1.data.incidence.lineOfEdge second.secondEdge))) : first = second := by
  have edgeEq (firstEdge secondEdge : base.1.data.incidence.Edge)
      (firstMember : time ∈ ((witnesses (entry base firstEdge).1).reduction.segmentPieceEquiv
        ((componentMolecule base firstEdge).data.incidence.maximalOvSegmentOf
          (componentEdge base firstEdge))).1.times)
      (secondMember : time ∈ ((witnesses (entry base secondEdge).1).reduction.segmentPieceEquiv
        ((componentMolecule base secondEdge).data.incidence.maximalOvSegmentOf
          (componentEdge base secondEdge))).1.times)
      (labels : base.1.particleLabel (base.1.data.incidence.lineOfEdge firstEdge) =
        base.1.particleLabel (base.1.data.incidence.lineOfEdge secondEdge)) : firstEdge = secondEdge := by
    apply entry_injective base
    apply component_entry_eq (definition55CanonicalIndexedComponentFamily base) witnesses
      (entry base firstEdge) (entry base secondEdge) time firstMember secondMember
    exact (componentEdge_particleLabel base firstEdge).trans
      (labels.trans (componentEdge_particleLabel base secondEdge).symm)
  apply definition510PossibleOverlap_edgePair_injective base
  rcases Sym2.eq_iff.mp samePair with direct | swapped
  · exact Sym2.eq_iff.mpr (Or.inl
      ⟨edgeEq _ _ firstContact.2.1 secondContact.2.1 direct.1,
        edgeEq _ _ firstContact.2.2.1 secondContact.2.2.1 direct.2⟩)
  · exact Sym2.eq_iff.mpr (Or.inr
      ⟨edgeEq _ _ firstContact.2.1 secondContact.2.2.1 swapped.1,
        edgeEq _ _ firstContact.2.2.1 secondContact.2.1 swapped.2⟩)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological

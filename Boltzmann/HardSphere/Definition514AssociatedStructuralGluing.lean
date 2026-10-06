module

public import Boltzmann.HardSphere.Definition514ProjectedOverlapOccurrenceEmbedding

/-!
# Structural fields for reverse Definition 5.14 associated gluing

This file discharges two structure fields that are independent of the event
carrier assembly.  Canonical component restrictions preserve the shifted
physical layer window of every atom, and the already-glued maximal-piece
equivalence sends same-line ambient segments to one normalized ambient
particle.

Both statements use associated local time and therefore remain meaningful at
an arbitrary positive physical layer.  They apply to general Definition-5.7
F-molecules and do not discard overlap atoms.  Event correspondences,
incidence, parent order, and the complete reverse reduction remain separate;
no equation (5.59), equation (5.60), or Proposition 5.16 is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

/-- The shifted local-clock layer window of a component atom is exactly the
ambient shifted layer window of its canonically reassembled atom. -/
theorem definition514ComponentAssociatedLayerTimeWindow_eq
    (tau : ℝ≥0)
    (entry : Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.Atom) :
    associatedLayerTimeWindow M.1.data tau
        (M.1.data.layers.atomLayer
          (definition514ComponentAtomFamilyEquiv M Hprev entry)) =
      associatedLayerTimeWindow
        (definition514ComponentPart M Hprev entry.1).data tau
        ((definition514ComponentPart M Hprev entry.1).data.layers.atomLayer
          entry.2) := by
  rcases entry with ⟨part, atom⟩
  unfold associatedLayerTimeWindow
  rw [definition514ComponentAtomFamilyEquiv_atomLayer]
  cases part <;> rfl

/-- Parenthood of two atoms in one exact component is preserved and
reflected by the canonical component atom embedding. -/
theorem definition514ActualComponentRestriction_parent_iff
    (part : Option (Definition514SingleRoot M Hprev))
    (parent child :
      (definition514ComponentPart M Hprev part).data.incidence.Atom) :
    (definition514ComponentPart M Hprev part).data.incidence.Parent
        parent child ↔
      M.1.data.incidence.Parent
        (definition514ComponentAtomEmbedding M Hprev part parent)
        (definition514ComponentAtomEmbedding M Hprev part child) := by
  constructor
  · exact definition514ActualComponentRestriction_parent_source M Hprev part
  · intro hsource
    let restriction := definition514ActualComponentRestriction M Hprev part
    let sourceParent := restriction.atomEquiv.symm parent
    let sourceChild := restriction.atomEquiv.symm child
    have hsource' : M.1.data.incidence.Parent sourceParent.1 sourceChild.1 := by
      rw [definition514ActualComponentRestriction_atom_source M Hprev part
          parent,
        definition514ActualComponentRestriction_atom_source M Hprev part
          child]
      exact hsource
    rcases hsource' with ⟨edge, hedge⟩
    let retainedEdge := ComponentRestrictionConstruction.edgeOfEdgeAtRetainedAtom
      (definition514ActualComponentSet M Hprev part) sourceParent edge .bottom
        hedge.2.1
    refine ⟨restriction.edgeEquiv retainedEdge, ?_⟩
    have hretained : M.1.data.incidence.ParentVia retainedEdge.1
        sourceParent.1 sourceChild.1 := by
      change M.1.data.incidence.ParentVia edge sourceParent.1 sourceChild.1
      exact hedge
    have htarget :=
      (restriction.parentVia_iff retainedEdge sourceParent sourceChild).mpr
        hretained
    rw [restriction.atomEquiv.apply_symm_apply,
      restriction.atomEquiv.apply_symm_apply] at htarget
    exact htarget

variable {d : ℕ} {epsilon : ℝ}
    (layerWidth : PositiveLayerWidth)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (componentReductions :
      (part : Option (Definition514SingleRoot M Hprev)) →
        LabeledAssociatedTopologicalReduction
          (definition514ComponentPart M Hprev part).data epsilon
          (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
            (componentLabels part) trajectory)
          layerWidth.1 (componentLabels part))

/-- A component event time lies in the ambient shifted layer window of the
corresponding reassembled atom. -/
theorem definition514ComponentEventTime_mem_ambientAssociatedLayerWindow
    (entry : Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.Atom) :
    (componentReductions entry.1).reduction.events.eventTime entry.2 ∈
      associatedLayerTimeWindow M.1.data layerWidth.1
        (M.1.data.layers.atomLayer
          (definition514ComponentAtomFamilyEquiv M Hprev entry)) := by
  rw [definition514ComponentAssociatedLayerTimeWindow_eq M Hprev]
  exact (componentReductions entry.1).reduction.layer_time entry.2

/-- Same-line ambient source segments have the same physical particle under
the glued component segment--piece equivalence. -/
theorem definition514GlueLabeledAssociatedReduction_sameLine_sameParticle
    (first second : M.1.data.incidence.MaximalOvSegment)
    (hsame : first.BelongToSameLine second) :
    (definition514GlueLabeledAssociatedReductionSegmentPieceEquiv M Hprev
      layerWidth ambientLabels componentLabels trajectory componentReductions
        first).1.particle =
      (definition514GlueLabeledAssociatedReductionSegmentPieceEquiv M Hprev
        layerWidth ambientLabels componentLabels trajectory componentReductions
          second).1.particle := by
  rcases hsame with
    ⟨firstEdge, hfirstEdge, secondEdge, hsecondEdge, hline⟩
  have hfirst : first = M.1.data.incidence.maximalOvSegmentOf firstEdge :=
    M.1.data.incidence.eq_maximalOvSegmentOf_of_mem first hfirstEdge
  have hsecond : second = M.1.data.incidence.maximalOvSegmentOf secondEdge :=
    M.1.data.incidence.eq_maximalOvSegmentOf_of_mem second hsecondEdge
  rw [hfirst, hsecond]
  calc
    (definition514GlueLabeledAssociatedReductionSegmentPieceEquiv M Hprev
      layerWidth ambientLabels componentLabels trajectory componentReductions
        (M.1.data.incidence.maximalOvSegmentOf firstEdge)).1.particle =
        ambientLabels (M.1.data.incidence.lineOfEdge firstEdge) :=
      definition514GlueLabeledAssociatedReductionSegmentPieceEquiv_matchesLabels
        M Hprev layerWidth ambientLabels componentLabels trajectory
          componentReductions firstEdge
    _ = ambientLabels (M.1.data.incidence.lineOfEdge secondEdge) :=
      congrArg ambientLabels hline
    _ =
      (definition514GlueLabeledAssociatedReductionSegmentPieceEquiv M Hprev
        layerWidth ambientLabels componentLabels trajectory componentReductions
          (M.1.data.incidence.maximalOvSegmentOf secondEdge)).1.particle :=
      (definition514GlueLabeledAssociatedReductionSegmentPieceEquiv_matchesLabels
        M Hprev layerWidth ambientLabels componentLabels trajectory
          componentReductions secondEdge).symm

end

end Boltzmann.HardSphere

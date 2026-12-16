module

public import Boltzmann.Molecule.ComponentRestrictionPrecedes
public import Boltzmann.HardSphere.Definition514ArbitraryInputTransportComposition
public import Boltzmann.HardSphere.Definition514AssociatedOverlapIncidenceTransport

/-!
# Literal same-clock overlap order on the actual Definition-5.14 components

The printed order event in equation (5.10) splits over the exact residual
and single-root restrictions.  All local times are pullbacks of one supplied
ambient time function.  Sharing a maximal ov-segment is preserved as its full
existential incidence predicate, and actual segment incidence forces both
O-atoms into the same component slot.

No pre-collision times, partial dynamics, certified `Unit` order, or Penrose
operators are identified here.  In particular, this is the unconditional
incidence-and-clock logical splitting, not a physical equation-(5.59) claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal BigOperators

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

/-- The unchanged arbitrary-root exact-F molecule in its actual one-layer
wrapper, with no extra condition on the previous-label set. -/
def definition514ExactFAtRootOneLayerMolecule :
    Definition57OneLayerMolecule ell where
  molecule := M.1
  layer_positive := M.2.1.1
  lowestLayer_eq := M.2.1.2.1.1
  highestLayer_eq := M.2.1.2.1.2

/-- The exact layer-O-atom family equivalence, obtained solely from the
existing raw O-atom equivalence and the one-layer subtype equivalences. -/
def definition514ComponentLayerOverlapAtomFamilyEquiv :
    (Σ part : Option (Definition514SingleRoot M Hprev),
      Definition57LayerOAtom
        (definition514ActualComponentOneLayerMolecule M Hprev part)) ≃
      Definition57LayerOAtom (definition514ExactFAtRootOneLayerMolecule M) :=
  (Equiv.sigmaCongrRight fun part =>
      (definition514ActualComponentOneLayerMolecule M Hprev part).oAtomEquiv.symm
    ).trans ((definition514ComponentOverlapAtomFamilyEquiv M Hprev).trans
      (definition514ExactFAtRootOneLayerMolecule M).oAtomEquiv)

/-- Its raw O-atom is exactly the pre-existing actual component decoder. -/
theorem definition514ComponentLayerOverlapAtomFamilyEquiv_apply_val
    (entry : Σ part : Option (Definition514SingleRoot M Hprev),
      Definition57LayerOAtom
        (definition514ActualComponentOneLayerMolecule M Hprev part)) :
    (definition514ComponentLayerOverlapAtomFamilyEquiv M Hprev entry).1 =
      definition514ComponentOverlapAtomFamilyEquiv M Hprev
        ⟨entry.1, entry.2.1⟩ := rfl

private theorem segment_incident_iff
    (part : Option (Definition514SingleRoot M Hprev))
    (segment : (definition514ComponentPart M Hprev part).data.incidence.MaximalOvSegment)
    (atom : (definition514ComponentPart M Hprev part).data.incidence.OverlapAtom)
    (side : Side) :
    (definition514ComponentMaximalSegmentFamilyEquiv M Hprev ⟨part, segment⟩
      ).IncidentAtOnSide
        (definition514ComponentOverlapAtomFamilyEquiv M Hprev ⟨part, atom⟩).1 side ↔
      segment.IncidentAtOnSide atom.1 side := by
  constructor
  · intro hsource
    apply definition514ActualComponentRestriction_segment_incident_target
      M Hprev part segment atom.1 side
    simpa only [definition514ComponentMaximalSegmentFamilyEquiv_apply,
      definition514ComponentOverlapAtomFamilyEquiv_apply_val,
      definition514ComponentAtomFamilyEquiv_apply] using hsource
  · intro htarget
    have hsource := definition514ActualComponentRestriction_oSegment_incident_source
      M Hprev part segment atom side htarget
    change ((definition514ActualComponentRestriction M Hprev part
      ).cSkeletonEdgeEquivSelectedSource segment).1.IncidentAtOnSide
        ((definition514ActualComponentRestriction M Hprev part
          ).atomEquiv.symm atom.1).1 side at hsource
    rw [definition514ActualComponentRestriction_atom_source] at hsource
    simpa only [definition514ComponentMaximalSegmentFamilyEquiv_apply,
      definition514ComponentOverlapAtomFamilyEquiv_apply_val,
      definition514ComponentAtomFamilyEquiv_apply] using hsource

/-- Two actual O-atoms sharing a source maximal ov-segment necessarily
belong to the same residual/single-root slot. -/
theorem definition514ComponentLayerOverlapAtomPart_eq_of_share
    (first second : Σ part : Option (Definition514SingleRoot M Hprev),
      Definition57LayerOAtom
        (definition514ActualComponentOneLayerMolecule M Hprev part))
    (hshare : Definition57OAtomsShareMaximalOvSegment
      (definition514ExactFAtRootOneLayerMolecule M)
      (definition514ComponentLayerOverlapAtomFamilyEquiv M Hprev first)
      (definition514ComponentLayerOverlapAtomFamilyEquiv M Hprev second)) :
    first.1 = second.1 := by
  rcases hshare with ⟨segment, ⟨firstSide, hfirst⟩, ⟨secondSide, hsecond⟩⟩
  obtain ⟨entry, rfl⟩ :=
    (definition514ComponentMaximalSegmentFamilyEquiv M Hprev).surjective segment
  have hfirstPart := definition514OverlapAtomSegmentPart_eq_of_incidence M Hprev
    ⟨first.1, first.2.1⟩ entry firstSide hfirst
  have hsecondPart := definition514OverlapAtomSegmentPart_eq_of_incidence M Hprev
    ⟨second.1, second.2.1⟩ entry secondSide hsecond
  exact hfirstPart.symm.trans hsecondPart

/-- The complete existential shared-segment predicate is preserved and
reflected on O-atoms of one actual component. -/
theorem definition514ComponentLayerOverlapAtoms_share_iff
    (part : Option (Definition514SingleRoot M Hprev))
    (first second : Definition57LayerOAtom
      (definition514ActualComponentOneLayerMolecule M Hprev part)) :
    Definition57OAtomsShareMaximalOvSegment
        (definition514ActualComponentOneLayerMolecule M Hprev part) first second ↔
      Definition57OAtomsShareMaximalOvSegment
        (definition514ExactFAtRootOneLayerMolecule M)
        (definition514ComponentLayerOverlapAtomFamilyEquiv M Hprev ⟨part, first⟩)
        (definition514ComponentLayerOverlapAtomFamilyEquiv M Hprev ⟨part, second⟩) := by
  constructor
  · rintro ⟨segment, ⟨firstSide, hfirst⟩, ⟨secondSide, hsecond⟩⟩
    exact ⟨definition514ComponentMaximalSegmentFamilyEquiv M Hprev ⟨part, segment⟩,
      ⟨firstSide, (segment_incident_iff M Hprev part segment first.1 firstSide).mpr hfirst⟩,
      ⟨secondSide, (segment_incident_iff M Hprev part segment second.1 secondSide).mpr hsecond⟩⟩
  · rintro ⟨segment, ⟨firstSide, hfirst⟩, ⟨secondSide, hsecond⟩⟩
    obtain ⟨⟨segmentPart, localSegment⟩, rfl⟩ :=
      (definition514ComponentMaximalSegmentFamilyEquiv M Hprev).surjective segment
    have hpart : segmentPart = part :=
      definition514OverlapAtomSegmentPart_eq_of_incidence M Hprev
        ⟨part, first.1⟩ ⟨segmentPart, localSegment⟩ firstSide hfirst
    subst segmentPart
    exact ⟨localSegment,
      ⟨firstSide, (segment_incident_iff M Hprev part localSegment first.1 firstSide).mp hfirst⟩,
      ⟨secondSide, (segment_incident_iff M Hprev part localSegment second.1 secondSide).mp hsecond⟩⟩

/-- The actual layer-O-atom decoder preserves and reflects the original
strict parent-path convention, with no clock hypothesis. -/
theorem definition514ComponentLayerOverlapAtoms_precedes_iff
    (part : Option (Definition514SingleRoot M Hprev))
    (first second : Definition57LayerOAtom
      (definition514ActualComponentOneLayerMolecule M Hprev part)) :
    (definition514ComponentPart M Hprev part).data.incidence.Precedes
        first.1.1 second.1.1 ↔
      M.1.data.incidence.Precedes
        (definition514ComponentLayerOverlapAtomFamilyEquiv M Hprev ⟨part, first⟩).1.1
        (definition514ComponentLayerOverlapAtomFamilyEquiv M Hprev ⟨part, second⟩).1.1 := by
  have hprecedes := (definition514ActualComponentRestriction M Hprev part
    ).precedes_iff_source first.1.1 second.1.1
  rw [definition514ActualComponentRestriction_atom_source,
    definition514ActualComponentRestriction_atom_source] at hprecedes
  simpa only [definition514ComponentLayerOverlapAtomFamilyEquiv_apply_val,
    definition514ComponentOverlapAtomFamilyEquiv_apply_val,
    definition514ComponentAtomFamilyEquiv_apply] using hprecedes

/-- The literal equation-(5.10) order event splits unconditionally over the
actual Definition-5.14 components when every time is read from the SAME
ambient overlap-time function. -/
theorem definition514LiteralOverlapOrderEvent_iff_componentEvents
    (overlapTime : Definition57LayerOAtom
      (definition514ExactFAtRootOneLayerMolecule M) → ℝ≥0) :
    Definition57OverlapOrderEvent (definition514ExactFAtRootOneLayerMolecule M)
        overlapTime ↔
      ∀ part : Option (Definition514SingleRoot M Hprev),
        Definition57OverlapOrderEvent
          (definition514ActualComponentOneLayerMolecule M Hprev part)
          (fun atom => overlapTime
            (definition514ComponentLayerOverlapAtomFamilyEquiv M Hprev ⟨part, atom⟩)) := by
  constructor
  · intro horder part first second hprecedes hshare
    exact horder
      (definition514ComponentLayerOverlapAtomFamilyEquiv M Hprev ⟨part, first⟩)
      (definition514ComponentLayerOverlapAtomFamilyEquiv M Hprev ⟨part, second⟩)
      ((definition514ComponentLayerOverlapAtoms_precedes_iff
        M Hprev part first second).mp hprecedes)
      ((definition514ComponentLayerOverlapAtoms_share_iff
        M Hprev part first second).mp hshare)
  · intro horder first second hprecedes hshare
    obtain ⟨⟨firstPart, firstAtom⟩, rfl⟩ :=
      (definition514ComponentLayerOverlapAtomFamilyEquiv M Hprev).surjective first
    obtain ⟨⟨secondPart, secondAtom⟩, rfl⟩ :=
      (definition514ComponentLayerOverlapAtomFamilyEquiv M Hprev).surjective second
    have hpart : firstPart = secondPart :=
      definition514ComponentLayerOverlapAtomPart_eq_of_share M Hprev
        ⟨firstPart, firstAtom⟩ ⟨secondPart, secondAtom⟩ hshare
    subst secondPart
    exact horder firstPart firstAtom secondAtom
      ((definition514ComponentLayerOverlapAtoms_precedes_iff
        M Hprev firstPart firstAtom secondAtom).mpr hprecedes)
      ((definition514ComponentLayerOverlapAtoms_share_iff
        M Hprev firstPart firstAtom secondAtom).mpr hshare)

/-- Finite-product form of the same-clock literal order splitting. The
residual slot is retained even when its O-atom carrier is empty. -/
theorem definition514LiteralOverlapOrderIndicator_eq_prod_componentIndicators
    (overlapTime : Definition57LayerOAtom
      (definition514ExactFAtRootOneLayerMolecule M) → ℝ≥0) :
    definition57PropositionIndicator
        (Definition57OverlapOrderEvent (definition514ExactFAtRootOneLayerMolecule M)
          overlapTime) =
      ∏ part : Option (Definition514SingleRoot M Hprev),
        definition57PropositionIndicator
          (Definition57OverlapOrderEvent
            (definition514ActualComponentOneLayerMolecule M Hprev part)
            (fun atom => overlapTime
              (definition514ComponentLayerOverlapAtomFamilyEquiv M Hprev ⟨part, atom⟩))) := by
  simp only [definition57PropositionIndicator]
  rw [definition55_finiteIndicatorProduct_eq_indicator_forall]
  rw [definition514LiteralOverlapOrderEvent_iff_componentEvents M Hprev overlapTime]
  split_ifs <;> rfl

end

end Boltzmann.HardSphere

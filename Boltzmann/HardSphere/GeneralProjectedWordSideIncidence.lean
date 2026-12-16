module

public import Boltzmann.HardSphere.GeneralProjectedWordAtomIncidence
public import Boltzmann.Molecule.FiniteTouchOrderNaturality
public import Boltzmann.Molecule.PhysicalCollisionWordGapTimeCells

/-!
# Exact side-sensitive atom--edge incidence of general projected words

Locked source: arXiv:2408.07818v3, Definitions 3.1(1b)--(2),
3.5, 3.7--3.8 and 5.14. The actual word atoms are matched by their
original collision occurrences. The SAME previously constructed raw-edge
map retains each literal embedded physical particle and its gap rank.

The complete touch OrderIso preserves the exact sorted touching event at
every rank. This identifies incoming and outgoing gaps at the mapped atom,
and proves BOTH directions of EdgeAtAtomOnSide for either original side.
No ordered-pair orientation agreement, port alignment, local regularity,
terminal collision exclusion, or semantic oracle acceptance is assumed.

The source prescription may contain O-atoms. These are the two independently
constructed C-only strict collision words of its actual trajectory and
component projection, not an identification of the source O-owner with a
BASE restriction. This packet does not yet construct the port equivalence
or a full layered ComponentRestriction realization.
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
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (context : GeneralMoleculePrescriptionContext d M.1.data epsilon tau)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (z0 : Configuration d M.1.data.incidence.lineCount)
    (certificate : ModifiedDynamicsCertificate epsilon
      (generalMoleculePrescribedGoverningProperty context ambientLabels) z0)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query)

local notation "Projected" => definition514GeneralProjectedComponent_regularTrajectoryOn M Hprev
  context ambientLabels z0 certificate part componentLabels regular
local notation "LocalWord" => RegularTrajectoryOn.strictPastCollisionOrderedPairs Projected
local notation "AmbientWord" => regular.strictPastCollisionOrderedPairs
local notation "Embedding" => definition514ComponentIndexEmbedding M Hprev ambientLabels
  part componentLabels
local notation "Counts" => definition514GeneralProjectedComponentWord_touchCount M Hprev context
  ambientLabels z0 certificate part componentLabels regular
local notation "AtomEquiv" => definition514GeneralProjectedComponentWordAtomEquiv M Hprev
  context ambientLabels z0 certificate part componentLabels regular
local notation "EdgeEquiv" => definition514GeneralProjectedComponentWordEdgeEquiv M Hprev
  context ambientLabels z0 certificate part componentLabels regular

/-- The actual k-th touching atom maps to the actual k-th touching atom of
the SAME embedded particle, not to a cardinality-selected replacement. -/
theorem definition514GeneralProjectedComponentWordAtomEquiv_touchAtom
    (particle : Fin (definition514ComponentPart M Hprev part).data.incidence.lineCount)
    (index : Fin (physicalCollisionWordTouchCount LocalWord particle)) :
    ((AtomEquiv) (physicalCollisionWordTouchAtom LocalWord particle index)).1 =
      physicalCollisionWordTouchAtom AmbientWord ((Embedding) particle)
        (Fin.cast ((Counts) particle) index) := by
  have natural := orderEmbOfFin_orderIso
    (physicalCollisionWordTouches LocalWord particle)
    (physicalCollisionWordTouches AmbientWord ((Embedding) particle))
    (definition514GeneralProjectedComponentWordTouchOrderIso M Hprev context ambientLabels
      z0 certificate part componentLabels regular particle) ((Counts) particle) index
  calc
    _ = physicalCollisionWordAtomEquivIdentity AmbientWord
        (definition514GeneralProjectedComponentWordTouchOrderIso M Hprev context ambientLabels
          z0 certificate part componentLabels regular particle
          ⟨physicalCollisionWordTouchEvent LocalWord particle index,
            physicalCollisionWordTouchEvent_mem LocalWord particle index⟩).1 :=
      definition514GeneralProjectedComponentWordAtomEquiv_touch M Hprev context ambientLabels
        z0 certificate part componentLabels regular particle _
    _ = _ := congrArg (physicalCollisionWordAtomEquivIdentity AmbientWord) natural

/-- Exact incoming/outgoing incidence square for ALL actual raw atoms and
edges, using the SAME atom and edge equivalences. The side is unchanged. -/
theorem definition514GeneralProjectedComponentWord_edgeAtAtomOnSide_iff
    (atom : (physicalCollisionWordRawIncidence LocalWord).Atom)
    (edge : (physicalCollisionWordRawIncidence LocalWord).Edge) (side : Side) :
    (physicalCollisionWordRawIncidence AmbientWord).EdgeAtAtomOnSide
      ((AtomEquiv) atom).1 side ((EdgeEquiv) edge).1 ↔
      (physicalCollisionWordRawIncidence LocalWord).EdgeAtAtomOnSide atom side edge := by
  obtain ⟨event, rfl⟩ := (physicalCollisionWordAtomEquivIdentity LocalWord).surjective atom
  obtain ⟨⟨particle, gap⟩, rfl⟩ := (physicalCollisionWordEdgeEquivIdentity LocalWord).surjective edge
  change (physicalCollisionWordRawIncidence AmbientWord).EdgeAtAtomOnSide
    ((AtomEquiv) (physicalCollisionWordAtomEquivIdentity LocalWord event)).1 side
    ((EdgeEquiv) (physicalCollisionWordGapEdge LocalWord particle gap)).1 ↔
      (physicalCollisionWordRawIncidence LocalWord).EdgeAtAtomOnSide
        (physicalCollisionWordAtomEquivIdentity LocalWord event) side
        (physicalCollisionWordGapEdge LocalWord particle gap)
  rw [definition514GeneralProjectedComponentWordEdgeEquiv_gap]
  let ambientEvent := (physicalCollisionWordAtomEquivIdentity AmbientWord).symm
    ((AtomEquiv) (physicalCollisionWordAtomEquivIdentity LocalWord event)).1
  have recover : physicalCollisionWordAtomEquivIdentity AmbientWord ambientEvent =
      ((AtomEquiv) (physicalCollisionWordAtomEquivIdentity LocalWord event)).1 :=
    (physicalCollisionWordAtomEquivIdentity AmbientWord).apply_symm_apply _
  rw [← recover]
  rw [physicalCollisionWordRawIncidence_edgeAtAtomOnSide_gap_iff,
    physicalCollisionWordRawIncidence_edgeAtAtomOnSide_gap_iff]
  constructor
  · rintro ⟨ambientIndex, touchEq, rank⟩
    refine ⟨Fin.cast ((Counts) particle).symm ambientIndex, ?_, rank⟩
    apply (physicalCollisionWordAtomEquivIdentity LocalWord).injective
    apply (AtomEquiv).injective
    apply Subtype.ext
    change ((AtomEquiv) (physicalCollisionWordTouchAtom LocalWord particle
      (Fin.cast ((Counts) particle).symm ambientIndex))).1 = _
    rw [definition514GeneralProjectedComponentWordAtomEquiv_touchAtom]
    simp only [Fin.cast_cast, Fin.cast_refl, id_eq, physicalCollisionWordTouchAtom]
    rw [touchEq]
    exact recover
  · rintro ⟨localIndex, touchEq, rank⟩
    refine ⟨Fin.cast ((Counts) particle) localIndex, ?_, rank⟩
    apply (physicalCollisionWordAtomEquivIdentity AmbientWord).injective
    calc
      _ = ((AtomEquiv) (physicalCollisionWordTouchAtom LocalWord particle localIndex)).1 :=
        (definition514GeneralProjectedComponentWordAtomEquiv_touchAtom M Hprev context
          ambientLabels z0 certificate part componentLabels regular particle localIndex).symm
      _ = ((AtomEquiv) (physicalCollisionWordAtomEquivIdentity LocalWord event)).1 := by
        rw [physicalCollisionWordTouchAtom, touchEq]
      _ = _ := recover.symm

end

end Boltzmann.HardSphere

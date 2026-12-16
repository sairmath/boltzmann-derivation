module

public import Boltzmann.Molecule.Section15SelectedTimeOtherPairNullity
public import Boltzmann.HardSphere.BareModifiedFiniteHistoryCollisionWord
public import Boltzmann.Molecule.AssociatedReductionPhysicalNullImage

/-!
# Every finite actual modified event avoids every other radius contact AE

Source: arXiv:2408.07818v3, Definitions 3.7 and 3.15 and Appendix A,
printed pages 27, 29--30 and 187--188. The actual incoming event state is
read through its real free-clock chart and an unrestricted genuine finite
word. Its selected contact time is the original actual event time. The
joint other-pair nullity therefore excludes both shared and DISJOINT
contacts, including contacts a modified rule would ignore.

ONE initial AE quantifier precedes ALL governing properties, supplied
certificates, finite events and physical pairs. No E trigger, measurable
trajectory selection, all-time exceptional-set union, molecular source
or newly assumed Alexander conclusion is used. This does not construct
a certificate, and makes no assertion on exceptional initial states.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open HardSphere Classical MeasureTheory Set
open scoped NNReal

noncomputable section

/-- Every OTHER unordered pair lacks radius contact at every actual finite
modified event, uniformly even over the governing property and certificate. -/
theorem section15_ae_bareModified_allFiniteEvents_noOtherContact
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ initial : Configuration d M.lineCount ∂volume,
      ∀ (Pro : ModifiedGoverningProperty d M.lineCount epsilon)
        (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
        (time : ℝ≥0) (_regular : RegularTrajectoryOn epsilon certificate.trajectory time)
        (first second : Fin M.lineCount) (normal : Velocity d),
        CollisionAtPair epsilon certificate.trajectory time first second normal →
        ∀ left right : Fin M.lineCount, left ≠ right →
          Sym2.mk left right ≠ Sym2.mk first second →
          dist (position (certificate.trajectory time left))
            (position (certificate.trajectory time right)) ≠ epsilon := by
  let labels : NormalizedLineLabeling M := Identity.equivFin
  have generic := (measurePreserving_definition73PhysicalLineClockMeasurableEquiv
    (d := d) labels 0).quasiMeasurePreserving.ae
      (section15_ae_allWords_noOtherPairContact (M := M) hd he)
  filter_upwards [generic] with initial allWords
  intro Pro certificate time regular first second normal collision left right different other contact
  obtain ⟨word, _length, admitted, output⟩ :=
    certificate.physicalQuery_unrestrictedCollisionWord_of_regularTrajectoryOn labels time regular
  have initialChart : definition73PhysicalLineClockMeasurableEquiv labels 0 initial =
      (fun line => initial (labels line)) := by
    funext line
    change Kinetic.freeTransport (-0) (initial (labels line)) = _
    rw [neg_zero, Kinetic.freeTransport_zero]
  have source : definition73PhysicalLineClockMeasurableEquiv labels 0 initial ∈
      (definition73ActualCollisionWordBranch he word).source := by
    rw [initialChart]
    exact admitted
  have firstSecond : labels.symm first ≠ labels.symm second :=
    fun equal => collision.discontinuities.distinct (labels.symm.injective equal)
  have leftRight : labels.symm left ≠ labels.symm right :=
    fun equal => different (labels.symm.injective equal)
  have otherLines : Sym2.mk (labels.symm left) (labels.symm right) ≠
      Sym2.mk (labels.symm first) (labels.symm second) := by
    intro equal
    apply other
    have mapped := congrArg (Sym2.map labels) equal
    simpa only [Sym2.map_mk, Equiv.apply_symm_apply] using mapped
  have outside := allWords word source (labels.symm first) (labels.symm second)
    (labels.symm left) (labels.symm right) firstSecond leftRight otherLines
  rw [initialChart, output] at outside
  let phases := definition73PhysicalLineClockMeasurableEquiv
    labels (time : ℝ) (certificate.trajectory time)
  have reader (line : M.Line) : certificate.trajectory time (labels line) =
      Kinetic.freeTransport (time : ℝ) (phases line) := by
    change certificate.trajectory time (labels line) =
      Kinetic.freeTransport (time : ℝ)
        (Kinetic.freeTransport (-(time : ℝ)) (certificate.trajectory time (labels line)))
    rw [← Kinetic.freeTransport_add, add_neg_cancel, Kinetic.freeTransport_zero]
  have collisionInLabels : CollisionAtPair epsilon certificate.trajectory time
      (labels (labels.symm first)) (labels (labels.symm second)) normal := by
    simpa only [Equiv.apply_symm_apply] using collision
  obtain ⟨_domain, selected, _outgoing⟩ :=
    actualCollision_selectedTime_and_twoLineUpdate_rightGerm he certificate.admissible
      labels phases collisionInLabels reader
  apply outside
  change dist
      (Kinetic.freeTransport (definition73ActualCollisionContactTime epsilon
        (phases (labels.symm first), phases (labels.symm second))) (phases (labels.symm left))).1
      (Kinetic.freeTransport (definition73ActualCollisionContactTime epsilon
        (phases (labels.symm first), phases (labels.symm second))) (phases (labels.symm right))).1 =
          epsilon
  rw [selected, ← reader, ← reader, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact contact

end

end Boltzmann.Molecule

module

public import Boltzmann.Molecule.ODeletionAtomLineTransport
public import Boltzmann.HardSphere.Definition514AssociatedAtomCarrierGluing
public import Boltzmann.HardSphere.ModifiedDynamics

/-!
# No cross-component collisions for the general molecule prescription

The last paragraph of Definition 3.17 defines the prescription of a molecule
with O-atoms through an actual complete O-deletion. Every enabled target
C-atom is incident to the two participating target lines. The actual
deletion pulls this incidence back to a source C-atom on the two original
lines, which must belong to the same ORIGINAL Definition-5.14 slot.

The governing property below is the existing general prescription. Its
particle-count transport is eliminated by equality induction, and its
normalized labels are transported by the actual deletion line equivalence.
No source C-molecule assumption, new labeling, or Definition-5.14
decomposition of the terminal C-molecule is substituted.

Consequently an existing certified general-prescribed trajectory has no
collision across two different original component slots. This does not
construct a context, reduction oracle, or dynamics certificate. No oracle
restriction law, trajectory restriction identity, flow conjugacy, or full
Penrose factorization is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal

noncomputable section

private theorem reindexProperty_false_on_pair
    {d N K : ℕ} {epsilon : ℝ} (h : N = K)
    (property : ModifiedGoverningProperty d K epsilon)
    (first second : Fin N) (hne : first ≠ second)
    (hfalse : ∀ (terminal : ℝ≥0)
      (history : AdmissibleHistory d K epsilon terminal),
      property terminal history
        (distinctParticlePair (finCongr h first) (finCongr h second)
          ((finCongr h).injective.ne hne)) = false)
    (terminal : ℝ≥0)
    (history : AdmissibleHistory d N epsilon terminal) :
    reindexGoverningPropertyParticleCount h property terminal history
      (distinctParticlePair first second hne) = false := by
  cases h
  exact hfalse terminal history

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

/-- An actual complete deletion cannot create a common C-atom between
lines belonging to two different ORIGINAL Definition-5.14 component slots. -/
theorem definition514AllODeletion_no_commonCAtom_between_components
    {target : MoleculeData} (deletion : AllODeletion M.1.data target)
    (firstPart secondPart : Option (Definition514SingleRoot M Hprev))
    (hne : firstPart ≠ secondPart)
    (first : (definition514ComponentPart M Hprev firstPart).data.incidence.Line)
    (second : (definition514ComponentPart M Hprev secondPart).data.incidence.Line)
    (atom : target.incidence.CAtom) :
    ¬ (target.incidence.AtomOnLine atom.1
          (deletion.lineEquiv
            (definition514ComponentLineEmbedding M Hprev firstPart first)) ∧
        target.incidence.AtomOnLine atom.1
          (deletion.lineEquiv
            (definition514ComponentLineEmbedding M Hprev secondPart second))) := by
  rintro ⟨hfirst, hsecond⟩
  have firstSource := (deletion.cAtomOnLine_pullback_iff atom
    (deletion.lineEquiv
      (definition514ComponentLineEmbedding M Hprev firstPart first))).mp hfirst
  have secondSource := (deletion.cAtomOnLine_pullback_iff atom
    (deletion.lineEquiv
      (definition514ComponentLineEmbedding M Hprev secondPart second))).mp hsecond
  simp only [Equiv.symm_apply_apply] at firstSource secondSource
  obtain ⟨firstAtom, hfirstAtom⟩ :=
    (definition514AtomRange_iff_incident_lineSupport M Hprev firstPart _ _
      firstSource).mpr ⟨first, rfl⟩
  obtain ⟨secondAtom, hsecondAtom⟩ :=
    (definition514AtomRange_iff_incident_lineSupport M Hprev secondPart _ _
      secondSource).mpr ⟨second, rfl⟩
  have firstOwner := definition514ComponentAtomEmbedding_owner_mem
    M Hprev firstPart firstAtom
  have secondOwner := definition514ComponentAtomEmbedding_owner_mem
    M Hprev secondPart secondAtom
  rw [hfirstAtom] at firstOwner
  rw [hsecondAtom] at secondOwner
  exact hne (definition514ActualComponentSet_owner_unique
    M Hprev firstOwner secondOwner)

/-- The ACTUAL general prescribed governing property is false between
different original component slots, for every selected target oracle view
and every admissible source history. The source may contain O-atoms. -/
theorem definition514GeneralMoleculePrescribedProperty_false_between_components
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (context : GeneralMoleculePrescriptionContext d M.1.data epsilon tau)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (firstPart secondPart : Option (Definition514SingleRoot M Hprev))
    (hne : firstPart ≠ secondPart)
    (first : (definition514ComponentPart M Hprev firstPart).data.incidence.Line)
    (second : (definition514ComponentPart M Hprev secondPart).data.incidence.Line)
    (terminal : ℝ≥0)
    (history : AdmissibleHistory d M.1.data.incidence.lineCount epsilon terminal) :
    generalMoleculePrescribedGoverningProperty context ambientLabels terminal history
        (distinctParticlePair
          (ambientLabels (definition514ComponentLineEmbedding M Hprev firstPart first))
          (ambientLabels (definition514ComponentLineEmbedding M Hprev secondPart second))
          (ambientLabels.injective.ne
            (by
              intro heq
              exact hne (congrArg Sigma.fst
                ((definition514ComponentLinesEquiv M Hprev).injective heq))))) =
      false := by
  let deletion := context.deleted.deletion
  let targetLabels := deletion.transportNormalizedLineLabeling ambientLabels
  have labelFirst : targetLabels
      (deletion.lineEquiv
        (definition514ComponentLineEmbedding M Hprev firstPart first)) =
        finCongr deletion.lineCount_eq
          (ambientLabels
            (definition514ComponentLineEmbedding M Hprev firstPart first)) := by
    simp only [targetLabels, AllODeletion.transportNormalizedLineLabeling,
      Equiv.trans_apply, Equiv.symm_apply_apply]
  have labelSecond : targetLabels
      (deletion.lineEquiv
        (definition514ComponentLineEmbedding M Hprev secondPart second)) =
        finCongr deletion.lineCount_eq
          (ambientLabels
            (definition514ComponentLineEmbedding M Hprev secondPart second)) := by
    simp only [targetLabels, AllODeletion.transportNormalizedLineLabeling,
      Equiv.trans_apply, Equiv.symm_apply_apply]
  unfold generalMoleculePrescribedGoverningProperty
  apply reindexProperty_false_on_pair
  intro targetTime targetHistory
  unfold moleculePrescribedGoverningProperty
  simp only [decide_eq_false_iff_not]
  cases hview : context.targetContext.reductionOracle.view targetTime targetHistory with
  | outsideAmbient => exact id
  | submolecule completed =>
      rintro ⟨atom, henabled, u, v, hpair, hu, hv⟩
      change Sym2.mk
          (finCongr deletion.lineCount_eq
            (ambientLabels
              (definition514ComponentLineEmbedding M Hprev firstPart first)))
          (finCongr deletion.lineCount_eq
            (ambientLabels
              (definition514ComponentLineEmbedding M Hprev secondPart second))) =
        Sym2.mk (targetLabels u) (targetLabels v) at hpair
      rw [← labelFirst, ← labelSecond] at hpair
      have hlines := Sym2.eq_iff.mp hpair
      simp only [targetLabels.injective.eq_iff] at hlines
      have hnot := definition514AllODeletion_no_commonCAtom_between_components
        M Hprev deletion firstPart secondPart hne first second ⟨atom, henabled.1⟩
      rcases hlines with ⟨hfirst, hsecond⟩ | ⟨hfirst, hsecond⟩
      · apply hnot
        constructor
        · simpa only [hfirst] using hu
        · simpa only [hsecond] using hv
      · apply hnot
        constructor
        · simpa only [hfirst] using hv
        · simpa only [hsecond] using hu

/-- Every actual general-prescribed certificate excludes unordered
collisions between distinct ORIGINAL residual/single-root component slots. -/
theorem definition514GeneralPrescription_noCrossComponentParticlePairCollision
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (context : GeneralMoleculePrescriptionContext d M.1.data epsilon tau)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (z0 : Configuration d M.1.data.incidence.lineCount)
    (certificate : ModifiedDynamicsCertificate epsilon
      (generalMoleculePrescribedGoverningProperty context ambientLabels) z0)
    (firstPart secondPart : Option (Definition514SingleRoot M Hprev))
    (hne : firstPart ≠ secondPart)
    (first : (definition514ComponentPart M Hprev firstPart).data.incidence.Line)
    (second : (definition514ComponentPart M Hprev secondPart).data.incidence.Line)
    (terminal : ℝ≥0) :
    ¬ ParticlePairCollisionAt epsilon certificate.trajectory terminal
      (distinctParticlePair
        (ambientLabels (definition514ComponentLineEmbedding M Hprev firstPart first))
        (ambientLabels (definition514ComponentLineEmbedding M Hprev secondPart second))
        (ambientLabels.injective.ne
          (by
            intro heq
            exact hne (congrArg Sigma.fst
              ((definition514ComponentLinesEquiv M Hprev).injective heq))))) := by
  apply certificate.not_pairCollision_of_property_false
  exact definition514GeneralMoleculePrescribedProperty_false_between_components
    M Hprev context ambientLabels firstPart secondPart hne first second terminal
      (certificate.history terminal)

/-- Ordered physical-label form of the same no-cross-collision theorem,
without restricting the source to a C-molecule. -/
theorem definition514GeneralPrescription_noCrossComponentCollisionAtPair
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (context : GeneralMoleculePrescriptionContext d M.1.data epsilon tau)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (z0 : Configuration d M.1.data.incidence.lineCount)
    (certificate : ModifiedDynamicsCertificate epsilon
      (generalMoleculePrescribedGoverningProperty context ambientLabels) z0)
    (firstPart secondPart : Option (Definition514SingleRoot M Hprev))
    (hne : firstPart ≠ secondPart)
    (first : (definition514ComponentPart M Hprev firstPart).data.incidence.Line)
    (second : (definition514ComponentPart M Hprev secondPart).data.incidence.Line)
    (terminal : ℝ≥0) :
    ¬ ∃ omega : Velocity d,
      CollisionAtPair epsilon certificate.trajectory terminal
        (ambientLabels (definition514ComponentLineEmbedding M Hprev firstPart first))
        (ambientLabels (definition514ComponentLineEmbedding M Hprev secondPart second))
        omega := by
  let hline :
      ambientLabels (definition514ComponentLineEmbedding M Hprev firstPart first) ≠
        ambientLabels (definition514ComponentLineEmbedding M Hprev secondPart second) :=
    ambientLabels.injective.ne (by
      intro heq
      exact hne (congrArg Sigma.fst
        ((definition514ComponentLinesEquiv M Hprev).injective heq)))
  rw [← particlePairCollisionAt_distinctParticlePair_iff hline]
  exact definition514GeneralPrescription_noCrossComponentParticlePairCollision
    M Hprev context ambientLabels z0 certificate firstPart secondPart hne first second terminal

end

end Boltzmann.HardSphere

module

public import Boltzmann.HardSphere.Definition514ReductionSplitGlue
public import Boltzmann.HardSphere.ModifiedDynamics

/-!
# No realized collisions between distinct Definition 5.14 components

The reduction-splitting module proves that the actual prescribed finite gate is false for a pair of
lines belonging to two different residual/single component slots.  A genuine
`ModifiedDynamicsCertificate` identifies realized pair collisions with the
pre-collisional condition together with that same governing Boolean.  Hence a
certified molecule-prescribed trajectory has no collision between distinct
actual component slots at any time.

This is an exact physical consequence for an existing certified trajectory.
It does not construct a certificate, local component trajectories, a
history-local restriction oracle, or a Penrose-operator factorization, and it
does not prove (5.59) or Proposition 5.16.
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

/-- The molecule-prescribed governing Boolean is false on every physical
pair whose two decoded lines belong to different actual component slots. -/
theorem definition514MoleculePrescribedProperty_false_between_components
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (context : CMoleculePrescriptionContext d M.1.data epsilon tau)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (firstPart secondPart : Option (Definition514SingleRoot M Hprev))
    (hne : firstPart ≠ secondPart)
    (first : (definition514ComponentPart M Hprev firstPart).data.incidence.Line)
    (second : (definition514ComponentPart M Hprev secondPart).data.incidence.Line)
    (terminal : ℝ≥0)
    (history : AdmissibleHistory d M.1.data.incidence.lineCount epsilon terminal) :
    moleculePrescribedGoverningProperty context ambientLabels terminal history
        (distinctParticlePair
          (ambientLabels (definition514ComponentLineEmbedding M Hprev firstPart first))
          (ambientLabels (definition514ComponentLineEmbedding M Hprev secondPart second))
          (ambientLabels.injective.ne
            (by
              intro heq
              exact hne (congrArg Sigma.fst
                ((definition514ComponentLinesEquiv M Hprev).injective heq))))) =
      false := by
  unfold moleculePrescribedGoverningProperty
  simp only [decide_eq_false_iff_not]
  exact definition514PrefixGate_false_between_components M Hprev ambientLabels
    firstPart secondPart hne first second (context.reductionOracle.view terminal history)

/-- An actual certified molecule-prescribed trajectory has no unordered
collision between two distinct component slots at any time. -/
theorem definition514NoCrossComponentParticlePairCollision
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (context : CMoleculePrescriptionContext d M.1.data epsilon tau)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (z0 : Configuration d M.1.data.incidence.lineCount)
    (certificate : ModifiedDynamicsCertificate epsilon
      (moleculePrescribedGoverningProperty context ambientLabels) z0)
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
  exact definition514MoleculePrescribedProperty_false_between_components
    M Hprev context ambientLabels firstPart secondPart hne first second terminal
      (certificate.history terminal)

/-- Ordered-label form: no collision normal exists between lines from two
different actual component slots. -/
theorem definition514NoCrossComponentCollisionAtPair
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (context : CMoleculePrescriptionContext d M.1.data epsilon tau)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (z0 : Configuration d M.1.data.incidence.lineCount)
    (certificate : ModifiedDynamicsCertificate epsilon
      (moleculePrescribedGoverningProperty context ambientLabels) z0)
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
  exact definition514NoCrossComponentParticlePairCollision M Hprev context
    ambientLabels z0 certificate firstPart secondPart hne first second terminal

/-- Every realized collision of a genuine molecule-prescribed certificate is
internal to one actual residual/single component. -/
theorem definition514CollisionAtPair_internal_to_component
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (context : CMoleculePrescriptionContext d M.1.data epsilon tau)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (z0 : Configuration d M.1.data.incidence.lineCount)
    (certificate : ModifiedDynamicsCertificate epsilon
      (moleculePrescribedGoverningProperty context ambientLabels) z0)
    (terminal : ℝ≥0) (i j : Fin M.1.data.incidence.lineCount)
    (omega : Velocity d)
    (hcollision : CollisionAtPair epsilon certificate.trajectory terminal i j omega) :
    ∃ (part : Option (Definition514SingleRoot M Hprev))
      (first second : (definition514ComponentPart M Hprev part).data.incidence.Line),
      ambientLabels (definition514ComponentLineEmbedding M Hprev part first) = i ∧
      ambientLabels (definition514ComponentLineEmbedding M Hprev part second) = j ∧
      first ≠ second := by
  obtain ⟨firstPart, first, hfirst⟩ := definition514ComponentLineSupport_cover
    M Hprev (ambientLabels.symm i)
  obtain ⟨secondPart, second, hsecond⟩ := definition514ComponentLineSupport_cover
    M Hprev (ambientLabels.symm j)
  have hfirstIndex :
      ambientLabels (definition514ComponentLineEmbedding M Hprev firstPart first) = i :=
    (congrArg ambientLabels hfirst).trans (ambientLabels.apply_symm_apply i)
  have hsecondIndex :
      ambientLabels (definition514ComponentLineEmbedding M Hprev secondPart second) = j :=
    (congrArg ambientLabels hsecond).trans (ambientLabels.apply_symm_apply j)
  have hparts : firstPart = secondPart := by
    by_contra hne
    have hno := definition514NoCrossComponentCollisionAtPair M Hprev context
      ambientLabels z0 certificate firstPart secondPart hne first second terminal
    apply hno
    refine ⟨omega, ?_⟩
    simpa only [hfirstIndex, hsecondIndex] using hcollision
  subst secondPart
  have hlocal : first ≠ second := by
    intro heq
    apply hcollision.precollisional.1
    rw [← hfirstIndex, ← hsecondIndex, heq]
  exact ⟨firstPart, first, second, hfirstIndex, hsecondIndex, hlocal⟩

end

end Boltzmann.HardSphere

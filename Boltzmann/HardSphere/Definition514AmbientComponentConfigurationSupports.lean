module

public import Boltzmann.HardSphere.Definition514CanonicalComponentRegularity
public import Boltzmann.HardSphere.ExactPenroseEquation529

/-!
# Actual ambient component supports for Definition 5.14

The residual and inherited-label single components share the index
`Option (Definition514SingleRoot M Hprev)`. Their supports are the ranges
of the canonical component line decoder. We transport these same supports to
the literal one-based ambient carrier and expose the exact restricted-coordinate
equivalence and the pointwise lift of multiplication.

No normalized exact-T operator is substituted for an inherited component.
There is no flow/reduction locality, operator factorization, (5.59), or
Proposition 5.16 assertion. An empty residual is still a component slot:
multiplication on its empty configuration need not be the identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction
open Classical

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

/-- Both branch decoders are exactly the canonical inverse on the corresponding
sum/sigma branch. -/
theorem definition514ComponentLineEmbedding_branches :
    (∀ line, definition514ComponentLineEmbedding M Hprev none line =
      (definition514LineEquivResidualAndSingleComponents M Hprev).symm
        (Sum.inl line)) ∧
    (∀ root line, definition514ComponentLineEmbedding M Hprev (some root) line =
      (definition514LineEquivResidualAndSingleComponents M Hprev).symm
        (Sum.inr ⟨root, line⟩)) :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

/-- Actual inherited physical labels are preserved, independently of any
normalized configuration charts subsequently chosen. -/
theorem definition514ComponentLineEmbedding_label
    (part : Option (Definition514SingleRoot M Hprev))
    (line : (definition514ComponentPart M Hprev part).data.incidence.Line) :
    M.1.labels (definition514ComponentLineEmbedding M Hprev part line) =
      (definition514ComponentPart M Hprev part).labels line := by
  cases part with
  | none =>
    exact definition514LineEquivResidualAndSingleComponents_symm_label
      M Hprev (Sum.inl line)
  | some root =>
    exact definition514LineEquivResidualAndSingleComponents_symm_label
      M Hprev (Sum.inr ⟨root, line⟩)

/-- Different component slots have disjoint original-line supports. -/
theorem definition514ComponentLineSupport_disjoint
    {first second : Option (Definition514SingleRoot M Hprev)}
    (hne : first ≠ second) :
    Disjoint (definition514ComponentLineSupport M Hprev first)
      (definition514ComponentLineSupport M Hprev second) := by
  apply Set.disjoint_left.mpr
  rintro line ⟨x, hx⟩ ⟨y, hy⟩
  exact hne (congrArg Sigma.fst
    ((definition514ComponentLinesEquiv M Hprev).injective (hx.trans hy.symm)))

/-- Every original raw line is covered, including atom-free lines and
the cases of an empty residual or no discarded components. -/
theorem definition514ComponentLineSupport_cover (line : M.1.data.incidence.Line) :
    ∃ part, line ∈ definition514ComponentLineSupport M Hprev part := by
  let entry := (definition514ComponentLinesEquiv M Hprev).symm line
  exact ⟨entry.1, entry.2,
    (definition514ComponentLinesEquiv M Hprev).apply_symm_apply line⟩

variable (ambientLabels : NormalizedLineLabeling M.1.data.incidence)

private def ambientLabelEquiv : M.1.data.incidence.Line ≃
    Definition46ParticleLabel M.1.data.incidence.lineCount :=
  ambientLabels.trans (definition46ParticleLabelEquivFin
    M.1.data.incidence.lineCount).symm

/-- The same actual component support on the literal one-based ambient
carrier `[N]`, through the specified normalized ambient chart. -/
def definition514ComponentParticleSubset
    (part : Option (Definition514SingleRoot M Hprev)) :
    Definition51ParticleSubset M.1.data.incidence.lineCount :=
  Finset.univ.image (fun line => ambientLabelEquiv M ambientLabels
    (definition514ComponentLineEmbedding M Hprev part line))

/-- Disjointness is retained by the explicit ambient coordinate chart. -/
theorem definition514ComponentParticleSubset_disjoint
    {first second : Option (Definition514SingleRoot M Hprev)}
    (hne : first ≠ second) :
    Disjoint (definition514ComponentParticleSubset M Hprev ambientLabels first)
      (definition514ComponentParticleSubset M Hprev ambientLabels second) := by
  apply Finset.disjoint_left.mpr
  intro label hfirst hsecond
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hfirst
  obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hsecond
  have hline := (ambientLabelEquiv M ambientLabels).injective (hx.trans hy.symm)
  exact hne (congrArg Sigma.fst
    ((definition514ComponentLinesEquiv M Hprev).injective hline))

/-- Every normalized ambient particle belongs to an actual component. -/
theorem definition514ComponentParticleSubset_cover
    (label : Definition46ParticleLabel M.1.data.incidence.lineCount) :
    ∃ part, label ∈ definition514ComponentParticleSubset M Hprev ambientLabels part := by
  obtain ⟨part, line, hline⟩ := definition514ComponentLineSupport_cover M Hprev
    ((ambientLabelEquiv M ambientLabels).symm label)
  refine ⟨part, Finset.mem_image.mpr ⟨line, Finset.mem_univ _, ?_⟩⟩
  exact (congrArg (ambientLabelEquiv M ambientLabels) hline).trans
    ((ambientLabelEquiv M ambientLabels).apply_symm_apply label)

/-- The actual component line carrier is exactly the corresponding ambient
support subtype; the forward value is the literal decoder followed by the
specified one-based chart. -/
def definition514ComponentLineEquivSubset
    (part : Option (Definition514SingleRoot M Hprev)) :
    (definition514ComponentPart M Hprev part).data.incidence.Line ≃
      Definition51SubsetLabel
        (definition514ComponentParticleSubset M Hprev ambientLabels part) :=
  Equiv.ofBijective
    (fun line => ⟨ambientLabelEquiv M ambientLabels
      (definition514ComponentLineEmbedding M Hprev part line),
        Finset.mem_image.mpr ⟨line, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h => (definition514ComponentLineEmbedding M Hprev part).injective
      ((ambientLabelEquiv M ambientLabels).injective (congrArg Subtype.val h)),
      by
        intro label
        obtain ⟨line, _, hline⟩ := Finset.mem_image.mp label.2
        exact ⟨line, Subtype.ext hline⟩⟩

/-- A component's normalized configuration is explicitly equivalent to its
own ambient restricted configuration. The molecule's inherited labels remain
unchanged; `componentLabels` is solely a configuration chart. -/
def definition514ComponentConfigurationEquiv (d : ℕ)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence) :
    Configuration d (definition514ComponentPart M Hprev part).data.incidence.lineCount ≃
      Definition51PartialConfiguration d
        (definition514ComponentParticleSubset M Hprev ambientLabels part) :=
  (finiteLabelConfigurationEquiv (d := d) componentLabels).symm.trans
    (Equiv.arrowCongr (definition514ComponentLineEquivSubset M Hprev ambientLabels part)
      (Equiv.refl (PhasePoint d)))

/-- Restriction followed by inverse component coordinates reads the SAME
ambient raw line, with the explicit normalized/one-based representation. -/
theorem definition514ComponentConfigurationEquiv_symm_restrict_apply (d : ℕ)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (z : Definition51FullConfiguration d M.1.data.incidence.lineCount)
    (i : Fin (definition514ComponentPart M Hprev part).data.incidence.lineCount) :
    (definition514ComponentConfigurationEquiv M Hprev ambientLabels d part
      componentLabels).symm
        (definition51RestrictConfiguration
          (definition514ComponentParticleSubset M Hprev ambientLabels part) z) i =
      z ((definition46ParticleLabelEquivFin M.1.data.incidence.lineCount).symm
        (ambientLabels (definition514ComponentLineEmbedding M Hprev part
          (componentLabels.symm i)))) :=
  rfl

/-- Lifted multiplication on an ACTUAL component support. This is only the
algebra of freezing complementary coordinates, not factorization of any
physical flow or Penrose operator. In particular, an empty residual's
multiplier is not silently replaced by one. -/
theorem definition514_liftedComponentMultiplication_apply (d : ℕ)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (multiplier : Configuration d
      (definition514ComponentPart M Hprev part).data.incidence.lineCount → ℝ)
    (f : Definition51FullConfiguration d M.1.data.incidence.lineCount → ℝ)
    (z : Definition51FullConfiguration d M.1.data.incidence.lineCount) :
    let subset := definition514ComponentParticleSubset M Hprev ambientLabels part
    let e := definition514ComponentConfigurationEquiv M Hprev ambientLabels d part
      componentLabels
    Definition510Equation529RetainedBoundary.liftPartialLinearOperator subset
      (definition57ConjugateLinearOperator e
        (definition57MultiplicationOperator multiplier)) f z =
      multiplier (fun i => z
        ((definition46ParticleLabelEquivFin M.1.data.incidence.lineCount).symm
          (ambientLabels (definition514ComponentLineEmbedding M Hprev part
            (componentLabels.symm i))))) * f z := by
  intro subset e
  change multiplier (e.symm (definition51RestrictConfiguration subset z)) *
      f (definition51MergeConfiguration subset
        (e (e.symm (definition51RestrictConfiguration subset z)))
        (definition51RestrictComplementConfiguration subset z)) = _
  rw [e.apply_symm_apply, definition51Merge_restrictConfiguration]
  rfl

/-- The same lifted multiplication written on the original zero-based
normalized configuration, using the existing one-based/full equivalence. -/
theorem definition514_liftedComponentMultiplication_normalized_apply (d : ℕ)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (multiplier : Configuration d
      (definition514ComponentPart M Hprev part).data.incidence.lineCount → ℝ)
    (f : Configuration d M.1.data.incidence.lineCount → ℝ)
    (z : Configuration d M.1.data.incidence.lineCount) :
    let subset := definition514ComponentParticleSubset M Hprev ambientLabels part
    let e := definition514ComponentConfigurationEquiv M Hprev ambientLabels d part
      componentLabels
    let lifted := Definition510Equation529RetainedBoundary.liftPartialLinearOperator subset
      (definition57ConjugateLinearOperator e (definition57MultiplicationOperator multiplier))
    definition57ConjugateLinearOperator
      (definition51FullConfigurationEquiv d M.1.data.incidence.lineCount) lifted f z =
      multiplier (fun i => z (ambientLabels
        (definition514ComponentLineEmbedding M Hprev part (componentLabels.symm i)))) *
        f z := by
  intro subset e lifted
  rw [definition57ConjugateLinearOperator_apply]
  change Definition510Equation529RetainedBoundary.liftPartialLinearOperator subset
    (definition57ConjugateLinearOperator e (definition57MultiplicationOperator multiplier))
    _ _ = _
  rw [definition514_liftedComponentMultiplication_apply]
  simp only [definition57PullbackFunction, Equiv.apply_symm_apply]
  rfl

end

end Boltzmann.HardSphere

module

public import Boltzmann.HardSphere.Proposition512Equation537Definition511TailFibers
public import Boltzmann.HardSphere.Remark513Definition511Average

/-!
# Fixed-count Definition-5.11 fibers from normalized representatives

Remark 5.13 canonically normalizes the nonroot labels of every exact
Definition-5.7 error representative while leaving the complete molecule data
unchanged.  Consequently every fixed-particle-count Definition-5.11 error
class is covered by a normalized exact representative of the same count.

This module reduces quotient-fiber finiteness to finiteness of that literal
normalized representative carrier.  It does not select a canonical
representative from a quotient, and it does not claim that an unbounded
family of individually finite carriers is finite.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- Exact normalized representatives in the particle-count `p` fiber. -/
abbrev Definition57ExactFErrorNormalizedFixedParticleCount
    (parameters : Definition57Parameters) (ell s p : ℕ) :=
  {M : Definition57ExactFError parameters ell s //
    M.1.data.incidence.particleLineNumber = p ∧
      Remark513NormalizedLabelSet M.1}

/-- Send a normalized representative to its Definition-5.11 fixed-count
class. -/
private def normalizedFixedParticleCountToClass
    (parameters : Definition57Parameters) (ell s p : ℕ) :
    Definition57ExactFErrorNormalizedFixedParticleCount
        parameters ell s p →
      {moleculeClass : Definition511FError parameters ell s //
        definition537Definition511FErrorParticleCount moleculeClass = p} :=
  fun M ↦ ⟨definition511FErrorClass parameters ell s M.1, by
    rw [definition537Definition511FErrorParticleCount_mk]
    exact M.2.1⟩

/-- Canonical increasing nonroot normalization covers every fixed-count
Definition-5.11 class.  The proof exposes the input quotient through an
arbitrary representative and normalizes that representative; no
quotient-wide representative choice enters the construction. -/
private theorem normalizedFixedParticleCountToClass_surjective
    (parameters : Definition57Parameters) (ell s p : ℕ) :
    Function.Surjective
      (normalizedFixedParticleCountToClass parameters ell s p) := by
  rintro ⟨moleculeClass, particleCount_eq⟩
  obtain ⟨representative, rfl⟩ := Quotient.exists_rep moleculeClass
  let normalized :=
    definition57ExactFErrorRemark513NormalizedRepresentative
      parameters ell s representative
  have representativeCount :
      representative.1.data.incidence.particleLineNumber = p := by
    change representative.1.data.incidence.particleLineNumber = p at particleCount_eq
    exact particleCount_eq
  let source :
      Definition57ExactFErrorNormalizedFixedParticleCount
        parameters ell s p :=
    ⟨normalized, by
      constructor
      · exact representativeCount
      · exact
          definition57ExactFErrorRemark513NormalizedRepresentative_isNormalized
            parameters ell s representative⟩
  refine ⟨source, ?_⟩
  apply Subtype.ext
  exact definition511FErrorClass_normalizedRepresentative
    parameters ell s representative

/-- Finiteness of normalized exact representatives is sufficient for
finiteness of the corresponding fixed-count Definition-5.11 quotient fiber. -/
theorem definition511FError_fixedParticleCount_finite_of_normalized
    {parameters : Definition57Parameters} {ell s p : ℕ}
    [Finite (Definition57ExactFErrorNormalizedFixedParticleCount
      parameters ell s p)] :
    Finite
      {moleculeClass : Definition511FError parameters ell s //
        definition537Definition511FErrorParticleCount moleculeClass = p} :=
  Finite.of_surjective
    (normalizedFixedParticleCountToClass parameters ell s p)
    (normalizedFixedParticleCountToClass_surjective parameters ell s p)

end

end Boltzmann.HardSphere

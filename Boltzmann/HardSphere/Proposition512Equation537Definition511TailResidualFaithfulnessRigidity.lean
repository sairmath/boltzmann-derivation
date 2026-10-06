module

public import Boltzmann.HardSphere.Proposition512Equation537Definition511TailResidualNormalization

/-!
# Intrinsic rigidity criterion for exact-error residual faithfulness

The residual exact-error placement map in equation (5.37) is a surjection
from the fixed-carrier nonroot permutation family onto the strict physical
placement fiber.  Its `Faithful` premise is equivalent to one intrinsic
condition on the anchor's molecule data: every data automorphism which fixes
each root particle line must act trivially on every particle line.

This equivalence isolates the exact obstruction left by the current molecule
interface.  Full physical label preservation between two relabelings gives
`second (iso.lineEquiv line) = first line`; injectivity of the labels does not
remove the carrier action.  Normalized label sets and the absence of initial
links do not themselves supply root-fixed automorphism rigidity.  The result
does not use a cardinal equivalence as physical transport and makes no
constancy assertion about the nonconstant Remark-5.13 orbit summand.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

namespace Definition537PhysicalErrorTailPlacementAnchor

variable {parameters : Definition57Parameters} {ell s n : ℕ}
  {definition511Class : Definition511FError parameters ell s}
  {subset : Definition537PhysicalErrorAdmissibleTailSubset n
    definition511Class}

/-- Intrinsic line rigidity of an exact-error placement anchor: every
automorphism of its complete molecule data which fixes all root particle
lines pointwise acts trivially on the complete particle-line carrier.

Automorphisms of atoms, ports, or edges which already induce the identity on
particle lines are intentionally irrelevant to residual label placements. -/
def RootFixedLineAutomorphismRigid
    (anchor : Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset) : Prop :=
  ∀ iso : MoleculeDataIso
      anchor.representative.1.data anchor.representative.1.data,
    (∀ line, anchor.representative.1.data.layers.IsRootLine line →
      iso.incidenceIso.lineEquiv line = line) →
    ∀ line, iso.incidenceIso.lineEquiv line = line

private theorem relabeling_iso_permutation_relation
    (anchor : Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset)
    (first second : NonrootLinePermutation anchor.representative.1)
    (iso : PhysicalLabeledMoleculeIso
      (anchor.relabeledRepresentative first).1
      (anchor.relabeledRepresentative second).1)
    (line : anchor.representative.1.data.incidence.Line) :
    second.val (iso.dataIso.incidenceIso.lineEquiv line) = first.val line := by
  apply anchor.representative.1.labels.injective
  exact iso.label_map line

/-- Exact reduction of quotient-level exact-error placement faithfulness to
root-fixed particle-line automorphism rigidity of the anchor representative. -/
theorem faithful_iff_rootFixedLineAutomorphismRigid
    (anchor : Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset) :
    anchor.Faithful ↔ anchor.RootFixedLineAutomorphismRigid := by
  constructor
  · intro faithful dataIso rootFixed line
    let permutation : NonrootLinePermutation anchor.representative.1 :=
      ⟨dataIso.incidenceIso.lineEquiv, rootFixed⟩
    let physicalIso : PhysicalLabeledMoleculeIso
        (anchor.relabeledRepresentative permutation).1
        (anchor.relabeledRepresentative
          (1 : NonrootLinePermutation anchor.representative.1)).1 := {
      dataIso := dataIso
      label_map := by
        intro sourceLine
        rfl }
    have equalFiber :
        anchor.permutationToFiber permutation =
          anchor.permutationToFiber
            (1 : NonrootLinePermutation anchor.representative.1) := by
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      apply
        (definition510Equation517PhysicalRetainedClass_eq_iff
          (anchor.relabeledRepresentative permutation)
          (anchor.relabeledRepresentative
            (1 : NonrootLinePermutation anchor.representative.1))).2
      exact ⟨physicalIso⟩
    have permutation_eq_one :
        permutation =
          (1 : NonrootLinePermutation anchor.representative.1) :=
      faithful equalFiber
    have applied := congrArg
      (fun p : NonrootLinePermutation anchor.representative.1 => p.val line)
      permutation_eq_one
    exact applied
  · intro rigid first second equalFiber
    have class_eq :
        definition510Equation517PhysicalRetainedClass
            (anchor.relabeledRepresentative first) =
          definition510Equation517PhysicalRetainedClass
            (anchor.relabeledRepresentative second) :=
      congrArg (fun fiber => fiber.1.1.1) equalFiber
    obtain ⟨iso⟩ : PhysicalLabeledMoleculeEquivalent
        (anchor.relabeledRepresentative first).1
        (anchor.relabeledRepresentative second).1 :=
      (definition510Equation517PhysicalRetainedClass_eq_iff
        (anchor.relabeledRepresentative first)
        (anchor.relabeledRepresentative second)).1 class_eq
    have relation : ∀ line,
        second.val (iso.dataIso.incidenceIso.lineEquiv line) =
          first.val line :=
      relabeling_iso_permutation_relation anchor first second iso
    have rootFixed : ∀ line,
        anchor.representative.1.data.layers.IsRootLine line →
          iso.dataIso.incidenceIso.lineEquiv line = line := by
      intro line root
      have mappedRoot :
          anchor.representative.1.data.layers.IsRootLine
            (iso.dataIso.incidenceIso.lineEquiv line) :=
        (iso.dataIso.isRootLine_iff line).mpr root
      have rel := relation line
      rw [second.2 _ mappedRoot, first.2 line root] at rel
      exact rel
    apply Subtype.ext
    apply Equiv.ext
    intro line
    calc
      first.val line =
          second.val (iso.dataIso.incidenceIso.lineEquiv line) :=
        (relation line).symm
      _ = second.val line :=
        congrArg second.val (rigid iso.dataIso rootFixed line)

end Definition537PhysicalErrorTailPlacementAnchor

end

end Boltzmann.HardSphere

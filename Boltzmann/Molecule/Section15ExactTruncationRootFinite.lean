module

public import Boltzmann.Molecule.Section15ExactTruncationRootFiber
public import Boltzmann.Molecule.Section15ExactTruncationRawBounds

/-!
# Finite corrected truncation-error fibers at the exact original roots

Source: Definitions 3.3 and 3.20(4), and equation (3.20). The proved
parameter-only bounds on all five raw carriers make complete molecule
data finite. Recording the original root labels in the literal finite
set H then separates Definition-3.3 classes; non-root labels are neither
bounded nor spuriously counted. This constructs a finite enumeration of
each CORRECTED truncation quotient fiber, including exactly the positive
layers and 1 <= s <= A_L with roots [s] used by the original formula.

No legacy quotient equivalence, arbitrary error function, assumed finite
enumeration or (3.20) inequality is used. Class integral realizations and
their physical relation to the Definition-4.8 truncation error remain
separate source obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Boltzmann.HardSphere MoleculeData
noncomputable section
open Classical

abbrev Section15ExactTruncationBoundedRaw (parameters : Definition320Parameters) :=
  RawIncidenceWithBoundedCounts parameters.section15TruncationAtomBound
    (4 * parameters.section15TruncationAtomBound + parameters.section15TruncationLineBound)
    (4 * parameters.section15TruncationAtomBound) parameters.section15TruncationLineBound
    parameters.section15TruncationLineBound

/-- Full actual molecule data and the root labels, not a count-only code. -/
abbrev Section15ExactTruncationRootCode (parameters : Definition320Parameters) (H : Finset ℕ) :=
  Σ raw : Section15ExactTruncationBoundedRaw parameters,
    LayerDataWithBounds raw.1 parameters.exactFBounds × InitialLinkData raw.1 ×
      (raw.1.Line → Option {n : ℕ // n ∈ H})

theorem section15ExactTruncationRootCode_finite (parameters : Definition320Parameters)
    (H : Finset ℕ) : Finite (Section15ExactTruncationRootCode parameters H) := by
  letI : Finite (Section15ExactTruncationBoundedRaw parameters) :=
    rawIncidenceWithBoundedCounts_finite _ _ _ _ _
  letI (raw : Section15ExactTruncationBoundedRaw parameters) :
      Finite (LayerDataWithBounds raw.1 parameters.exactFBounds) :=
    layerDataWithBounds_finite raw.1 parameters.exactFBounds
  letI (raw : Section15ExactTruncationBoundedRaw parameters) : Finite (InitialLinkData raw.1) :=
    initialLinkData_finite raw.1
  infer_instance

def section15ExactTruncationRepresentativeCode
    {parameters : Definition320Parameters} {H : Finset ℕ}
    (M : {M : LabeledMolecule // ExactIsFTruncationErrorRepresentative parameters M})
    (roots : M.1.labels.rootLabelSet M.1.data.layers = H) :
    Section15ExactTruncationRootCode parameters H :=
  ⟨⟨M.1.data.incidence, M.2.section15_raw_counts⟩,
    ⟨M.1.data.layers, LayerBounds.ext' M.2.1 M.2.2.1⟩, M.1.data.links,
    fun line => if root : M.1.data.layers.IsRootLine line then
      some ⟨M.1.labels line, by
        rw [← roots]
        exact Finset.mem_image_of_mem _ ((M.1.data.layers.mem_rootLines line).mpr root)⟩
    else none⟩

/-- Equal codes preserve original root labels through the identity
structural isomorphism; labels on non-root lines remain irrelevant. -/
theorem section15ExactTruncation_equivalent_of_code_eq
    {parameters : Definition320Parameters} {H : Finset ℕ}
    (M N : {M : LabeledMolecule // ExactIsFTruncationErrorRepresentative parameters M})
    (rootsM : M.1.labels.rootLabelSet M.1.data.layers = H)
    (rootsN : N.1.labels.rootLabelSet N.1.data.layers = H)
    (equal : section15ExactTruncationRepresentativeCode M rootsM =
      section15ExactTruncationRepresentativeCode N rootsN) :
    LabeledMoleculeEquivalent M.1 N.1 := by
  rcases M with ⟨⟨⟨rawM, layersM, linksM⟩, wfM, labelsM⟩, hM⟩
  rcases N with ⟨⟨⟨rawN, layersN, linksN⟩, wfN, labelsN⟩, hN⟩
  unfold section15ExactTruncationRepresentativeCode at equal
  obtain ⟨rawEq, restEq⟩ := Sigma.mk.inj_iff.mp equal
  have incidence : rawM = rawN := Subtype.ext_iff.mp rawEq
  subst incidence
  have rest := eq_of_heq restEq
  obtain ⟨layerEq, tailEq⟩ := Prod.mk.inj rest
  have layers : layersM = layersN := Subtype.ext_iff.mp layerEq
  subst layers
  obtain ⟨links, labels⟩ := Prod.mk.inj tailEq
  subst links
  apply labeledMoleculeEquivalent_of_eq_data_of_rootLabels
  intro line root
  have atLine := congrFun labels line
  simp only [dite_eq_left root, Option.some.injEq, Subtype.mk.injEq] at atLine
  exact atLine.symm

/-- Encode a representative selected from the SAME corrected root fiber. -/
def section15ExactTruncationRootEncode {parameters : Definition320Parameters} {H : Finset ℕ}
    (fiber : Section15ExactTruncationRootFiber parameters H) :
    Section15ExactTruncationRootCode parameters H :=
  section15ExactTruncationRepresentativeCode (Quotient.out fiber.1)
    (section15ExactTruncationRootFiber_out fiber).2

theorem section15ExactTruncationRootEncode_injective (parameters : Definition320Parameters)
    (H : Finset ℕ) :
    Function.Injective (section15ExactTruncationRootEncode (parameters := parameters) (H := H)) := by
  intro first second equal
  apply Subtype.ext
  have equivalent := section15ExactTruncation_equivalent_of_code_eq
    (Quotient.out first.1) (Quotient.out second.1)
    (section15ExactTruncationRootFiber_out first).2
    (section15ExactTruncationRootFiber_out second).2 equal
  calc
    first.1 = Quotient.mk _ (Quotient.out first.1) := (Quotient.out_eq first.1).symm
    _ = Quotient.mk _ (Quotient.out second.1) := Quotient.sound equivalent
    _ = second.1 := Quotient.out_eq second.1

/-- Finiteness of the corrected exact-root fiber is now a theorem, not
a supplied enumeration or a hypothesis about the target physical error. -/
theorem section15ExactTruncationRootFiber_finite (parameters : Definition320Parameters)
    (H : Finset ℕ) : Finite (Section15ExactTruncationRootFiber parameters H) := by
  letI := section15ExactTruncationRootCode_finite parameters H
  exact Finite.of_injective _ (section15ExactTruncationRootEncode_injective parameters H)

def section15ExactTruncationRootFiberEnumeration (parameters : Definition320Parameters)
    (H : Finset ℕ) : FiniteEnumeration (Section15ExactTruncationRootFiber parameters H) := by
  letI := section15ExactTruncationRootFiber_finite parameters H
  exact FiniteEnumeration.ofFinite _

/-- Construct exactly the corrected truncation enumeration queried by
(3.20): positive ell and the terminal cap A_L, with literal roots [s]. -/
def section15Equation320ExactTruncationEnumerations (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (s : Proposition325PositiveCardinalityIndex (parameters.A parameters.L)) :
    FiniteEnumeration (Section15Equation320ExactTruncationFiber parameters ell s) :=
  section15ExactTruncationRootFiberEnumeration (parameters.fParameters ell) (paperParticleLabelSet s.1)

end
end Boltzmann.Molecule

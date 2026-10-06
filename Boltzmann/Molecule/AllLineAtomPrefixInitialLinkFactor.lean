module

public import Boltzmann.Molecule.AllLineAtomPrefixOriginalBoundsMolecule
public import Boltzmann.Molecule.InitialLinkFactor
public import Boltzmann.Molecule.AssociatedIntegral

/-!
# Exact initial-link factor semantics on the original-bounds prefix

Locked source: arXiv:2408.07818v3, Definition 3.1(2)--(3),
Definition 3.6 and equation (3.9) in Definition 3.22(2), printed
pages 26--27 and 32--33. The complete ORIGINAL-bounds prefix retains
every original Line and Link identity. Its actual unordered link-line
pair is exactly the original one, so each physical link distance is
unchanged on the SAME arbitrary normalized configuration.

The complete equation-(3.9) relation is preserved in both directions
using the SAME contribution function on the identical Link carrier.
Both printed non-strict branches remain: distance at most epsilon admits
one, and distance at least epsilon admits epsilon raised to the actual
real exponent upsilon. At equality neither branch is discarded and no
new boundary convention is chosen. This is not a Boolean contact factor.

Any original admissible measurable factor transports with exactly its
original value function. Diagonal pairs, shared endpoints, empty link
carriers, synthetic-empty lines and all real epsilon are retained.
No state-dependent bottom alignment, phase/time shift, volume argument,
shortened layer convention, prescribed flow or physical indicator is
asserted. The configuration here is the same on both sides.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- Every actual initial-link distance is unchanged on the same original
normalized configuration, through the exact unordered line-pair reader. -/
theorem allLineAtomPrefixOriginalBoundsMolecule_initialLinkDistance
    {d : ℕ} (data : MoleculeData) (hWF : data.WellFormed)
    (selected : AtomSubmolecule data)
    (hclosed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ selected)
    (labels : NormalizedLineLabeling data.incidence)
    (z : Boltzmann.Configuration d data.incidence.lineCount)
    (link : data.incidence.Link) :
    initialLinkDistance
        (data.allLineAtomPrefixOriginalBoundsMolecule_wellFormed hWF selected hclosed)
        labels z link = initialLinkDistance hWF labels z link := by
  exact congrArg (particleLinePairDistance labels.toLineLabeling z)
    (data.allLineAtomPrefixOriginalBoundsInitialLinkData_linkLines hWF selected hclosed link)

/-- The ENTIRE printed product relation is unchanged, including both
allowed boundary values, with the same real contribution at every link. -/
theorem allLineAtomPrefixOriginalBoundsMolecule_initialLinkFactorRelation_iff
    {d : ℕ} (data : MoleculeData) (hWF : data.WellFormed)
    (selected : AtomSubmolecule data)
    (hclosed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ selected)
    (labels : NormalizedLineLabeling data.incidence) (epsilon : ℝ)
    (z : Boltzmann.Configuration d data.incidence.lineCount) (value : ℝ) :
    InitialLinkFactorRelation
        (data.allLineAtomPrefixOriginalBoundsMolecule_wellFormed hWF selected hclosed)
        labels epsilon z value ↔
      InitialLinkFactorRelation hWF labels epsilon z value := by
  have single (link : data.incidence.Link) (contribution : ℝ) :
      InitialLinkSingleFactorRelation
          (data.allLineAtomPrefixOriginalBoundsMolecule_wellFormed hWF selected hclosed)
          labels epsilon z link contribution ↔
        InitialLinkSingleFactorRelation hWF labels epsilon z link contribution := by
    unfold InitialLinkSingleFactorRelation
    rw [data.allLineAtomPrefixOriginalBoundsMolecule_initialLinkDistance
      hWF selected hclosed labels z link]
  constructor
  · rintro ⟨contribution, permitted, product⟩
    exact ⟨contribution, fun link ↦ (single link (contribution link)).mp (permitted link),
      product⟩
  · rintro ⟨contribution, permitted, product⟩
    exact ⟨contribution, fun link ↦ (single link (contribution link)).mpr (permitted link),
      product⟩

/-- Transport any original admissible factor, preserving its actual value
function and measurable certificate without selecting a boundary branch. -/
def allLineAtomPrefixOriginalBoundsAdmissibleInitialLinkFactor
    {d : ℕ} (data : MoleculeData) (hWF : data.WellFormed)
    (selected : AtomSubmolecule data)
    (hclosed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ selected)
    (labels : NormalizedLineLabeling data.incidence) (epsilon : ℝ)
    (factor : AdmissibleInitialLinkFactor (d := d) hWF labels epsilon) :
    AdmissibleInitialLinkFactor (d := d)
      (data.allLineAtomPrefixOriginalBoundsMolecule_wellFormed hWF selected hclosed)
      labels epsilon where
  value := factor.value
  satisfies z :=
    (data.allLineAtomPrefixOriginalBoundsMolecule_initialLinkFactorRelation_iff
      hWF selected hclosed labels epsilon z (factor.value z)).mpr (factor.satisfies z)
  measurable_value := factor.measurable_value

/-- The transported admissible factor has the exact SAME value function
on every normalized configuration, not merely almost-everywhere equality. -/
theorem allLineAtomPrefixOriginalBoundsAdmissibleInitialLinkFactor_value
    {d : ℕ} (data : MoleculeData) (hWF : data.WellFormed)
    (selected : AtomSubmolecule data)
    (hclosed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ selected)
    (labels : NormalizedLineLabeling data.incidence) (epsilon : ℝ)
    (factor : AdmissibleInitialLinkFactor (d := d) hWF labels epsilon) :
    (data.allLineAtomPrefixOriginalBoundsAdmissibleInitialLinkFactor hWF selected hclosed
      labels epsilon factor).value = factor.value := rfl

end

end Boltzmann.Molecule.MoleculeData

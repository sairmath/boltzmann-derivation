module

public import Boltzmann.Estimates.Prop97QualifiedInterface

/-!+# The error I2 contract for actual normalized candidates

Membership is the bounded error family of the candidate itself. The
additional link qualification belongs only to this normalized candidate;
it is not a premise imposed on an arbitrary original error source.

The input reads relaxed factors on the candidate's actual link identities.
It reuses the existing relaxed-link physical chart, while membership and
the error loss remain those of the error family. The raw admissible error
input and its historical bridge are unchanged. HUB must produce the true
candidate qualification and the original-whole-Q finite majorant.

These declarations specify the requested interface. They supply neither
normalization nor a class producer or uniform epsilon threshold.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97NormalizedError

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Proposition97Qualified

/-- This predicate is for an actual normalized Ferr candidate. Its error
membership is retained; normalization supplies the real link properties. -/
def Member (parameters : MoleculeData.Definition320Parameters)
    (source : InitialGainMolecule) : Prop :=
  QualifiedMember parameters .error source ∧ RegularLinkQualification source

/-- The candidate's physical relaxed-link input. The reused parent record
specifies the link-factor chart, not regular-family membership. -/
structure SourceInput (source : InitialGainMolecule) (d : ℕ) (epsilon : ℝ)
    extends QualifiedSourceInput source .regular d epsilon

variable {source : InitialGainMolecule} {d : ℕ} {epsilon : ℝ}

/-- The actual candidate PLUS Q has one gain scalar, all original clocks,
and the relaxed factors of its actual link identities. -/
noncomputable def SourceInput.originalPlusQ (input : SourceInput source d epsilon) :
    Definition73RealAssociatedVariables d source.molecule.data.incidence → ℝ :=
  input.toQualifiedSourceInput.originalPlusQ

/-- The same candidate's nonzero-Q and real regular-contact support. -/
def SourceInput.support (input : SourceInput source d epsilon) :
    Set (Definition73RealAssociatedVariables d source.molecule.data.incidence) :=
  input.toQualifiedSourceInput.support

/-- The error-family loss is retained on the same candidate and word. -/
def NineFiftyOne (constants : Constants) (input : SourceInput source d epsilon)
    (word : Word source d) (leaf : Leaf word) : Prop :=
  constants.cThirteen⁻¹ * (source.definition71Rho : ℝ) -
      constants.cStar * rootCard source ≤
    (upsilon d / 2) * (goodCount input.toQualifiedSourceInput word leaf : ℝ) +
      ((d : ℝ) - 1) * ((rootCard source : ℝ) - (badCount word leaf : ℝ))

/-- The actual normalized-error output, with the original word, whole
physical cell support, total count, classification and once-gain ledger. -/
structure Output (constants : Constants) (input : SourceInput source d epsilon) where
  word : Word source d
  legal : ∀ leaf : Leaf word, leaf.2.Legal (initialState (word.target leaf.1))
  leafCount : (Fintype.card (Leaf word) : ℝ) ≤
    constants.caseBase ^ source.molecule.data.incidence.atomCount *
      Real.rpow |Real.log epsilon| (constants.cStar * (source.definition71Rho : ℝ))
  classified : ∀ leaf : Leaf word,
    Classified input.toQualifiedSourceInput word leaf
  paidOnce : ∀ leaf : Leaf word, GainPaidOnce (epsilon := epsilon) word leaf
  estimate : ∀ leaf : Leaf word, NineFiftyOne constants input word leaf

/-- A per-parameter target on genuinely qualified normalized Ferr
candidates. The HUB candidate producer must establish Member internally. -/
def ConditionalClassProducer (parameters : MoleculeData.Definition320Parameters)
    (d : ℕ) (epsilon : ℝ) (constants : Constants) : Prop :=
  ∀ source : InitialGainMolecule, Member parameters source →
    ∀ input : SourceInput source d epsilon, Nonempty (Output constants input)

end Boltzmann.HardSphere.Proposition97NormalizedError

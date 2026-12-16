module

public import Boltzmann.Combinatorics.DecoratedForestExtraBondCounting
public import Boltzmann.Combinatorics.RankedForestColoredDecoding

/-!
# Exact transport of indexed extra-bond endpoints under complete code equality

Source application: Proposition 7.2, proof part 2. Bundle the original
atom and extra-edge counts with the decorated shape and endpoint word.
Equality of these full codes preserves the decorated shape, the full
extra-edge index carrier and both genuine-node/local-slot endpoints at
every index. These are equality transports on the already counted code,
not reconstruction assumptions supplied for a molecule.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics.SlotForestShape

/-- The complete code with both original counts, for comparison across carriers. -/
abbrev SizedWithExtraBonds (Color : Type*) (k : ℕ) := (n : ℕ) × (R : ℕ) × WithExtraBonds Color k n R

namespace SizedWithExtraBonds

variable {Color : Type*} {k : ℕ}

/-- Erase only the extra-edge word; the original size and decorations remain. -/
def colored (code : SizedWithExtraBonds Color k) : SizedColored Color k := ⟨code.1, code.2.2.1⟩

/-- The original number of indexed extra edges. -/
def extraCount (code : SizedWithExtraBonds Color k) : ℕ := code.2.1

/-- The complete original two-endpoint word in the code's own shape coordinates. -/
def word (code : SizedWithExtraBonds Color k) :
    Fin code.extraCount → (code.colored.Node × Fin k) × (code.colored.Node × Fin k) := code.2.2.2

/-- Equality of full codes transports every original extra-edge index. -/
def indexEquivOfEq {first second : SizedWithExtraBonds Color k} (same : first = second) :
    Fin first.extraCount ≃ Fin second.extraCount := finCongr (congrArg extraCount same)

/-- Equality of full codes transports the complete genuine-node/local-slot pair. -/
def portEquivOfEq {first second : SizedWithExtraBonds Color k} (same : first = second) :
    (first.colored.Node × Fin k) ≃ (second.colored.Node × Fin k) :=
  (SizedColored.nodeEquivOfEq (congrArg colored same)).prodCongr (Equiv.refl _)

/-- Every original indexed word entry keeps BOTH endpoints under the exact
equality transports of the index, shape node and original local slot. -/
theorem word_transport {first second : SizedWithExtraBonds Color k} (same : first = second)
    (index : Fin first.extraCount) :
    second.word (indexEquivOfEq same index) =
      (portEquivOfEq same (first.word index).1, portEquivOfEq same (first.word index).2) := by
  cases same
  rfl

end SizedWithExtraBonds
end Boltzmann.Combinatorics.SlotForestShape

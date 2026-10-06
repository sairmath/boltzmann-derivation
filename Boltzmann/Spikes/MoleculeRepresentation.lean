module

public import Mathlib

/-!
# M0 spike: finite molecule representation

This finite incidence structure tests executable data and well-founded parent
relations. It is not yet paper Definition 3.1 or any later molecule variant.
-/

@[expose] public section

namespace Boltzmann.Spikes

inductive AtomKind where
  | C
  | O
  deriving DecidableEq, Repr

structure FiniteMoleculePrototype where
  atomCount : ℕ
  portCount : ℕ
  atomKind : Fin atomCount → AtomKind
  incidence : Fin portCount → Fin atomCount
  mate : Fin portCount → Fin portCount
  mate_involutive : Function.Involutive mate
  mate_ne : ∀ p, mate p ≠ p
  parent : Fin atomCount → Fin atomCount → Prop
  parent_wellFounded : WellFounded parent
  layer : Fin atomCount → ℕ
  isRoot : Fin atomCount → Prop

end Boltzmann.Spikes


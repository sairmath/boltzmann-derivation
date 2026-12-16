module

public import Boltzmann.Molecule.Cutting.Section15MaintrOptionTwoNativeInventoryQualification

/-!
# Type-enforced native inventories for actual Option 2

The inventories use the actual interleaved tree leaves and their original
readers. Source fullness, native connectedness and NoTwo remain explicit
internal inputs. Attachment is a source transversal condition; the final
normalized constructors derive it, rather than assuming output goodness.
This module does not claim the complete original Proposition 15.10.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
open RawIncidence
noncomputable section

private theorem qualify_retained {data : MoleculeData} {d : ℕ}
    (outputs : List (Section15NativeOutput data d))
    (read : Section15MacroReadResult data.incidence d)
    (perm : (outputs.map Sigma.fst).Perm (read.outputs ++ read.sweepRemainders ++ [read.remainder]))
    (classified : (∀ output ∈ read.outputs, Section15NativeCComponent output.1) ∧
      (∀ output ∈ read.sweepRemainders, IsEmpty output.1.incidence.MoleculeComponent) ∧
      IsEmpty read.remainder.1.incidence.MoleculeComponent) :
    ∀ output ∈ outputs,
      Section15NativeCComponent output.1.1 ∨ IsEmpty output.1.1.incidence.MoleculeComponent := by
  intro output member
  have retained := perm.mem_iff.mp (List.mem_map.mpr ⟨output, member, rfl⟩)
  rcases List.mem_append.mp retained with retained | retained
  · rcases List.mem_append.mp retained with emitted | inner
    · exact Or.inl (classified.1 output.1 emitted)
    · exact Or.inr (classified.2.1 output.1 inner)
  · have same := List.mem_singleton.mp retained
    exact Or.inr (same ▸ classified.2.2)

variable (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
  (orientation : data.incidence.BondOrientationWellFormed)
  {A : Finset data.incidence.Atom} (w : data.incidence.Section15TransversalWitness A)
  (full : data.incidence.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
  (connected : (data.incidence.bondSimpleGraph A).Preconnected)
  (marks : Finset data.incidence.Atom) (d : ℕ)

theorem section15MaintrUpOptionTwoNativeOutputs_qualified
    (upper : (data.incidence.section15XPlus orientation A).Nonempty)
    (native : Subsingleton data.incidence.MoleculeComponent) (nonempty : A.Nonempty)
    (attached : ∀ a : data.incidence.AtomIn w.plus, ∃ b : data.incidence.AtomIn w.plus, ∃ c ∈ A,
      data.incidence.SameBondComponentWithin w.plus a b ∧ data.incidence.Parent b.1 c) :
    ∀ output ∈ data.section15MaintrUpOptionTwoNativeOutputs wf allC orientation w full noTwo connected marks d upper,
      Section15NativeCComponent output.1.1 ∨ IsEmpty output.1.1.incidence.MoleculeComponent := by
  apply qualify_retained _
    (data.section15MaintrUpOptionTwoReadResult wf allC orientation w full noTwo connected upper marks d)
  · rw [section15MaintrUpOptionTwoNativeOutputs_forget]
    exact data.section15MaintrUpOptionTwoNativeTree_retained_perm wf allC orientation noTwo marks d w full connected upper
  · exact data.section15MaintrUpOptionTwoNative_fields_classified wf allC orientation w full noTwo
      connected marks d upper native nonempty attached

theorem section15MaintrDnOptionTwoNativeOutputs_qualified
    (lower : (data.incidence.section15XMinus orientation A).Nonempty)
    (native : Subsingleton data.incidence.MoleculeComponent) (nonempty : A.Nonempty)
    (attached : ∀ a : data.incidence.AtomIn w.minus, ∃ b : data.incidence.AtomIn w.minus, ∃ c ∈ A,
      data.incidence.SameBondComponentWithin w.minus a b ∧ data.incidence.Parent c b.1) :
    ∀ output ∈ data.section15MaintrDnOptionTwoNativeOutputs wf allC orientation w full noTwo connected marks d lower,
      Section15NativeCComponent output.1.1 ∨ IsEmpty output.1.1.incidence.MoleculeComponent := by
  apply qualify_retained _
    (data.section15MaintrDnOptionTwoReadResult wf allC orientation w full noTwo connected lower marks d)
  · rw [section15MaintrDnOptionTwoNativeOutputs_forget]
    exact data.section15MaintrDnOptionTwoNativeTree_retained_perm wf allC orientation noTwo marks d w full connected lower
  · exact data.section15MaintrDnOptionTwoNative_fields_classified wf allC orientation w full noTwo
      connected marks d lower native nonempty attached

/-- Exact UP tree inventory with derived actual native qualification. -/
def section15MaintrUpOptionTwoQualifiedNativeInventory
    (upper : (data.incidence.section15XPlus orientation A).Nonempty)
    (native : Subsingleton data.incidence.MoleculeComponent) (nonempty : A.Nonempty)
    (attached : ∀ a : data.incidence.AtomIn w.plus, ∃ b : data.incidence.AtomIn w.plus, ∃ c ∈ A,
      data.incidence.SameBondComponentWithin w.plus a b ∧ data.incidence.Parent b.1 c) :
    Section15QualifiedNativeInventory data d :=
  ⟨data.section15MaintrUpOptionTwoNativeOutputs wf allC orientation w full noTwo connected marks d upper,
    data.section15MaintrUpOptionTwoNativeOutputs_qualified wf allC orientation w full noTwo connected
      marks d upper native nonempty attached⟩

/-- Exact DN tree inventory with derived actual native qualification. -/
def section15MaintrDnOptionTwoQualifiedNativeInventory
    (lower : (data.incidence.section15XMinus orientation A).Nonempty)
    (native : Subsingleton data.incidence.MoleculeComponent) (nonempty : A.Nonempty)
    (attached : ∀ a : data.incidence.AtomIn w.minus, ∃ b : data.incidence.AtomIn w.minus, ∃ c ∈ A,
      data.incidence.SameBondComponentWithin w.minus a b ∧ data.incidence.Parent c b.1) :
    Section15QualifiedNativeInventory data d :=
  ⟨data.section15MaintrDnOptionTwoNativeOutputs wf allC orientation w full noTwo connected marks d lower,
    data.section15MaintrDnOptionTwoNativeOutputs_qualified wf allC orientation w full noTwo connected
      marks d lower native nonempty attached⟩

/-- Original native connectedness excludes empty ends on every actual UP leaf. -/
theorem section15MaintrUpOptionTwoNativeOutputs_noEmpty
    (upper : (data.incidence.section15XPlus orientation A).Nonempty)
    (native : Subsingleton data.incidence.MoleculeComponent) (nonempty : A.Nonempty) :
    ∀ output ∈ data.section15MaintrUpOptionTwoNativeOutputs wf allC orientation w full noTwo connected marks d upper,
      output.1.1.incidence.emptyEndEdges = ∅ := by
  obtain ⟨a, _⟩ := nonempty
  have noEmpty := data.incidence.section15_native_connected_no_empty
    wf.linePathWellFormed wf.atomsHaveTwoBottomPorts native a
  have facts := (data.section15MaintrUpOptionTwoNativeTree wf allC orientation noTwo marks d w full connected upper).leaves_invariants
    wf allC noTwo noEmpty
  intro output member
  have mapped : output.1 ∈ (data.section15MaintrUpOptionTwoNativeOutputs wf allC orientation w full noTwo
      connected marks d upper).map Sigma.fst := List.mem_map.mpr ⟨output, member, rfl⟩
  rw [section15MaintrUpOptionTwoNativeOutputs_forget] at mapped
  exact (facts output.1 mapped).2.2.2

/-- The DN tree also propagates original no-empty-ends without reversed physics. -/
theorem section15MaintrDnOptionTwoNativeOutputs_noEmpty
    (lower : (data.incidence.section15XMinus orientation A).Nonempty)
    (native : Subsingleton data.incidence.MoleculeComponent) (nonempty : A.Nonempty) :
    ∀ output ∈ data.section15MaintrDnOptionTwoNativeOutputs wf allC orientation w full noTwo connected marks d lower,
      output.1.1.incidence.emptyEndEdges = ∅ := by
  obtain ⟨a, _⟩ := nonempty
  have noEmpty := data.incidence.section15_native_connected_no_empty
    wf.linePathWellFormed wf.atomsHaveTwoBottomPorts native a
  have facts := (data.section15MaintrDnOptionTwoNativeTree wf allC orientation noTwo marks d w full connected lower).leaves_invariants
    wf allC noTwo noEmpty
  intro output member
  have mapped : output.1 ∈ (data.section15MaintrDnOptionTwoNativeOutputs wf allC orientation w full noTwo
      connected marks d lower).map Sigma.fst := List.mem_map.mpr ⟨output, member, rfl⟩
  rw [section15MaintrDnOptionTwoNativeOutputs_forget] at mapped
  exact (facts output.1 mapped).2.2.2

/-- Normalization derives UP attachment from the original transversal itself. -/
def section15MaintrUpOptionTwoNormalizedNativeInventory
    (upper : (data.incidence.section15XPlus orientation A).Nonempty)
    (native : Subsingleton data.incidence.MoleculeComponent) (nonempty : A.Nonempty) :
    Section15QualifiedNativeInventory data d :=
  data.section15MaintrUpOptionTwoQualifiedNativeInventory wf allC orientation
    (data.incidence.section15NormalizeTransversal w) full noTwo connected marks d upper native nonempty
    (data.incidence.section15AttachedPlus_has_bond w)

/-- Normalization derives DN attachment on the original lower side. -/
def section15MaintrDnOptionTwoNormalizedNativeInventory
    (lower : (data.incidence.section15XMinus orientation A).Nonempty)
    (native : Subsingleton data.incidence.MoleculeComponent) (nonempty : A.Nonempty) :
    Section15QualifiedNativeInventory data d :=
  data.section15MaintrDnOptionTwoQualifiedNativeInventory wf allC orientation
    (data.incidence.section15NormalizeTransversalBelow w) full noTwo connected marks d lower native nonempty
    (data.incidence.section15AttachedMinus_has_bond w)

end
end Boltzmann.Molecule.MoleculeData

module

public import Boltzmann.Molecule.Cutting.Section15NativeCounts

/-!
# Native goodness on a smaller common physical support

Source: Definition 9.4. The output, original coordinate maps, initial links
and entire earlier-reader list remain unchanged. Every good alternative
survives support restriction. Normal is NOT monotone: a formerly normal
three or A-pair can become good. The good-or-normal partition is therefore
re-established with the complete good predicates. Bad has no support
argument and is literally unchanged on the same qualified inventory.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section
open Classical

namespace Section15NativeOutput
variable {source : MoleculeData} {d : ℕ} {epsilon : ℝ}
  {support smaller : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence)}
  {prior : List (Section15NativeOutput source d)} {output : Section15NativeOutput source d}

theorem NearEndCondition.restrict {a : output.1.1.incidence.Atom}
    (good : NearEndCondition epsilon support prior output a)
    (restriction : smaller ⊆ support) : NearEndCondition epsilon smaller prior output a := by
  rcases good with velocity | priorPosition | position | linked | priorLinked
  · obtain ⟨p, q, atP, atQ, different, endP, endQ, close⟩ := velocity
    exact Or.inl ⟨p, q, atP, atQ, different, endP, endQ, fun z hz => close z (restriction hz)⟩
  · obtain ⟨earlier, member, p, q, atP, free, nonfixed, close⟩ := priorPosition
    exact Or.inr (Or.inl ⟨earlier, member, p, q, atP, free, nonfixed,
      fun z hz => close z (restriction hz)⟩)
  · obtain ⟨p, q, atP, atQ, different, endP, endQ, close⟩ := position
    exact Or.inr (Or.inr (Or.inl
      ⟨p, q, atP, atQ, different, endP, endQ, fun z hz => close z (restriction hz)⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl linked)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr priorLinked)))

theorem NearPriorTime.restrict {a : output.1.1.incidence.Atom}
    (good : NearPriorTime epsilon support prior output a)
    (restriction : smaller ⊆ support) : NearPriorTime epsilon smaller prior output a := by
  obtain ⟨earlier, member, b, p, atB, nonfixed, close⟩ := good
  exact ⟨earlier, member, b, p, atB, nonfixed, fun z hz => close z (restriction hz)⟩

theorem GoodThree.restrict (good : GoodThree epsilon support prior output)
    (restriction : smaller ⊆ support) : GoodThree epsilon smaller prior output := by
  obtain ⟨shape, a, carrier, fixed, time | ends⟩ := good
  · exact ⟨shape, a, carrier, fixed, Or.inl (time.restrict restriction)⟩
  · exact ⟨shape, a, carrier, fixed, Or.inr (ends.restrict restriction)⟩

theorem GoodFour.restrict (good : GoodFour epsilon support prior output)
    (restriction : smaller ⊆ support) : GoodFour epsilon smaller prior output := by
  obtain ⟨shape, a, carrier, ends⟩ := good
  exact ⟨shape, a, carrier, ends.restrict restriction⟩

/-- Every complete all-C native Good alternative is support-monotone on
the same actual output, original provenance and earlier-reader list. -/
theorem Good.restrict (good : Good epsilon support prior output)
    (restriction : smaller ⊆ support) : Good epsilon smaller prior output := by
  refine ⟨good.1, ?_⟩
  rcases good.2 with three | pairA | pairB | fortyFour | four | empty
  · exact Or.inl (three.restrict restriction)
  · exact Or.inr (Or.inl (pairA.restrict (Set.image_mono restriction)))
  · exact Or.inr (Or.inr (Or.inl (pairB.restrict (Set.image_mono restriction))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (fortyFour.restrict (Set.image_mono restriction)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (four.restrict restriction)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr empty))))

/-- A restricted normal piece may become GOOD. Reclassify rather than
incorrectly transporting the old negative goodness condition. -/
theorem good_or_normal_restrict
    (classified : Good epsilon support prior output ∨ Normal epsilon support prior output)
    (restriction : smaller ⊆ support) :
    Good epsilon smaller prior output ∨ Normal epsilon smaller prior output := by
  rcases classified with good | normal
  · exact Or.inl (good.restrict restriction)
  · rcases normal.2 with two | ⟨three, _⟩ | ⟨pairA, _⟩
    · exact Or.inr ⟨normal.1, Or.inl two⟩
    · by_cases good : GoodThree epsilon smaller prior output
      · exact Or.inl ⟨normal.1, Or.inl good⟩
      · exact Or.inr ⟨normal.1, Or.inr (Or.inl ⟨three, good⟩)⟩
    · by_cases good : output.1.1.incidence.ToyGoodThirtyThreeA output.1.1.layers d epsilon
          (output.1.2 '' smaller) Finset.univ Finset.univ
      · exact Or.inl ⟨normal.1, Or.inr (Or.inl good)⟩
      · exact Or.inr ⟨normal.1, Or.inr (Or.inr ⟨pairA, good⟩)⟩

end Section15NativeOutput

/-- Identity on actual component entries injects old Good into restricted
Good. No reader, position, original endpoint or component is replaced. -/
theorem section15QualifiedNativeGoodCount_mono {source : MoleculeData} {d : ℕ}
    (epsilon : ℝ)
    {support smaller : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence)}
    (restriction : smaller ⊆ support) (inventory : Section15QualifiedNativeInventory source d) :
    section15QualifiedNativeGoodCount epsilon support inventory ≤
      section15QualifiedNativeGoodCount epsilon smaller inventory := by
  let Old := {entry : Section15QualifiedNativeComponentPosition inventory //
    Section15NativeOutput.Good epsilon support (inventory.outputs.take entry.1.val)
      (inventory.outputs.get entry.1)}
  let New := {entry : Section15QualifiedNativeComponentPosition inventory //
    Section15NativeOutput.Good epsilon smaller (inventory.outputs.take entry.1.val)
      (inventory.outputs.get entry.1)}
  let assign (entry : Old) : New := ⟨entry.val, entry.property.restrict restriction⟩
  have injective : Function.Injective assign := by
    intro first second equal
    exact Subtype.ext (congrArg (fun entry : New => entry.val) equal)
  exact Nat.card_le_card_of_injective assign injective

end
end Boltzmann.Molecule

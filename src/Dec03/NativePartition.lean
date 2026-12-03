import Dec03.FullHigh
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict.FullHigh
namespace FifthStrict.NativePartition

inductive Plan where
  | reject (r : Rule)
  | keep (ordinal : Nat)
  | split (axis : Nat) (l r : Plan)

def valid : Plan → Box → Bool
  | .reject r,b => FullHigh.check r b
  | .keep _,_ => true
  | .split a l r,b =>
    let c := closedChildren b a
    valid l c.1 && valid r c.2

def remaining : Plan → Box → List (Nat × Box)
  | .reject _,_ => []
  | .keep i,b => [(i,b)]
  | .split a l r,b =>
    let c := closedChildren b a
    remaining l c.1 ++ remaining r c.2

theorem cover (t : Plan) (b : Box) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (ok : valid t b = true) (hit : inBox nativeReal (nativeCoord p) 0 b) :
    U4 < normArea5 p w ∨ ∃ i z, (i,z) ∈ remaining t b ∧ inBox nativeReal (nativeCoord p) 0 z := by
  induction t generalizing b with
  | reject r => exact .inl (FullHigh.rule_strict r b p w ok hit)
  | keep i => exact .inr ⟨i,b,by simp [remaining],hit⟩
  | split a l r hl hr =>
    obtain ⟨vl,vr⟩ := Bool.and_eq_true_iff.mp ok
    obtain h|h := closedChildren_cover (nativeCoord p) b a hit
    · rcases hl _ vl h with yes|⟨i,z,mem,ins⟩
      · exact .inl yes
      · exact .inr ⟨i,z,List.mem_append_left _ mem,ins⟩
    · rcases hr _ vr h with yes|⟨i,z,mem,ins⟩
      · exact .inl yes
      · exact .inr ⟨i,z,List.mem_append_right _ mem,ins⟩

#print axioms cover
end FifthStrict.NativePartition

import Dec03.VerticalPairs
import InnerHull
open MoserWorm MoserWorm.LowerBound MoserWorm.LowerBound.Certificate WormCoverage
namespace FifthStrict.IntegerCapRect

abbrev NativeRect := DIval × DIval
def rect (b : PlacementBox) (j : Label) : NativeRect :=
  directPosition (liftedBox b) ((rotatedVertices b).getD j.val (.fixed (DIval.ofInt 0,DIval.ofInt 0)))

def ratGrid (v : Int) : ℚ := (v:ℚ)/72057594037927936
def asRect (v : NativeRect) : Inner.Rect :=
  ⟨ratGrid v.1.lo,ratGrid v.1.hi,ratGrid v.2.lo,ratGrid v.2.hi⟩

theorem rat_val (v : Int) : (ratGrid v : ℝ) = DIval.val v := by
  norm_num [DIval.val,dfxS,ratGrid]

theorem sound (b : PlacementBox) (p : Placement) (j : Label) (ok : anglesValid b = true)
    (inside : inBox nativeReal (nativeCoord p) 0 (VerticalPairs.native b)) :
    Inner.insideRect (asRect (rect b j)) (VerticalPairs.actual b p j) := by
  have h := directPosition_mem (VertexEncloses.getD (realVertices_encloses ok) j.val)
    (liftedBox_mem ok (VerticalPairs.bridge b p inside))
  have hx : (VerticalPairs.actual b p j).re ∈ (rect b j).1 := h.1
  have hy : (VerticalPairs.actual b p j).im ∈ (rect b j).2 := h.2
  unfold Inner.insideRect asRect
  simp only [rat_val,Set.mem_Icc]
  exact ⟨DIval.mem_iff_val.mp hx,DIval.mem_iff_val.mp hy⟩

def unpack : Box → Option PlacementBox
  | [a,b,c,d,e,f,g,h,i] => some (VerticalPairs.makeGrid a b c d e f g h i)
  | _ => none
theorem unpack_back {src : Box} {b : PlacementBox} (ok : unpack src = some b) : VerticalPairs.native b = src := by
  unfold unpack at ok
  split at ok
  · cases ok
    rfl
  · contradiction
#print axioms sound
end FifthStrict.IntegerCapRect

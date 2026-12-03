import Dec03.NativePartition
import Dec03.EfficientHigh

open WormCoverage FifthStrict
namespace FifthStrict.Adaptive449Kernel
open NativePartition

def check : Plan → Box → Bool
  | .reject r,b => EfficientHigh.check r b
  | .keep _,_ => true
  | .split a l r,b =>
    let c := Historical.closedChildren b a
    check l c.1 && check r c.2

theorem check_eq (t : Plan) (b : Box) : check t b = NativePartition.valid t b := by
  induction t generalizing b with
  | reject r => exact EfficientHigh.check_eq _ _
  | keep i => rfl
  | split a l r hl hr =>
    simp only [check,NativePartition.valid,hl,hr]

end FifthStrict.Adaptive449Kernel
#print axioms FifthStrict.Adaptive449Kernel.check_eq

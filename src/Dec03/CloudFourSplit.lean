import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open FifthStrict.TerminalFourNative
namespace FifthStrict.CloudFourSplit

theorem join (parent left right : Cut) (axis : Nat) (coordinate : Int)
    (closedSplit : WormCoverage.split parent.box axis coordinate = some (left.box,right.box))
    (leftStrict : StrictCut left) (rightStrict : StrictCut right) : StrictCut parent := by
  intro p w inside
  have hit := split_sound nativeReal (nativeCoord p) le_total 0 parent.box axis coordinate
    left.box right.box closedSplit inside
  exact hit.elim (leftStrict p w) (rightStrict p w)

#print axioms join
end FifthStrict.CloudFourSplit

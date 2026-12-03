import Dec03.CloudFourTree14861Partn0
import Dec03.CloudFourTree14861Partn1
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14861
def cn : Cut := ⟨14861,[(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(3537118876014220,5305678314021330),(14958332363542030,15638256561884849),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-11301783264886261,-10763603109415486),(2039772595028458,2379734694199868),(-2152720621883098,-1076360310941549)]⟩
theorem splitn : WormCoverage.split cn.box 5 (7479166181771014) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (7479166181771014) splitn arean0 arean1
def cuts : List Cut := [cn]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  have hc : c = cn := List.mem_singleton.mp h
  subst c
  exact arean
#print axioms covers
end FifthStrict.CloudFourTree14861

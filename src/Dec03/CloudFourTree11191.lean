import Dec03.CloudFourTree11191Partn0
import Dec03.CloudFourTree11191Partn1
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree11191
def cn : Cut := ⟨11191,[(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(0,14148475504056880),(-10878787173485114,0),(-12916323731298583,-10763603109415486),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]⟩
theorem splitn : WormCoverage.split cn.box 3 (-5439393586742557) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (-5439393586742557) splitn arean0 arean1
def cuts : List Cut := [cn]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  have hc : c = cn := List.mem_singleton.mp h
  subst c
  exact arean
#print axioms covers
end FifthStrict.CloudFourTree11191

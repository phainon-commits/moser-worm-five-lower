import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree32206
def cn0 : Cut := ⟨32206,[(66026219018932111,70742377520284405),(84890853024341283,86659412462348393),(0,3537118876014220),(13598483966856391,16318180760227669),(-9687242798473938,-8610882487532389),(9518938776799473,10878787173485113),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨3253527840696299,[0, 8, 2, 5, 10, 1, 7, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨31464465521956049,[0, 8, 2, 5, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6624732361755186,[0, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨30714868313520400,[0, 9, 2, 5, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨32206,[(70742377520284405,75458536021636699),(84890853024341283,86659412462348393),(0,3537118876014220),(13598483966856391,16318180760227669),(-9687242798473938,-8610882487532389),(9518938776799473,10878787173485113),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨3253527840696299,[0, 8, 2, 5, 10, 1, 7, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨31464465521956049,[0, 8, 2, 5, 1, 3, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨6624732361755186,[0, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨30714868313520400,[0, 9, 2, 5, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨32206,[(66026219018932111,75458536021636699),(84890853024341283,86659412462348393),(0,3537118876014220),(13598483966856391,16318180760227669),(-9687242798473938,-8610882487532389),(9518938776799473,10878787173485113),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
theorem splitn : WormCoverage.split cn.box 0 (70742377520284405) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 0 (70742377520284405) splitn arean0 arean1
end FifthStrict.CloudFourTree32206

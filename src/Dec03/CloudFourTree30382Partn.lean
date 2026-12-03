import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree30382
def cn0 : Cut := ⟨30382,[(66026219018932111,70742377520284405),(339563412097365133,367860363105478894),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485112),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(0,2152720621883097)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨10318908098548915,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1469605334973909,[0, 2, 1, 8, 12]⟩,.terminal⟩,⟨⟨7686519816936098,[0, 2, 7, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨29961139394700210,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10268288863716369,[0, 6, 2, 10, 11, 8, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12353132529052431,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (1,3) .done .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨30382,[(66026219018932111,70742377520284405),(339563412097365133,367860363105478894),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485112,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(0,2152720621883097)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨10318908098548915,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1469605334973909,[0, 2, 1, 8, 12]⟩,.terminal⟩,⟨⟨7686519816936098,[0, 2, 7, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨29961139394700210,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10268288863716369,[0, 6, 2, 10, 11, 8, 4, 12]⟩,(.cut 1 3 true (.side 2 true) .terminal (.cut 3 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12353132529052431,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done .done) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨30382,[(66026219018932111,70742377520284405),(339563412097365133,367860363105478894),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(0,2152720621883097)]⟩
theorem splitn : WormCoverage.split cn.box 5 (10878787173485112) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (10878787173485112) splitn arean0 arean1
end FifthStrict.CloudFourTree30382

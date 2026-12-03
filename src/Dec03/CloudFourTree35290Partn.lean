import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35290
def cn0 : Cut := ⟨35290,[(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(221069929750888758,222838489188895868),(0,5439393586742556),(-7534522176590841,-6458161865649292),(0,10878787173485113),(-8610882487532389,-1883155324315029),(-5439393586742557,0),(0,1076360310941548)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨40512964336789321,[2, 7, 1, 4, 10, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨31544629701138614,[10, 0, 2, 1, 8, 5]⟩,(.rotate 2 .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (1,0) (.branch (1,1) .done .done) .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨35290,[(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(221069929750888758,222838489188895868),(5439393586742556,10878787173485113),(-7534522176590841,-6458161865649292),(0,10878787173485113),(-8610882487532389,-1883155324315029),(-5439393586742557,0),(0,1076360310941548)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨26124407147647260,[2, 7, 1, 4, 10, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨20341260214473383,[10, 0, 2, 1, 8, 5]⟩,(.rotate 2 .terminal)⟩,⟨⟨25591926675807292,[10, 0, 6, 2, 1, 3, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 4 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨35290,[(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(221069929750888758,222838489188895868),(0,10878787173485113),(-7534522176590841,-6458161865649292),(0,10878787173485113),(-8610882487532389,-1883155324315029),(-5439393586742557,0),(0,1076360310941548)]⟩
theorem splitn : WormCoverage.split cn.box 3 (5439393586742556) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (5439393586742556) splitn arean0 arean1
end FifthStrict.CloudFourTree35290

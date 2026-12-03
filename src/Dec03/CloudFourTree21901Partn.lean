import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree21901
def cn0 : Cut := ⟨21901,[(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨3500782453326343,[0, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨21527005487900986,[0, 2, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1415073518315365,[0, 9, 5, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨13418489730860472,[0, 9, 2, 1, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32196242847524767,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨21901,[(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨26057303945545004,[0, 9, 5, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨45531046572437114,[0, 2, 10, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨469243519945817,[0, 9, 5, 10, 11, 4]⟩,(.rotate 5 .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (2,0) (.branch (0,1) (.branch (1,1) .done (.branch (0,3) .done .done)) .done) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨21901,[(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 7 (2719696793371278) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 7 (2719696793371278) splitn arean0 arean1
end FifthStrict.CloudFourTree21901

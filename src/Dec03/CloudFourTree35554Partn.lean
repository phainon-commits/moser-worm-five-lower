import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35554
def cn0 : Cut := ⟨35554,[(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-4340219841528600),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 1, 3, 4, 12]⟩,.terminal⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨35554,[(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-4340219841528600),(-2719696793371279,0),(-4305441243766195,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨11142560121356441,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1030712401579273,[0, 6, 7, 1, 3, 4, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10888988583245844,[0, 9, 6, 2, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨48995332931746376,[0, 9, 2, 1, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (2,0) .done .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨35554,[(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-4340219841528600),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 7 (-2719696793371279) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 7 (-2719696793371279) splitn arean0 arean1
end FifthStrict.CloudFourTree35554

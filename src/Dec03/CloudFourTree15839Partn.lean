import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree15839
def cn0 : Cut := ⟨15839,[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-16318180760227671,-13598483966856393),(0,538180155470774),(-16318180760227671,-13598483966856393),(-3630401379363243,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨9191527615130066,[4, 0, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14630900948249325,[9, 6, 2, 1, 11, 5, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19462427835783470,[4, 9, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨28772737638765073,[0, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn10 : Cut := ⟨15839,[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-16318180760227671,-13598483966856393),(0,538180155470774),(-16318180760227671,-13598483966856393),(-3630401379363243,-1815200689681622),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def tn10 : CornerProof.Search := .done
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨15839,[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-16318180760227671,-13598483966856393),(0,538180155470774),(-16318180760227671,-13598483966856393),(-1815200689681622,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨9191527615130066,[4, 0, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14630900948249325,[9, 6, 2, 1, 11, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19462427835783470,[4, 9, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨28772737638765073,[0, 6, 2, 10, 1, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def tn11 : CornerProof.Search := .done
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨15839,[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-16318180760227671,-13598483966856393),(0,538180155470774),(-16318180760227671,-13598483966856393),(-3630401379363243,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
theorem splitn1 : WormCoverage.split cn1.box 6 (-1815200689681622) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 6 (-1815200689681622) splitn1 arean10 arean11
def cn : Cut := ⟨15839,[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-16318180760227671,-13598483966856393),(0,538180155470774),(-16318180760227671,-13598483966856393),(-3630401379363243,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 8 (2152720621883097) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 8 (2152720621883097) splitn arean0 arean1
end FifthStrict.CloudFourTree15839

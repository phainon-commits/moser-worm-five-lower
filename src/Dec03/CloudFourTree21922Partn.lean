import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree21922
def cn0 : Cut := ⟨21922,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨1077836554870603,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4703727489135042,[2, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21556819656195144,[0, 2, 10, 1, 3, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5444686072909454,[0, 9, 6, 2, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨39274524264817691,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨21922,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨18004517035438780,[0, 2, 7, 10, 11, 4]⟩,.terminal⟩,⟨⟨26527133221672755,[0, 2, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11758920100227388,[0, 2, 10, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15767023680589011,[0, 2, 10, 1, 3, 5]⟩,.terminal⟩]
def tn1 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done (.branch (1,1) (.branch (0,3) .done (.branch (1,3) .done (.branch (0,0) .done (.branch (1,0) .done .done)))) .done)) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨21922,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 7 (2719696793371278) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 7 (2719696793371278) splitn arean0 arean1
end FifthStrict.CloudFourTree21922

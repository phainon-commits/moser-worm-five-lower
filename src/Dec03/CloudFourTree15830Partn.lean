import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree15830
def cn0 : Cut := ⟨15830,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(5439393586742556,10878787173485113),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨37259676951244185,[9, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨13683085288489933,[2, 7, 1, 3, 4, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨1610585586974136,[0, 2, 1, 11, 4, 5]⟩,(.cut 1 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19504246211219680,[0, 2, 1, 3, 4, 5, 12]⟩,(.cut 1 3 true (.side 1 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩]
def tn0 : CornerProof.Search := (.branch (0,0) (.branch (2,0) .done (.branch (1,0) .done .done)) .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨15830,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨51087947519351450,[9, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨18761320556694763,[2, 7, 1, 3, 4, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨2208325961881722,[0, 2, 1, 11, 4, 5]⟩,(.cut 1 3 true (.side 1 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (0,0) (.branch (2,0) .done (.branch (1,0) .done .done)) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨15830,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 2 (7074237752028440) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (7074237752028440) splitn arean0 arean1
end FifthStrict.CloudFourTree15830

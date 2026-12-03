import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree21924
def cn0 : Cut := ⟨21924,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨21988422378685774,[9, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨22011845204030961,[0, 6, 2, 1, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1721955640980751,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨25838418483246068,[9, 2, 7, 1, 4, 12]⟩,.terminal⟩,⟨⟨496952330984379,[9, 2, 1, 3, 4, 12]⟩,.terminal⟩]
def tn0 : CornerProof.Search := (.branch (2,0) .done (.branch (2,1) .done .done))
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨21924,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨1706289743576153,[9, 2, 7, 1, 4, 0]⟩,.terminal⟩,⟨⟨275554940957281,[0, 9, 2, 1, 5]⟩,.terminal⟩,⟨⟨19884247102021217,[0, 9, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨50191502251373282,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨21924,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 2 (7074237752028440) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (7074237752028440) splitn arean0 arean1
end FifthStrict.CloudFourTree21924

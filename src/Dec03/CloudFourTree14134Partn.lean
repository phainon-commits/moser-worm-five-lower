import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14134
def cn0 : Cut := ⟨14134,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 7, 1, 5]⟩,.terminal⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨14134,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨2691080633108590,[0, 9, 2, 7, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25449796530331993,[0, 6, 7, 1, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨600001175642080,[0, 6, 2, 7, 11, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨43316715698845272,[0, 6, 2, 7, 1, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨14134,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 5 (2719696793371278) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (2719696793371278) splitn arean0 arean1
end FifthStrict.CloudFourTree14134

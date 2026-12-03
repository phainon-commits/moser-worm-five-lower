import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35386
def cn0 : Cut := ⟨35386,[(9432317002704587,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,4843621399236968),(-2039772595028460,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨11485242738732032,[5, 6, 0, 7, 8, 1]⟩,.terminal⟩,⟨⟨31666199690245376,[0, 7, 1, 5, 6]⟩,.terminal⟩,⟨⟨5358564380640512,[0, 7, 1, 5, 4]⟩,.terminal⟩,⟨⟨18500953591729664,[0, 7, 1, 4, 6]⟩,.terminal⟩,⟨⟨5046633636580352,[0, 2, 1, 5, 4]⟩,.terminal⟩]
def tn0 : CornerProof.Search := (.branch (0,1) (.branch (1,0) .done (.branch (1,1) (.branch (1,3) .done .done) (.branch (1,3) .done .done))) .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨35386,[(9432317002704587,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,4843621399236968),(-2039772595028460,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨6404562023093760,[5, 6, 0, 7, 8, 1]⟩,.terminal⟩,⟨⟨27445883842273536,[0, 7, 1, 5, 6]⟩,.terminal⟩,⟨⟨28518893538844928,[0, 7, 1, 4, 6]⟩,.terminal⟩,⟨⟨9688254633715712,[0, 2, 1, 5, 4]⟩,.terminal⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨35386,[(9432317002704587,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,4843621399236968),(-2039772595028460,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 3 (8159090380113834) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (8159090380113834) splitn arean0 arean1
end FifthStrict.CloudFourTree35386

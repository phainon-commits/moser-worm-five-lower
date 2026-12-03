import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree16336
def cn0 : Cut := ⟨16336,[(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-10878787173485114,-5439393586742557),(913727762349825,8610882487532388),(-8159090380113836,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨25074276493214617,[0, 9, 2, 5, 10, 1, 11, 6, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨27454890298162435,[0, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨19528427246550882,[0, 2, 5, 3, 10, 1, 11, 7]⟩,(.cut 4 7 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩]
def tn0 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) .done (.branch (2,3) .done (.branch (0,3) .done .done))))
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨16336,[(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,0),(913727762349825,8610882487532388),(-8159090380113836,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨24699969097883393,[0, 9, 2, 5, 10, 1, 11, 6, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1075671728572922,[0, 9, 5, 3, 1, 4, 8]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨27045045233265323,[0, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨19236907978206297,[0, 2, 5, 3, 10, 1, 11, 7]⟩,(.cut 2 7 true (.side 3 true) (.cut 2 4 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (0,1) .done .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨16336,[(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-10878787173485114,0),(913727762349825,8610882487532388),(-8159090380113836,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]⟩
theorem splitn : WormCoverage.split cn.box 3 (-5439393586742557) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (-5439393586742557) splitn arean0 arean1
end FifthStrict.CloudFourTree16336

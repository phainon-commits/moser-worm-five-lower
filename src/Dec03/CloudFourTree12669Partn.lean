import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree12669
def cn0 : Cut := ⟨12669,[(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,15069044353181679),(-6119317785085377,-5439393586742557),(0,2152720621883097)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨29705438020577197,[5, 12, 0, 9, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10134732985336098,[4, 12, 0, 9, 7, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨32217423032014639,[9, 2, 7, 1, 11, 5, 12, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (0,3) .done .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨12669,[(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,15069044353181679),(-6119317785085377,-5439393586742557),(0,2152720621883097)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨29705438020577197,[5, 12, 0, 9, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10134732985336098,[4, 12, 0, 9, 7, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨32217423032014639,[9, 2, 7, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done .done) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨12669,[(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,15069044353181679),(-6119317785085377,-5439393586742557),(0,2152720621883097)]⟩
theorem splitn : WormCoverage.split cn.box 3 (-13598483966856393) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (-13598483966856393) splitn arean0 arean1
end FifthStrict.CloudFourTree12669

import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree16085
def cn0 : Cut := ⟨16085,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,14148475504056880),(-19717801751941769,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-6458161865649292,-3229080932824646)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨21288563068649993,[4, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3260697715418261,[4, 0, 9, 6, 2, 7, 1, 12]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25182741575225019,[2, 7, 10, 1, 8, 5, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18708607567396468,[2, 7, 1, 8, 5, 4, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨3616984111238192,[4, 0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 2 5 true (.side 6 true) .terminal (.cut 3 6 true (.side 4 true) .terminal .terminal))⟩]
def tn0 : CornerProof.Search := (.branch (1,0) .done .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨16085,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,14148475504056880),(-19717801751941769,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-3229080932824646,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨21288563068649993,[4, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3260697715418261,[4, 0, 9, 6, 2, 7, 1, 12]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25182741575225019,[2, 7, 10, 1, 8, 5, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18708607567396468,[2, 7, 1, 8, 5, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3616984111238192,[4, 0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 4 7 true (.side 7 true) .terminal (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩]
def tn1 : CornerProof.Search := (.branch (1,0) .done .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨16085,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,14148475504056880),(-19717801751941769,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-6458161865649292,0)]⟩
theorem splitn : WormCoverage.split cn.box 8 (-3229080932824646) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 8 (-3229080932824646) splitn arean0 arean1
end FifthStrict.CloudFourTree16085

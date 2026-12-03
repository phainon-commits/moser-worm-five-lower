import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree02758
def cn00 : Cut := ⟨2758,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-6458161865649292,-3229080932824646)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨485792339535953,[4, 0, 6, 2, 7, 10, 1, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8709534890914587,[4, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20019083886077457,[4, 0, 6, 2, 7, 10, 1, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13310255693685162,[4, 0, 6, 2, 7, 1, 11, 8]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20630471459225610,[4, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7773317015780583,[4, 0, 6, 2, 7, 1, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1129138752708579,[4, 9, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def tn00 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (0,0) .done (.branch (0,1) .done .done))) (.branch (1,0) .done .done))
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨2758,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-6458161865649292,-3229080932824646)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨8768650705111318,[4, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20154963064267862,[4, 0, 6, 2, 7, 10, 1, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13400598819047652,[4, 0, 6, 2, 7, 1, 11, 8]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20770500419767093,[4, 9, 6, 2, 7, 1, 8, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨7826078267690433,[4, 0, 6, 2, 7, 1, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1136802762043576,[4, 9, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩]
def tn01 : CornerProof.Search := (.branch (1,0) .done .done)
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨2758,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-6458161865649292,-3229080932824646)]⟩
theorem splitn0 : WormCoverage.split cn0.box 2 (7074237752028440) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 2 (7074237752028440) splitn0 arean00 arean01
def cn10 : Cut := ⟨2758,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-3229080932824646,0)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨485792339535953,[4, 0, 6, 2, 7, 10, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8709534890914587,[4, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20019083886077457,[4, 0, 6, 2, 7, 10, 1, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13310255693685162,[4, 0, 6, 2, 7, 1, 11, 8]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20630471459225610,[4, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7773317015780583,[4, 0, 6, 2, 7, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1129138752708579,[4, 9, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def tn10 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (0,0) .done (.branch (0,1) .done .done))) (.branch (1,0) .done .done))
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨2758,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-3229080932824646,0)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨8768650705111318,[4, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20154963064267862,[4, 0, 6, 2, 7, 10, 1, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13400598819047652,[4, 0, 6, 2, 7, 1, 11, 8]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20770500419767093,[4, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7826078267690433,[4, 0, 6, 2, 7, 1, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1136802762043576,[4, 9, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def tn11 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done .done) .done)
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨2758,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-3229080932824646,0)]⟩
theorem splitn1 : WormCoverage.split cn1.box 2 (7074237752028440) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 2 (7074237752028440) splitn1 arean10 arean11
def cn : Cut := ⟨2758,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-6458161865649292,0)]⟩
theorem splitn : WormCoverage.split cn.box 8 (-3229080932824646) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 8 (-3229080932824646) splitn arean0 arean1
end FifthStrict.CloudFourTree02758

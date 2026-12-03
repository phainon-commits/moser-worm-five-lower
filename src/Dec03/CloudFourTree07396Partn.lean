import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree07396
def cn00 : Cut := ⟨7396,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-6458161865649292,-3229080932824646)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def tn00 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨7396,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-6458161865649292,-3229080932824646)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨16025561932483860,[4, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2536595420501953,[4, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨194306616972598,[4, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2559571344648917,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21839512334187447,[2, 7, 10, 1, 8, 5, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11740126038550415,[4, 0, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17161920350582743,[4, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def tn01 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done .done) .done)
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨7396,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-6458161865649292,-3229080932824646)]⟩
theorem splitn0 : WormCoverage.split cn0.box 2 (7074237752028440) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 2 (7074237752028440) splitn0 arean00 arean01
def cn1000 : Cut := ⟨7396,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-3229080932824646,0)]⟩
def fn1000 : AnnotatedLeaf := [⟨⟨16025561932483860,[4, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2536595420501953,[4, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨194306616972598,[4, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2559571344648917,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 3 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21839512334187447,[2, 7, 10, 1, 8, 5, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11740126038550415,[4, 0, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) .terminal)⟩,⟨⟨17161920350582743,[4, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) .terminal)⟩]
def tn1000 : CornerProof.Search := (.branch (2,3) (.branch (0,1) .done .done) .done)
theorem checkn1000 : CornerKernel.rawCheck fn1000 tn1000 cn1000.box = true := by decide +kernel
theorem arean1000 : StrictCut cn1000 := physical cn1000 fn1000 tn1000 checkn1000
def cn1001 : Cut := ⟨7396,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-3229080932824646,0)]⟩
def fn1001 : AnnotatedLeaf := [⟨⟨16615773963196052,[4, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2630016739550680,[4, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨201462815517608,[4, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22643848742410161,[2, 7, 10, 1, 8, 5, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨12172507983047756,[4, 0, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17793983794205676,[4, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def tn1001 : CornerProof.Search := (.branch (2,1) .done (.branch (0,0) .done (.branch (2,3) .done (.branch (0,1) (.branch (0,3) (.branch (1,1) (.branch (1,0) .done .done) .done) .done) .done))))
theorem checkn1001 : CornerKernel.rawCheck fn1001 tn1001 cn1001.box = true := by decide +kernel
theorem arean1001 : StrictCut cn1001 := physical cn1001 fn1001 tn1001 checkn1001
def cn100 : Cut := ⟨7396,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-3229080932824646,0)]⟩
theorem splitn100 : WormCoverage.split cn100.box 7 (-2719696793371279) = some (cn1000.box,cn1001.box) := by decide +kernel
theorem arean100 : StrictCut cn100 :=
  CloudFourSplit.join cn100 cn1000 cn1001 7 (-2719696793371279) splitn100 arean1000 arean1001
def cn101 : Cut := ⟨7396,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-13598483966856393,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-3229080932824646,0)]⟩
def fn101 : AnnotatedLeaf := [⟨⟨16615773963196052,[4, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2630016739550680,[4, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨201462815517608,[4, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22643848742410161,[2, 7, 10, 1, 8, 5, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨12172507983047756,[4, 0, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17793983794205676,[4, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def tn101 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (0,0) .done (.branch (2,0) (.branch (2,3) .done .done) .done)) .done))
theorem checkn101 : CornerKernel.rawCheck fn101 tn101 cn101.box = true := by decide +kernel
theorem arean101 : StrictCut cn101 := physical cn101 fn101 tn101 checkn101
def cn10 : Cut := ⟨7396,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-3229080932824646,0)]⟩
theorem splitn10 : WormCoverage.split cn10.box 5 (-13598483966856393) = some (cn100.box,cn101.box) := by decide +kernel
theorem arean10 : StrictCut cn10 :=
  CloudFourSplit.join cn10 cn100 cn101 5 (-13598483966856393) splitn10 arean100 arean101
def cn11 : Cut := ⟨7396,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-3229080932824646,0)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨16025561932483860,[4, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2536595420501953,[4, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨194306616972598,[4, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨2559571344648917,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21839512334187447,[2, 7, 10, 1, 8, 5, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11740126038550415,[4, 0, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17161920350582743,[4, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩]
def tn11 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (2,3) .done (.branch (0,1) (.branch (0,3) .done .done) .done))) .done)
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨7396,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-3229080932824646,0)]⟩
theorem splitn1 : WormCoverage.split cn1.box 2 (7074237752028440) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 2 (7074237752028440) splitn1 arean10 arean11
def cn : Cut := ⟨7396,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-6458161865649292,0)]⟩
theorem splitn : WormCoverage.split cn.box 8 (-3229080932824646) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 8 (-3229080932824646) splitn arean0 arean1
end FifthStrict.CloudFourTree07396

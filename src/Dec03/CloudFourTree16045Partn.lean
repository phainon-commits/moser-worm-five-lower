import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree16045
def cn0 : Cut := ⟨16045,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,14148475504056880),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-5439393586742557,0),(-6458161865649292,-2152720621883098)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨27104922897537349,[4, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9024151610298713,[4, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18243308281661629,[4, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17685211248430243,[4, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (0,0) .done .done)) .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn10 : Cut := ⟨16045,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,14148475504056880),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-6458161865649292,-2152720621883098)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨27104922897537349,[4, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9024151610298713,[4, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18243308281661629,[4, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17685211248430243,[4, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def tn10 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,3) (.branch (0,0) .done (.branch (1,3) .done .done)) .done)) .done)
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨16045,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,14148475504056880),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-6458161865649292,-2152720621883098)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨26774976541345307,[4, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8914301235413008,[4, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18021233748737233,[4, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨877152120249708,[4, 6, 2, 7, 10, 1, 12]⟩,(.cut 1 3 true (.side 2 true) .terminal (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨17469930392182678,[4, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def tn11 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (0,0) .done .done)) .done)
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨16045,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,14148475504056880),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-5439393586742557,0),(-6458161865649292,-2152720621883098)]⟩
theorem splitn1 : WormCoverage.split cn1.box 7 (-2719696793371279) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 7 (-2719696793371279) splitn1 arean10 arean11
def cn : Cut := ⟨16045,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,14148475504056880),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-10878787173485114),(-11839963420357035,-11301783264886261),(-5439393586742557,0),(-6458161865649292,-2152720621883098)]⟩
theorem splitn : WormCoverage.split cn.box 5 (-13598483966856393) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (-13598483966856393) splitn arean0 arean1
end FifthStrict.CloudFourTree16045

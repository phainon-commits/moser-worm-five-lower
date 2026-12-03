import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree11474
def cn00 : Cut := ⟨11474,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,8842797190035550),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨14351201413229070,[4, 0, 9, 6, 2, 7, 1, 11, 3]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨13251363513170866,[4, 9, 6, 2, 7, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18021984588867108,[4, 0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6185586217975101,[4, 0, 6, 2, 7, 10, 1, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨20247458304685788,[4, 0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def tn00 : CornerProof.Search := (.branch (1,3) .done .done)
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨11474,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(8842797190035550,14148475504056880),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨15698823819330462,[4, 0, 9, 6, 2, 7, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨14495707722937304,[4, 9, 6, 2, 7, 1, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19714304941362717,[4, 0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22148757554297451,[4, 0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def tn01 : CornerProof.Search := .done
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨11474,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,14148475504056880),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 2 (8842797190035550) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 2 (8842797190035550) splitn0 arean00 arean01
def cn1 : Cut := ⟨11474,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,14148475504056880),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨14351201413229070,[4, 0, 9, 6, 2, 7, 1, 11, 3]⟩,(.cut 3 8 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13251363513170866,[4, 9, 6, 2, 7, 1, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18021984588867108,[4, 0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6185586217975101,[4, 0, 6, 2, 7, 10, 1, 12]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20247458304685788,[4, 0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def tn1 : CornerProof.Search := (.branch (1,3) .done (.branch (1,0) .done .done))
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨11474,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,14148475504056880),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 7 (-2719696793371279) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 7 (-2719696793371279) splitn arean0 arean1
end FifthStrict.CloudFourTree11474

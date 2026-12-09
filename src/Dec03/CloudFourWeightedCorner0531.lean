import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0531
def c16701 : Cut := ⟨16701,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f16701 : AnnotatedLeaf := [⟨⟨246256971739806,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9307644834234013,[0, 9, 6, 2, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9631403135068531,[0, 9, 6, 2, 10, 1, 11, 12]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨52872289096885584,[2, 7, 1, 5, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩]
def t16701 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done (.branch (1,0) .done .done)))
def c16735 : Cut := ⟨16735,[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,10611356628042660),(-19037877553598949,-18357953355256130),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f16735 : AnnotatedLeaf := [⟨⟨18401667130320765,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26553069533460103,[4, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨11862717539366831,[4, 0, 6, 2, 7, 10, 1, 12]⟩,(.cut 2 4 true (.side 2 true) .terminal (.cut 3 6 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15240139834780234,[2, 7, 1, 8, 5, 4, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩]
def t16735 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done (.branch (0,1) .done .done)))
def c16741 : Cut := ⟨16741,[(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,14148475504056880),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f16741 : AnnotatedLeaf := [⟨⟨30987090992111901,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨28156441503538740,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨550774020917979,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 1 3 true (.side 2 true) .terminal (.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal)))⟩,⟨⟨12363287521359315,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t16741 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)
def c16742 : Cut := ⟨16742,[(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,14148475504056880),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-15943365258504044,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-4305441243766195,-1186153025825258)]⟩
def f16742 : AnnotatedLeaf := [⟨⟨21354953138099009,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14919411009473810,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨18716915682590769,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17066314207764346,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t16742 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)
def c16752 : Cut := ⟨16752,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-10878787173485114),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f16752 : AnnotatedLeaf := [⟨⟨11367600383050126,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8781435606860759,[6, 2, 7, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨4989418123327293,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨46919139924689755,[2, 7, 10, 1, 5, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩]
def t16752 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done (.branch (1,0) .done .done)))
def c16927 : Cut := ⟨16927,[(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f16927 : AnnotatedLeaf := [⟨⟨5764659980962694,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9663108836733189,[6, 2, 10, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨24408945192926019,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨32220880027306032,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16927 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) .done (.branch (0,0) .done .done)))
def c16994 : Cut := ⟨16994,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f16994 : AnnotatedLeaf := [⟨⟨22698498518807411,[0, 9, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2321454791365169,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11884627311215127,[0, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨35153013416540228,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16994 : CornerProof.Search := (.branch (1,1) (.branch (2,1) .done (.branch (0,1) .done .done)) .done)
def c16998 : Cut := ⟨16998,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f16998 : AnnotatedLeaf := [⟨⟨22698498518807411,[0, 9, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2321454791365169,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨11884627311215127,[0, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨35153013416540228,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t16998 : CornerProof.Search := (.branch (1,1) (.branch (2,1) .done (.branch (0,1) .done .done)) .done)
def cuts : List Cut := [c16701,c16735,c16741,c16742,c16752,c16927,c16994,c16998]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16701,t16701,c16701.box),(f16735,t16735,c16735.box),(f16741,t16741,c16741.box),(f16742,t16742,c16742.box),(f16752,t16752,c16752.box),(f16927,t16927,c16927.box),(f16994,t16994,c16994.box),(f16998,t16998,c16998.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16701 : FifthStrict.CornerKernel.rawCheck f16701 t16701 c16701.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16701 : StrictCut c16701 := physical c16701 f16701 t16701 check16701
theorem check16735 : FifthStrict.CornerKernel.rawCheck f16735 t16735 c16735.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16735 : StrictCut c16735 := physical c16735 f16735 t16735 check16735
theorem check16741 : FifthStrict.CornerKernel.rawCheck f16741 t16741 c16741.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16741 : StrictCut c16741 := physical c16741 f16741 t16741 check16741
theorem check16742 : FifthStrict.CornerKernel.rawCheck f16742 t16742 c16742.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16742 : StrictCut c16742 := physical c16742 f16742 t16742 check16742
theorem check16752 : FifthStrict.CornerKernel.rawCheck f16752 t16752 c16752.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16752 : StrictCut c16752 := physical c16752 f16752 t16752 check16752
theorem check16927 : FifthStrict.CornerKernel.rawCheck f16927 t16927 c16927.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16927 : StrictCut c16927 := physical c16927 f16927 t16927 check16927
theorem check16994 : FifthStrict.CornerKernel.rawCheck f16994 t16994 c16994.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16994 : StrictCut c16994 := physical c16994 f16994 t16994 check16994
theorem check16998 : FifthStrict.CornerKernel.rawCheck f16998 t16998 c16998.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16998 : StrictCut c16998 := physical c16998 f16998 t16998 check16998
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16701
  · exact area16735
  · exact area16741
  · exact area16742
  · exact area16752
  · exact area16927
  · exact area16994
  · exact area16998
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0531

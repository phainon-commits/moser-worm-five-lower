import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0859
def c5498 : Cut := ⟨5498,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-7534522176590841,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f5498 : AnnotatedLeaf := [⟨⟨5630305066056869,[0, 2, 7, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5253464097422431,[0, 6, 2, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1476293432622133,[0, 9, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨21971372399014896,[0, 2, 1, 11, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨37726159042811604,[0, 9, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t5498 : CornerProof.Search := (.branch (1,1) (.branch (0,3) .done (.branch (1,0) (.branch (2,0) .done (.branch (1,3) .done .done)) .done)) .done)
def c6103 : Cut := ⟨6103,[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6103 : AnnotatedLeaf := [⟨⟨11293732569428510,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨13429562893404947,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6263880403040892,[0, 9, 6, 2, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨29664553105493226,[0, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11405865066560358,[0, 9, 6, 2, 7, 1, 3, 8, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩]
def t6103 : CornerProof.Search := (.branch (1,1) (.branch (0,1) (.branch (0,3) .done .done) (.branch (0,3) (.branch (1,3) .done .done) .done)) .done)
def c6125 : Cut := ⟨6125,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f6125 : AnnotatedLeaf := [⟨⟨21747040247297821,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17870367844963934,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5070258817502504,[2, 7, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨25816931629279898,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1552995498883776,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t6125 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) (.branch (0,1) (.branch (1,1) .done (.branch (1,0) .done .done)) .done) .done))
def c6209 : Cut := ⟨6209,[(0,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]⟩
def f6209 : AnnotatedLeaf := [⟨⟨16665532230559680,[5, 12, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨26640839168315883,[5, 9, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15534650838126026,[5, 0, 7, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2544374614239100,[0, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10672197186687245,[4, 12, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def t6209 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done (.branch (1,0) (.branch (0,1) (.branch (0,0) .done .done) .done) .done)) .done)
def c6712 : Cut := ⟨6712,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f6712 : AnnotatedLeaf := [⟨⟨28403685880242404,[2, 7, 10, 1, 11, 8, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨7295610820749242,[4, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14065318371195420,[2, 7, 10, 1, 11, 5, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9086067723481317,[2, 7, 10, 1, 8, 5, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13206911242259551,[4, 9, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t6712 : CornerProof.Search := (.branch (0,0) .done (.branch (1,0) (.branch (0,3) (.branch (2,0) (.branch (2,3) .done .done) .done) .done) .done))
def c6781 : Cut := ⟨6781,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-7534522176590841,-6996342021120067),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f6781 : AnnotatedLeaf := [⟨⟨1006372498228393,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10715506744349888,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10595534309161225,[6, 2, 7, 1, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨49276730469324304,[0, 9, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨463450016864123,[0, 9, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6781 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) (.branch (1,0) (.branch (1,3) (.branch (1,1) .done .done) .done) .done) .done))
def c6914 : Cut := ⟨6914,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6996342021120067),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f6914 : AnnotatedLeaf := [⟨⟨20821671673510434,[0, 9, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18329637099015064,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7640792075400421,[0, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17340469862577161,[0, 9, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7925023327424853,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6914 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done (.branch (2,1) .done (.branch (2,3) .done (.branch (0,0) .done .done)))) .done)
def c6923 : Cut := ⟨6923,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f6923 : AnnotatedLeaf := [⟨⟨11703618562934258,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22728312348340604,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.rotate 8 .terminal)⟩,⟨⟨9830425633340536,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14186609258367486,[0, 9, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13608628234945051,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 6 true (.side 12 true) .terminal .terminal))⟩]
def t6923 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (1,1) .done (.branch (1,0) (.branch (1,3) .done .done) .done)) .done))
def cuts : List Cut := [c5498,c6103,c6125,c6209,c6712,c6781,c6914,c6923]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f5498,t5498,c5498.box),(f6103,t6103,c6103.box),(f6125,t6125,c6125.box),(f6209,t6209,c6209.box),(f6712,t6712,c6712.box),(f6781,t6781,c6781.box),(f6914,t6914,c6914.box),(f6923,t6923,c6923.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check5498 : FifthStrict.CornerKernel.rawCheck f5498 t5498 c5498.box = true := check_of_batch batchCheckOK 0 rfl
theorem area5498 : StrictCut c5498 := physical c5498 f5498 t5498 check5498
theorem check6103 : FifthStrict.CornerKernel.rawCheck f6103 t6103 c6103.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6103 : StrictCut c6103 := physical c6103 f6103 t6103 check6103
theorem check6125 : FifthStrict.CornerKernel.rawCheck f6125 t6125 c6125.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6125 : StrictCut c6125 := physical c6125 f6125 t6125 check6125
theorem check6209 : FifthStrict.CornerKernel.rawCheck f6209 t6209 c6209.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6209 : StrictCut c6209 := physical c6209 f6209 t6209 check6209
theorem check6712 : FifthStrict.CornerKernel.rawCheck f6712 t6712 c6712.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6712 : StrictCut c6712 := physical c6712 f6712 t6712 check6712
theorem check6781 : FifthStrict.CornerKernel.rawCheck f6781 t6781 c6781.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6781 : StrictCut c6781 := physical c6781 f6781 t6781 check6781
theorem check6914 : FifthStrict.CornerKernel.rawCheck f6914 t6914 c6914.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6914 : StrictCut c6914 := physical c6914 f6914 t6914 check6914
theorem check6923 : FifthStrict.CornerKernel.rawCheck f6923 t6923 c6923.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6923 : StrictCut c6923 := physical c6923 f6923 t6923 check6923
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area5498
  · exact area6103
  · exact area6125
  · exact area6209
  · exact area6712
  · exact area6781
  · exact area6914
  · exact area6923
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0859

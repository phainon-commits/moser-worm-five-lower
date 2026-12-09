import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0514
def c4015 : Cut := ⟨4015,[(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]⟩
def f4015 : AnnotatedLeaf := [⟨⟨18293165777981476,[0, 9, 5, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7383936432743160,[0, 9, 5, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29790752584298878,[0, 9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16589739242904420,[0, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t4015 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done (.branch (2,0) .done .done)))
def c4050 : Cut := ⟨4050,[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8072702332061615,-7534522176590841),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f4050 : AnnotatedLeaf := [⟨⟨3247987040812359,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨28142712730448392,[0, 6, 2, 7, 10, 1, 3, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨10214893888088995,[0, 9, 6, 2, 7, 10, 11, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨30452000378578188,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t4050 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) (.branch (1,3) .done .done) .done))
def c4160 : Cut := ⟨4160,[(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(0,3537118876014220),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f4160 : AnnotatedLeaf := [⟨⟨16345588514638342,[2, 7, 10, 1, 12, 0, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨20158852251831485,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨26120965388725632,[6, 2, 7, 10, 1, 3, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9432187882732475,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩]
def t4160 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (1,0) .done .done) .done))
def c4430 : Cut := ⟨4430,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-9518938776799475),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f4430 : AnnotatedLeaf := [⟨⟨21148497157071099,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨14013560928672769,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14018687394143004,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22876848558041063,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t4430 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) (.branch (1,0) .done .done) .done))
def c4637 : Cut := ⟨4637,[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f4637 : AnnotatedLeaf := [⟨⟨6136064060011783,[2, 7, 1, 11, 5, 12, 0, 9, 6]⟩,(.rotate 8 .terminal)⟩,⟨⟨1121232160016035,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2159777077952043,[0, 9, 6, 2, 7, 1, 12]⟩,.terminal⟩,⟨⟨62640520739948074,[0, 9, 6, 2, 7, 1, 5, 4]⟩,(.rotate 2 .terminal)⟩]
def t4637 : CornerProof.Search := (.branch (2,0) .done (.branch (0,1) .done (.branch (2,3) .done .done)))
def c4839 : Cut := ⟨4839,[(63668139768255964,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f4839 : AnnotatedLeaf := [⟨⟨27798799516358614,[0, 9, 8, 3, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨34374043226931710,[0, 8, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨3857298637312879,[0, 9, 8, 10, 3, 1, 11, 6, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨6027452657324730,[0, 9, 2, 10, 3, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t4839 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) (.branch (0,0) .done .done) .done))
def c4934 : Cut := ⟨4934,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f4934 : AnnotatedLeaf := [⟨⟨227362029431181,[0, 6, 2, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5742081454446850,[2, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25882993382975524,[2, 7, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨40205157171074379,[2, 7, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t4934 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) (.branch (1,3) .done .done) .done))
def c5009 : Cut := ⟨5009,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f5009 : AnnotatedLeaf := [⟨⟨6900025380258166,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3829865738631753,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨17169371987666765,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨44158330931371250,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5009 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) .done (.branch (2,3) .done .done)))
def cuts : List Cut := [c4015,c4050,c4160,c4430,c4637,c4839,c4934,c5009]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f4015,t4015,c4015.box),(f4050,t4050,c4050.box),(f4160,t4160,c4160.box),(f4430,t4430,c4430.box),(f4637,t4637,c4637.box),(f4839,t4839,c4839.box),(f4934,t4934,c4934.box),(f5009,t5009,c5009.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check4015 : FifthStrict.CornerKernel.rawCheck f4015 t4015 c4015.box = true := check_of_batch batchCheckOK 0 rfl
theorem area4015 : StrictCut c4015 := physical c4015 f4015 t4015 check4015
theorem check4050 : FifthStrict.CornerKernel.rawCheck f4050 t4050 c4050.box = true := check_of_batch batchCheckOK 1 rfl
theorem area4050 : StrictCut c4050 := physical c4050 f4050 t4050 check4050
theorem check4160 : FifthStrict.CornerKernel.rawCheck f4160 t4160 c4160.box = true := check_of_batch batchCheckOK 2 rfl
theorem area4160 : StrictCut c4160 := physical c4160 f4160 t4160 check4160
theorem check4430 : FifthStrict.CornerKernel.rawCheck f4430 t4430 c4430.box = true := check_of_batch batchCheckOK 3 rfl
theorem area4430 : StrictCut c4430 := physical c4430 f4430 t4430 check4430
theorem check4637 : FifthStrict.CornerKernel.rawCheck f4637 t4637 c4637.box = true := check_of_batch batchCheckOK 4 rfl
theorem area4637 : StrictCut c4637 := physical c4637 f4637 t4637 check4637
theorem check4839 : FifthStrict.CornerKernel.rawCheck f4839 t4839 c4839.box = true := check_of_batch batchCheckOK 5 rfl
theorem area4839 : StrictCut c4839 := physical c4839 f4839 t4839 check4839
theorem check4934 : FifthStrict.CornerKernel.rawCheck f4934 t4934 c4934.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4934 : StrictCut c4934 := physical c4934 f4934 t4934 check4934
theorem check5009 : FifthStrict.CornerKernel.rawCheck f5009 t5009 c5009.box = true := check_of_batch batchCheckOK 7 rfl
theorem area5009 : StrictCut c5009 := physical c5009 f5009 t5009 check5009
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area4015
  · exact area4050
  · exact area4160
  · exact area4430
  · exact area4637
  · exact area4839
  · exact area4934
  · exact area5009
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0514

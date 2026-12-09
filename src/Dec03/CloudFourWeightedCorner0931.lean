import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0931
def c4052 : Cut := ⟨4052,[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8072702332061615,-7534522176590841),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f4052 : AnnotatedLeaf := [⟨⟨3247987040812359,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨28142712730448392,[0, 6, 2, 7, 10, 1, 3, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨10214893888088995,[0, 9, 6, 2, 7, 10, 11, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨30452000378578188,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t4052 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) (.branch (1,3) .done (.branch (0,3) (.branch (0,1) (.branch (1,1) .done .done) .done) .done)) .done))
def c4380 : Cut := ⟨4380,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15298294462713442,-14958332363542032),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f4380 : AnnotatedLeaf := [⟨⟨18990824756316540,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17599944791396384,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16127451746868912,[0, 9, 6, 2, 7, 1, 8, 5, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19339372743346098,[0, 9, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t4380 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) (.branch (0,3) .done (.branch (1,3) (.branch (1,1) .done (.branch (0,0) .done .done)) .done)) .done))
def c4837 : Cut := ⟨4837,[(63668139768255964,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f4837 : AnnotatedLeaf := [⟨⟨27798799516358614,[0, 9, 8, 3, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨34374043226931710,[0, 8, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨3857298637312879,[0, 9, 8, 10, 3, 1, 11, 6, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨6027452657324730,[0, 9, 2, 10, 3, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t4837 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) (.branch (0,0) (.branch (1,0) (.branch (0,3) .done (.branch (2,0) .done .done)) .done) .done) .done))
def c4913 : Cut := ⟨4913,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f4913 : AnnotatedLeaf := [⟨⟨227362029431181,[0, 6, 2, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5742081454446850,[2, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25882993382975524,[2, 7, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨40205157171074379,[2, 7, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t4913 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) (.branch (1,3) (.branch (0,3) (.branch (0,1) (.branch (0,0) .done .done) .done) .done) .done) .done))
def c5101 : Cut := ⟨5101,[(0,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f5101 : AnnotatedLeaf := [⟨⟨34494426678756739,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨6574105416760078,[9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨11807162659435781,[9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨19181899282975336,[9, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t5101 : CornerProof.Search := (.branch (0,3) (.branch (2,3) .done (.branch (2,0) (.branch (2,1) (.branch (1,3) .done (.branch (1,1) .done .done)) .done) .done)) .done)
def c5188 : Cut := ⟨5188,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f5188 : AnnotatedLeaf := [⟨⟨25438853431755829,[0, 9, 7, 8, 11, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨4410013097731480,[0, 6, 2, 10, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24780693995504985,[0, 7, 10, 3, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17428033512935641,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t5188 : CornerProof.Search := (.branch (0,3) (.branch (0,0) (.branch (1,3) .done (.branch (2,0) (.branch (1,0) .done .done) (.branch (1,0) .done .done))) .done) .done)
def c5268 : Cut := ⟨5268,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f5268 : AnnotatedLeaf := [⟨⟨11269865414394888,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩,⟨⟨8419819462677993,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨39585729588781914,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12782179572073139,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t5268 : CornerProof.Search := (.branch (2,0) (.branch (0,1) .done (.branch (1,3) .done (.branch (1,0) .done (.branch (0,3) .done (.branch (1,1) .done .done))))) .done)
def c5744 : Cut := ⟨5744,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f5744 : AnnotatedLeaf := [⟨⟨3177004474090866,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨10077343291082733,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨3572842490248844,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨55230403782505492,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.rotate 2 .terminal)⟩]
def t5744 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (1,1) (.branch (1,0) (.branch (0,0) .done (.branch (2,0) .done .done)) .done) .done)))
def cuts : List Cut := [c4052,c4380,c4837,c4913,c5101,c5188,c5268,c5744]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f4052,t4052,c4052.box),(f4380,t4380,c4380.box),(f4837,t4837,c4837.box),(f4913,t4913,c4913.box),(f5101,t5101,c5101.box),(f5188,t5188,c5188.box),(f5268,t5268,c5268.box),(f5744,t5744,c5744.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check4052 : FifthStrict.CornerKernel.rawCheck f4052 t4052 c4052.box = true := check_of_batch batchCheckOK 0 rfl
theorem area4052 : StrictCut c4052 := physical c4052 f4052 t4052 check4052
theorem check4380 : FifthStrict.CornerKernel.rawCheck f4380 t4380 c4380.box = true := check_of_batch batchCheckOK 1 rfl
theorem area4380 : StrictCut c4380 := physical c4380 f4380 t4380 check4380
theorem check4837 : FifthStrict.CornerKernel.rawCheck f4837 t4837 c4837.box = true := check_of_batch batchCheckOK 2 rfl
theorem area4837 : StrictCut c4837 := physical c4837 f4837 t4837 check4837
theorem check4913 : FifthStrict.CornerKernel.rawCheck f4913 t4913 c4913.box = true := check_of_batch batchCheckOK 3 rfl
theorem area4913 : StrictCut c4913 := physical c4913 f4913 t4913 check4913
theorem check5101 : FifthStrict.CornerKernel.rawCheck f5101 t5101 c5101.box = true := check_of_batch batchCheckOK 4 rfl
theorem area5101 : StrictCut c5101 := physical c5101 f5101 t5101 check5101
theorem check5188 : FifthStrict.CornerKernel.rawCheck f5188 t5188 c5188.box = true := check_of_batch batchCheckOK 5 rfl
theorem area5188 : StrictCut c5188 := physical c5188 f5188 t5188 check5188
theorem check5268 : FifthStrict.CornerKernel.rawCheck f5268 t5268 c5268.box = true := check_of_batch batchCheckOK 6 rfl
theorem area5268 : StrictCut c5268 := physical c5268 f5268 t5268 check5268
theorem check5744 : FifthStrict.CornerKernel.rawCheck f5744 t5744 c5744.box = true := check_of_batch batchCheckOK 7 rfl
theorem area5744 : StrictCut c5744 := physical c5744 f5744 t5744 check5744
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area4052
  · exact area4380
  · exact area4837
  · exact area4913
  · exact area5101
  · exact area5188
  · exact area5268
  · exact area5744
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0931

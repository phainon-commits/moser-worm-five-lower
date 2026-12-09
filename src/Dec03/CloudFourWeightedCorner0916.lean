import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0916
def c3871 : Cut := ⟨3871,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f3871 : AnnotatedLeaf := [⟨⟨2109536287493848,[0, 6, 2, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17225927580931232,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨52722130169502855,[2, 7, 10, 1, 11, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t3871 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (2,0) (.branch (0,1) .done (.branch (1,0) .done (.branch (1,3) .done .done))) .done) .done))
def c3928 : Cut := ⟨3928,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f3928 : AnnotatedLeaf := [⟨⟨24042613319978854,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨39551517403294376,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8463463314654705,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t3928 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (1,3) (.branch (0,1) .done (.branch (0,3) .done (.branch (2,3) .done .done))) .done) .done))
def c3961 : Cut := ⟨3961,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f3961 : AnnotatedLeaf := [⟨⟨9770186205300768,[0, 6, 2, 7, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨40516541453630328,[0, 9, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 3 true) .terminal .terminal))⟩,⟨⟨21770866378996838,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t3961 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) (.branch (2,1) (.branch (1,1) (.branch (0,3) .done (.branch (1,0) .done .done)) .done) .done) .done))
def c4225 : Cut := ⟨4225,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f4225 : AnnotatedLeaf := [⟨⟨10881808908691093,[0, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19268112879592391,[6, 2, 7, 10, 1, 5, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨41907672249644450,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t4225 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (1,3) .done (.branch (0,1) .done (.branch (2,1) (.branch (1,1) .done .done) .done)))) .done)
def c5462 : Cut := ⟨5462,[(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]⟩
def f5462 : AnnotatedLeaf := [⟨⟨39720831092284464,[0, 9, 8, 5, 3, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨27781240133774242,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4555522811869229,[0, 9, 2, 5, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t5462 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) (.branch (2,1) (.branch (0,1) .done (.branch (1,1) .done (.branch (0,0) .done .done))) .done) .done))
def c5467 : Cut := ⟨5467,[(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(0,1359848396685639),(0,2152720621883097)]⟩
def f5467 : AnnotatedLeaf := [⟨⟨11584042816264843,[0, 9, 2, 5, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨24674196571128420,[0, 9, 8, 5, 3, 1, 6, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨35799354650534672,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t5467 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) (.branch (2,1) .done (.branch (2,3) (.branch (1,1) .done (.branch (1,3) .done .done)) .done)) .done))
def c5779 : Cut := ⟨5779,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f5779 : AnnotatedLeaf := [⟨⟨5008485566507560,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16095098071096114,[2, 7, 10, 1, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨50954010400324260,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5779 : CornerProof.Search := (.branch (2,0) .done (.branch (1,1) (.branch (2,3) .done (.branch (0,1) .done (.branch (1,0) (.branch (2,1) .done .done) .done))) .done))
def c6238 : Cut := ⟨6238,[(14148475504056880,18864634005409174),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(267936075366869,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6238 : AnnotatedLeaf := [⟨⟨13826439246459287,[0, 2, 7, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨13905765073835038,[0, 2, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨44325389717633610,[9, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t6238 : CornerProof.Search := (.branch (0,1) (.branch (1,0) (.branch (1,1) .done .done) .done) (.branch (1,1) (.branch (1,3) .done .done) (.branch (2,3) .done .done)))
def cuts : List Cut := [c3871,c3928,c3961,c4225,c5462,c5467,c5779,c6238]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f3871,t3871,c3871.box),(f3928,t3928,c3928.box),(f3961,t3961,c3961.box),(f4225,t4225,c4225.box),(f5462,t5462,c5462.box),(f5467,t5467,c5467.box),(f5779,t5779,c5779.box),(f6238,t6238,c6238.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check3871 : FifthStrict.CornerKernel.rawCheck f3871 t3871 c3871.box = true := check_of_batch batchCheckOK 0 rfl
theorem area3871 : StrictCut c3871 := physical c3871 f3871 t3871 check3871
theorem check3928 : FifthStrict.CornerKernel.rawCheck f3928 t3928 c3928.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3928 : StrictCut c3928 := physical c3928 f3928 t3928 check3928
theorem check3961 : FifthStrict.CornerKernel.rawCheck f3961 t3961 c3961.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3961 : StrictCut c3961 := physical c3961 f3961 t3961 check3961
theorem check4225 : FifthStrict.CornerKernel.rawCheck f4225 t4225 c4225.box = true := check_of_batch batchCheckOK 3 rfl
theorem area4225 : StrictCut c4225 := physical c4225 f4225 t4225 check4225
theorem check5462 : FifthStrict.CornerKernel.rawCheck f5462 t5462 c5462.box = true := check_of_batch batchCheckOK 4 rfl
theorem area5462 : StrictCut c5462 := physical c5462 f5462 t5462 check5462
theorem check5467 : FifthStrict.CornerKernel.rawCheck f5467 t5467 c5467.box = true := check_of_batch batchCheckOK 5 rfl
theorem area5467 : StrictCut c5467 := physical c5467 f5467 t5467 check5467
theorem check5779 : FifthStrict.CornerKernel.rawCheck f5779 t5779 c5779.box = true := check_of_batch batchCheckOK 6 rfl
theorem area5779 : StrictCut c5779 := physical c5779 f5779 t5779 check5779
theorem check6238 : FifthStrict.CornerKernel.rawCheck f6238 t6238 c6238.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6238 : StrictCut c6238 := physical c6238 f6238 t6238 check6238
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area3871
  · exact area3928
  · exact area3961
  · exact area4225
  · exact area5462
  · exact area5467
  · exact area5779
  · exact area6238
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0916

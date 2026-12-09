import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0475
def c4026 : Cut := ⟨4026,[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(0,3537118876014220),(16318180760227669,17678029156913308),(-8072702332061615,-7534522176590841),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f4026 : AnnotatedLeaf := [⟨⟨25593150141696462,[0, 6, 2, 7, 10, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨10948822327031178,[0, 6, 2, 7, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨35515621569200295,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t4026 : CornerProof.Search := (.branch (1,0) (.branch (1,1) (.branch (2,3) .done .done) .done) .done)
def c4318 : Cut := ⟨4318,[(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,9687242798473936),(0,5439393586742556),(0,4305441243766194)]⟩
def f4318 : AnnotatedLeaf := [⟨⟨16606790536218781,[0, 8, 5, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨16261548335434207,[0, 2, 5, 3, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨39189255166274946,[0, 8, 5, 3, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t4318 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done (.branch (0,3) .done .done)))
def c4559 : Cut := ⟨4559,[(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9418152720738551,-9283607681870858),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f4559 : AnnotatedLeaf := [⟨⟨33382860324404951,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15167277660887419,[6, 2, 7, 1, 11, 8, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨23507456052635564,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩]
def t4559 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (1,0) .done .done)))
def c4871 : Cut := ⟨4871,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8692423581521647),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f4871 : AnnotatedLeaf := [⟨⟨21448774482082041,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨26053796470097614,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨24555023085748279,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t4871 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (2,0) .done .done)))
def c5146 : Cut := ⟨5146,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]⟩
def f5146 : AnnotatedLeaf := [⟨⟨34077663064836715,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5589327065249004,[0, 9, 6, 2, 7, 3, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨32390603907842215,[0, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t5146 : CornerProof.Search := (.branch (2,1) (.branch (0,3) (.branch (2,0) .done .done) .done) .done)
def c5182 : Cut := ⟨5182,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f5182 : AnnotatedLeaf := [⟨⟨1603612139642936,[0, 6, 2, 1, 3, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨36263697353595427,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨34190284544689572,[0, 7, 1, 3, 5]⟩,.terminal⟩]
def t5182 : CornerProof.Search := (.branch (0,3) (.branch (1,1) (.branch (1,0) .done .done) .done) .done)
def c5258 : Cut := ⟨5258,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-339346592210337)]⟩
def f5258 : AnnotatedLeaf := [⟨⟨24474097122965225,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩,⟨⟨5781456960639448,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨41802039954323262,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t5258 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) .done (.branch (2,1) .done .done)))
def c5477 : Cut := ⟨5477,[(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f5477 : AnnotatedLeaf := [⟨⟨37625817113731532,[0, 9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10922012794766209,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨23509764129430193,[0, 9, 8, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 7 true (.side 8 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t5477 : CornerProof.Search := (.branch (0,1) .done (.branch (2,1) (.branch (2,3) .done .done) .done))
def cuts : List Cut := [c4026,c4318,c4559,c4871,c5146,c5182,c5258,c5477]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f4026,t4026,c4026.box),(f4318,t4318,c4318.box),(f4559,t4559,c4559.box),(f4871,t4871,c4871.box),(f5146,t5146,c5146.box),(f5182,t5182,c5182.box),(f5258,t5258,c5258.box),(f5477,t5477,c5477.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check4026 : FifthStrict.CornerKernel.rawCheck f4026 t4026 c4026.box = true := check_of_batch batchCheckOK 0 rfl
theorem area4026 : StrictCut c4026 := physical c4026 f4026 t4026 check4026
theorem check4318 : FifthStrict.CornerKernel.rawCheck f4318 t4318 c4318.box = true := check_of_batch batchCheckOK 1 rfl
theorem area4318 : StrictCut c4318 := physical c4318 f4318 t4318 check4318
theorem check4559 : FifthStrict.CornerKernel.rawCheck f4559 t4559 c4559.box = true := check_of_batch batchCheckOK 2 rfl
theorem area4559 : StrictCut c4559 := physical c4559 f4559 t4559 check4559
theorem check4871 : FifthStrict.CornerKernel.rawCheck f4871 t4871 c4871.box = true := check_of_batch batchCheckOK 3 rfl
theorem area4871 : StrictCut c4871 := physical c4871 f4871 t4871 check4871
theorem check5146 : FifthStrict.CornerKernel.rawCheck f5146 t5146 c5146.box = true := check_of_batch batchCheckOK 4 rfl
theorem area5146 : StrictCut c5146 := physical c5146 f5146 t5146 check5146
theorem check5182 : FifthStrict.CornerKernel.rawCheck f5182 t5182 c5182.box = true := check_of_batch batchCheckOK 5 rfl
theorem area5182 : StrictCut c5182 := physical c5182 f5182 t5182 check5182
theorem check5258 : FifthStrict.CornerKernel.rawCheck f5258 t5258 c5258.box = true := check_of_batch batchCheckOK 6 rfl
theorem area5258 : StrictCut c5258 := physical c5258 f5258 t5258 check5258
theorem check5477 : FifthStrict.CornerKernel.rawCheck f5477 t5477 c5477.box = true := check_of_batch batchCheckOK 7 rfl
theorem area5477 : StrictCut c5477 := physical c5477 f5477 t5477 check5477
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area4026
  · exact area4318
  · exact area4559
  · exact area4871
  · exact area5146
  · exact area5182
  · exact area5258
  · exact area5477
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0475

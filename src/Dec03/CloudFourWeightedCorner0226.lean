import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0226
def c9503 : Cut := ⟨9503,[(0,4716158501352293),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f9503 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩]
def t9503 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done .done) .done)
def c13104 : Cut := ⟨13104,[(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(2039772595028458,2719696793371278),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f13104 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t13104 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done .done) .done)
def c15856 : Cut := ⟨15856,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-4305441243766195,0),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
def f15856 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t15856 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done .done))
def c16177 : Cut := ⟨16177,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-7265432098855454,-6996342021120067),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f16177 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t16177 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def c16438 : Cut := ⟨16438,[(70742377520284405,73100456770960552),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-16772488758542058,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f16438 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 11, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t16438 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) .done .done))
def c17369 : Cut := ⟨17369,[(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,5971430832321598),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]⟩
def f17369 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 0, 9, 8, 3, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t17369 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) .done .done))
def c18141 : Cut := ⟨18141,[(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,21222713256085320),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(0,2719696793371278),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f18141 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 1, 11, 6, 4, 12, 0]⟩,.terminal⟩]
def t18141 : CornerProof.Search := (.branch (2,3) (.branch (0,1) .done .done) .done)
def c19330 : Cut := ⟨19330,[(0,4716158501352293),(314803579965265592,316572139403272702),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f19330 : AnnotatedLeaf := [⟨⟨72057594037927936,[5, 0, 9, 7, 10, 1, 11]⟩,.terminal⟩]
def t19330 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done .done) .done)
def cuts : List Cut := [c9503,c13104,c15856,c16177,c16438,c17369,c18141,c19330]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9503,t9503,c9503.box),(f13104,t13104,c13104.box),(f15856,t15856,c15856.box),(f16177,t16177,c16177.box),(f16438,t16438,c16438.box),(f17369,t17369,c17369.box),(f18141,t18141,c18141.box),(f19330,t19330,c19330.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9503 : FifthStrict.CornerKernel.rawCheck f9503 t9503 c9503.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9503 : StrictCut c9503 := physical c9503 f9503 t9503 check9503
theorem check13104 : FifthStrict.CornerKernel.rawCheck f13104 t13104 c13104.box = true := check_of_batch batchCheckOK 1 rfl
theorem area13104 : StrictCut c13104 := physical c13104 f13104 t13104 check13104
theorem check15856 : FifthStrict.CornerKernel.rawCheck f15856 t15856 c15856.box = true := check_of_batch batchCheckOK 2 rfl
theorem area15856 : StrictCut c15856 := physical c15856 f15856 t15856 check15856
theorem check16177 : FifthStrict.CornerKernel.rawCheck f16177 t16177 c16177.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16177 : StrictCut c16177 := physical c16177 f16177 t16177 check16177
theorem check16438 : FifthStrict.CornerKernel.rawCheck f16438 t16438 c16438.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16438 : StrictCut c16438 := physical c16438 f16438 t16438 check16438
theorem check17369 : FifthStrict.CornerKernel.rawCheck f17369 t17369 c17369.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17369 : StrictCut c17369 := physical c17369 f17369 t17369 check17369
theorem check18141 : FifthStrict.CornerKernel.rawCheck f18141 t18141 c18141.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18141 : StrictCut c18141 := physical c18141 f18141 t18141 check18141
theorem check19330 : FifthStrict.CornerKernel.rawCheck f19330 t19330 c19330.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19330 : StrictCut c19330 := physical c19330 f19330 t19330 check19330
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9503
  · exact area13104
  · exact area15856
  · exact area16177
  · exact area16438
  · exact area17369
  · exact area18141
  · exact area19330
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0226

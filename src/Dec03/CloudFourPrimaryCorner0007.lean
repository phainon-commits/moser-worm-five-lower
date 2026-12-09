import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0007
def c1466 : Cut := ⟨1466,[(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-7822774170020763,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f1466 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 5, 12]⟩,.terminal⟩]
def t1466 : CornerProof.Search := (.branch (1,3) .done .done)
def c1485 : Cut := ⟨1485,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(0,3537118876014220),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10608937248420597,-9032180181442060),(-5439393586742557,-2719696793371279),(-2152720621883098,-1448477976344394)]⟩
def f1485 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t1485 : CornerProof.Search := (.branch (2,3) .done .done)
def c1503 : Cut := ⟨1503,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-10763603109415486,-9101333854440260),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f1503 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t1503 : CornerProof.Search := (.branch (1,0) .done .done)
def c1538 : Cut := ⟨1538,[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-11455690359415930,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292)]⟩
def f1538 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 9, 2, 7, 1, 8]⟩,(.rotate 1 .terminal)⟩]
def t1538 : CornerProof.Search := (.branch (1,0) .done .done)
def c1539 : Cut := ⟨1539,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12109053498092422,-11839963420357035),(-18060025378026800,-16318180760227671),(-12916323731298583,-10763603109415486),(-6119317785085377,-5439393586742557),(-4305441243766195,-2999769889589926)]⟩
def f1539 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 9, 6, 2, 10, 1, 12, 0]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t1539 : CornerProof.Search := (.branch (2,3) .done .done)
def c2031 : Cut := ⟨2031,[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(0,3537118876014220),(-11898673470999344,-11558711371827934),(-9041360318922493,-8610882487532389),(-12017063692679692,-10878787173485114),(-9687242798473938,-9221984207593605),(-5439393586742557,-4079545190056918),(-2152720621883098,-1576457307387337)]⟩
def f2031 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 6, 2, 1, 12, 0]⟩,(.rotate 1 .terminal)⟩]
def t2031 : CornerProof.Search := (.branch (2,3) .done .done)
def c2051 : Cut := ⟨2051,[(73100456770960552,75458536021636699),(346195509989891795,346637649849393573),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11032693187150874,-10763603109415486),(-1359848396685640,0),(-6038950959662958,-4305441243766195)]⟩
def f2051 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t2051 : CornerProof.Search := (.branch (1,0) .done .done)
def c2066 : Cut := ⟨2066,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,3537118876014220),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-621775611466055)]⟩
def f2066 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t2066 : CornerProof.Search := (.branch (2,3) .done .done)
def cuts : List Cut := [c1466,c1485,c1503,c1538,c1539,c2031,c2051,c2066]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f1466,t1466,c1466.box),(f1485,t1485,c1485.box),(f1503,t1503,c1503.box),(f1538,t1538,c1538.box),(f1539,t1539,c1539.box),(f2031,t2031,c2031.box),(f2051,t2051,c2051.box),(f2066,t2066,c2066.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check1466 : FifthStrict.CornerKernel.rawCheck f1466 t1466 c1466.box = true := check_of_batch batchCheckOK 0 rfl
theorem area1466 : StrictCut c1466 := physical c1466 f1466 t1466 check1466
theorem check1485 : FifthStrict.CornerKernel.rawCheck f1485 t1485 c1485.box = true := check_of_batch batchCheckOK 1 rfl
theorem area1485 : StrictCut c1485 := physical c1485 f1485 t1485 check1485
theorem check1503 : FifthStrict.CornerKernel.rawCheck f1503 t1503 c1503.box = true := check_of_batch batchCheckOK 2 rfl
theorem area1503 : StrictCut c1503 := physical c1503 f1503 t1503 check1503
theorem check1538 : FifthStrict.CornerKernel.rawCheck f1538 t1538 c1538.box = true := check_of_batch batchCheckOK 3 rfl
theorem area1538 : StrictCut c1538 := physical c1538 f1538 t1538 check1538
theorem check1539 : FifthStrict.CornerKernel.rawCheck f1539 t1539 c1539.box = true := check_of_batch batchCheckOK 4 rfl
theorem area1539 : StrictCut c1539 := physical c1539 f1539 t1539 check1539
theorem check2031 : FifthStrict.CornerKernel.rawCheck f2031 t2031 c2031.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2031 : StrictCut c2031 := physical c2031 f2031 t2031 check2031
theorem check2051 : FifthStrict.CornerKernel.rawCheck f2051 t2051 c2051.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2051 : StrictCut c2051 := physical c2051 f2051 t2051 check2051
theorem check2066 : FifthStrict.CornerKernel.rawCheck f2066 t2066 c2066.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2066 : StrictCut c2066 := physical c2066 f2066 t2066 check2066
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area1466
  · exact area1485
  · exact area1503
  · exact area1538
  · exact area1539
  · exact area2031
  · exact area2051
  · exact area2066
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0007

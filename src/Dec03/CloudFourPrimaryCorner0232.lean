import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0232
def c1342 : Cut := ⟨1342,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f1342 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 12, 1, 3, 4, 5, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t1342 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (0,1) (.branch (0,0) (.branch (1,3) .done (.branch (1,1) (.branch (1,0) .done (.branch (0,3) .done .done)) .done)) .done) .done) .done))
def c1385 : Cut := ⟨1385,[(65436699206263074,66026219018932111),(339563412097365133,343100530973379353),(7074237752028440,7516377611530217),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f1385 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t1385 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,1) (.branch (2,0) .done (.branch (2,3) (.branch (1,0) (.branch (0,3) .done (.branch (1,3) .done .done)) .done) .done)) .done) .done))
def c1521 : Cut := ⟨1521,[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,15032755223060435),(-9518938776799475,-8159090380113836),(-8610882487532389,-4612209877136043),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]⟩
def f1521 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩]
def t1521 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) (.branch (1,0) .done (.branch (0,3) .done (.branch (0,1) (.branch (2,3) (.branch (2,0) .done (.branch (0,0) .done .done)) .done) .done))) .done))
def c1532 : Cut := ⟨1532,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-9149062643003164,-8610882487532389),(-10878787173485114,-9518938776799475),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1883630544147711)]⟩
def f1532 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩]
def t1532 : CornerProof.Search := (.branch (1,1) (.branch (2,0) .done (.branch (2,3) (.branch (1,0) (.branch (0,1) .done (.branch (2,1) (.branch (0,3) .done (.branch (0,0) .done .done)) .done)) .done) .done)) .done)
def c1533 : Cut := ⟨1533,[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f1533 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t1533 : CornerProof.Search := (.branch (1,1) .done (.branch (2,0) .done (.branch (0,1) (.branch (0,3) (.branch (1,3) .done (.branch (2,3) (.branch (0,0) (.branch (2,1) .done .done) .done) .done)) .done) .done)))
def c2085 : Cut := ⟨2085,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-2719696793371279,-2379734694199870),(-8166416835987642,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(-5609374636328262,-5439393586742557),(538180155470774,1076360310941548)]⟩
def f2085 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 6, 2, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t2085 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (1,3) .done (.branch (0,3) (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done (.branch (2,1) .done .done)) .done)) .done)) .done))
def c2317 : Cut := ⟨2317,[(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(19037877553598947,20397725950284586),(-8610882487532389,-8072702332061615),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195)]⟩
def f2317 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 3, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t2317 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) (.branch (2,0) (.branch (0,1) (.branch (1,0) .done (.branch (0,3) .done (.branch (2,3) .done (.branch (0,0) .done .done)))) .done) .done) .done))
def c2345 : Cut := ⟨2345,[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,11495636347046215),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]⟩
def f2345 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 11, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t2345 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) .done (.branch (1,0) .done (.branch (0,1) .done (.branch (0,3) (.branch (0,0) (.branch (2,0) (.branch (1,3) .done .done) .done) .done) .done)))))
def cuts : List Cut := [c1342,c1385,c1521,c1532,c1533,c2085,c2317,c2345]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f1342,t1342,c1342.box),(f1385,t1385,c1385.box),(f1521,t1521,c1521.box),(f1532,t1532,c1532.box),(f1533,t1533,c1533.box),(f2085,t2085,c2085.box),(f2317,t2317,c2317.box),(f2345,t2345,c2345.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check1342 : FifthStrict.CornerKernel.rawCheck f1342 t1342 c1342.box = true := check_of_batch batchCheckOK 0 rfl
theorem area1342 : StrictCut c1342 := physical c1342 f1342 t1342 check1342
theorem check1385 : FifthStrict.CornerKernel.rawCheck f1385 t1385 c1385.box = true := check_of_batch batchCheckOK 1 rfl
theorem area1385 : StrictCut c1385 := physical c1385 f1385 t1385 check1385
theorem check1521 : FifthStrict.CornerKernel.rawCheck f1521 t1521 c1521.box = true := check_of_batch batchCheckOK 2 rfl
theorem area1521 : StrictCut c1521 := physical c1521 f1521 t1521 check1521
theorem check1532 : FifthStrict.CornerKernel.rawCheck f1532 t1532 c1532.box = true := check_of_batch batchCheckOK 3 rfl
theorem area1532 : StrictCut c1532 := physical c1532 f1532 t1532 check1532
theorem check1533 : FifthStrict.CornerKernel.rawCheck f1533 t1533 c1533.box = true := check_of_batch batchCheckOK 4 rfl
theorem area1533 : StrictCut c1533 := physical c1533 f1533 t1533 check1533
theorem check2085 : FifthStrict.CornerKernel.rawCheck f2085 t2085 c2085.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2085 : StrictCut c2085 := physical c2085 f2085 t2085 check2085
theorem check2317 : FifthStrict.CornerKernel.rawCheck f2317 t2317 c2317.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2317 : StrictCut c2317 := physical c2317 f2317 t2317 check2317
theorem check2345 : FifthStrict.CornerKernel.rawCheck f2345 t2345 c2345.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2345 : StrictCut c2345 := physical c2345 f2345 t2345 check2345
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area1342
  · exact area1385
  · exact area1521
  · exact area1532
  · exact area1533
  · exact area2085
  · exact area2317
  · exact area2345
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0232

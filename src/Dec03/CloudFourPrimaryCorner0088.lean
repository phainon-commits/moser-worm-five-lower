import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0088
def c1429 : Cut := ⟨1429,[(69563337894946331,70152857707615368),(343100530973379353,344869090411386463),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-6458161865649292,-6189071787913905),(-9518938776799475,-8159090380113836),(-8072702332061615,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f1429 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t1429 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) (.branch (1,0) .done .done) .done))
def c1430 : Cut := ⟨1430,[(69563337894946331,70152857707615368),(343984810692382908,344869090411386463),(5305678314021330,7074237752028440),(-8839014578456656,-8159090380113836),(-7534522176590841,-6996342021120067),(-10878787173485114,-9518938776799475),(-8610882487532389,-7682624311344814),(-2719696793371279,-1359848396685640),(-1076360310941549,-161451524625440)]⟩
def f1430 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t1430 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (1,0) .done .done) .done) .done)
def c1443 : Cut := ⟨1443,[(70152857707615368,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-9858900875970885,-9518938776799475),(-7347828156197973,-6996342021120067),(-11898673470999344,-11558711371827934),(-8879972565267777,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-235395586475281)]⟩
def f1443 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩]
def t1443 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done (.branch (0,0) .done .done)))
def c1476 : Cut := ⟨1476,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-10001949296403004),(-5439393586742557,-4079545190056918),(-2152720621883098,-1356925920815445)]⟩
def f1476 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 6, 2, 1, 11, 12, 0]⟩,(.rotate 1 .terminal)⟩]
def t1476 : CornerProof.Search := (.branch (2,1) (.branch (1,0) .done (.branch (2,3) .done .done)) .done)
def c1481 : Cut := ⟨1481,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f1481 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t1481 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (0,1) .done .done)))
def c1482 : Cut := ⟨1482,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(-9518938776799475,-9178976677628066),(-7534522176590841,-6996342021120067),(-11048768223070819,-10878787173485114),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f1482 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t1482 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (0,3) .done .done) .done))
def c1483 : Cut := ⟨1483,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-7534522176590841,-6996342021120067),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-1066113000493414)]⟩
def f1483 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩]
def t1483 : CornerProof.Search := (.branch (2,0) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)
def c1505 : Cut := ⟨1505,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-9408531951070575),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f1505 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t1505 : CornerProof.Search := (.branch (1,1) (.branch (2,3) (.branch (1,0) .done .done) .done) .done)
def cuts : List Cut := [c1429,c1430,c1443,c1476,c1481,c1482,c1483,c1505]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f1429,t1429,c1429.box),(f1430,t1430,c1430.box),(f1443,t1443,c1443.box),(f1476,t1476,c1476.box),(f1481,t1481,c1481.box),(f1482,t1482,c1482.box),(f1483,t1483,c1483.box),(f1505,t1505,c1505.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check1429 : FifthStrict.CornerKernel.rawCheck f1429 t1429 c1429.box = true := check_of_batch batchCheckOK 0 rfl
theorem area1429 : StrictCut c1429 := physical c1429 f1429 t1429 check1429
theorem check1430 : FifthStrict.CornerKernel.rawCheck f1430 t1430 c1430.box = true := check_of_batch batchCheckOK 1 rfl
theorem area1430 : StrictCut c1430 := physical c1430 f1430 t1430 check1430
theorem check1443 : FifthStrict.CornerKernel.rawCheck f1443 t1443 c1443.box = true := check_of_batch batchCheckOK 2 rfl
theorem area1443 : StrictCut c1443 := physical c1443 f1443 t1443 check1443
theorem check1476 : FifthStrict.CornerKernel.rawCheck f1476 t1476 c1476.box = true := check_of_batch batchCheckOK 3 rfl
theorem area1476 : StrictCut c1476 := physical c1476 f1476 t1476 check1476
theorem check1481 : FifthStrict.CornerKernel.rawCheck f1481 t1481 c1481.box = true := check_of_batch batchCheckOK 4 rfl
theorem area1481 : StrictCut c1481 := physical c1481 f1481 t1481 check1481
theorem check1482 : FifthStrict.CornerKernel.rawCheck f1482 t1482 c1482.box = true := check_of_batch batchCheckOK 5 rfl
theorem area1482 : StrictCut c1482 := physical c1482 f1482 t1482 check1482
theorem check1483 : FifthStrict.CornerKernel.rawCheck f1483 t1483 c1483.box = true := check_of_batch batchCheckOK 6 rfl
theorem area1483 : StrictCut c1483 := physical c1483 f1483 t1483 check1483
theorem check1505 : FifthStrict.CornerKernel.rawCheck f1505 t1505 c1505.box = true := check_of_batch batchCheckOK 7 rfl
theorem area1505 : StrictCut c1505 := physical c1505 f1505 t1505 check1505
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area1429
  · exact area1430
  · exact area1443
  · exact area1476
  · exact area1481
  · exact area1482
  · exact area1483
  · exact area1505
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0088

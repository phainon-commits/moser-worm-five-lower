import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0138
def c1421 : Cut := ⟨1421,[(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-7213770767097931,-6458161865649292),(-13598483966856393,-12238635570170754),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-1076360310941549,-168218453281542)]⟩
def f1421 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4]⟩,.terminal⟩]
def t1421 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (1,0) .done (.branch (0,3) .done .done)) .done) .done)
def c1424 : Cut := ⟨1424,[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-9353330790005940),(-2719696793371279,0),(-3736338292389984,-2152720621883098)]⟩
def f1424 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩]
def t1424 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) (.branch (2,3) .done (.branch (0,0) .done .done)) .done))
def c1425 : Cut := ⟨1425,[(68384298269608258,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-12109053498092422,-11839963420357035),(-15897460968222182,-14958332363542032),(-12083067007666553,-10763603109415486),(-5609374636328262,-5439393586742557),(-4305441243766195,-3197077993584580)]⟩
def f1425 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 6, 2, 10, 1, 12, 0]⟩,.terminal⟩]
def t1425 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done (.branch (1,1) .done (.branch (0,3) .done .done))))
def c1434 : Cut := ⟨1434,[(69563337894946331,70742377520284405),(342658391113877575,343100530973379353),(0,3537118876014220),(-7479166181771017,-6799241983428197),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-8879972565267777,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f1434 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩]
def t1434 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (2,3) .done (.branch (0,1) .done .done))))
def c1473 : Cut := ⟨1473,[(70742377520284405,71921417145622478),(343763740762632019,343984810692382908),(0,3537118876014220),(-8839014578456656,-8499052479285246),(-7534522176590841,-6996342021120067),(-10878787173485114,-9518938776799475),(-9149062643003164,-8879972565267777),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f1473 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t1473 : CornerProof.Search := (.branch (0,1) (.branch (2,0) .done (.branch (1,1) .done (.branch (2,3) .done .done))) .done)
def c1478 : Cut := ⟨1478,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12578597669342164,-12238635570170754),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-10105852744125994),(-4079545190056918,-2719696793371279),(-2152720621883098,-1493397239315758)]⟩
def f1478 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 12]⟩,(.rotate 3 .terminal)⟩]
def t1478 : CornerProof.Search := (.branch (2,1) (.branch (1,0) .done (.branch (0,1) .done (.branch (2,3) .done .done))) .done)
def c1498 : Cut := ⟨1498,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(1768559438007110,3537118876014220),(-10878787173485114,-10198862975142295),(-8610882487532389,-7534522176590841),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f1498 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t1498 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (1,1) (.branch (1,0) .done .done) .done)))
def c1508 : Cut := ⟨1508,[(70742377520284405,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8476337448664696),(-12238635570170754,-10878787173485114),(-10494513031680099,-10225422953944712),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f1508 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t1508 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) .done (.branch (1,1) .done (.branch (1,0) .done .done))))
def cuts : List Cut := [c1421,c1424,c1425,c1434,c1473,c1478,c1498,c1508]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f1421,t1421,c1421.box),(f1424,t1424,c1424.box),(f1425,t1425,c1425.box),(f1434,t1434,c1434.box),(f1473,t1473,c1473.box),(f1478,t1478,c1478.box),(f1498,t1498,c1498.box),(f1508,t1508,c1508.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check1421 : FifthStrict.CornerKernel.rawCheck f1421 t1421 c1421.box = true := check_of_batch batchCheckOK 0 rfl
theorem area1421 : StrictCut c1421 := physical c1421 f1421 t1421 check1421
theorem check1424 : FifthStrict.CornerKernel.rawCheck f1424 t1424 c1424.box = true := check_of_batch batchCheckOK 1 rfl
theorem area1424 : StrictCut c1424 := physical c1424 f1424 t1424 check1424
theorem check1425 : FifthStrict.CornerKernel.rawCheck f1425 t1425 c1425.box = true := check_of_batch batchCheckOK 2 rfl
theorem area1425 : StrictCut c1425 := physical c1425 f1425 t1425 check1425
theorem check1434 : FifthStrict.CornerKernel.rawCheck f1434 t1434 c1434.box = true := check_of_batch batchCheckOK 3 rfl
theorem area1434 : StrictCut c1434 := physical c1434 f1434 t1434 check1434
theorem check1473 : FifthStrict.CornerKernel.rawCheck f1473 t1473 c1473.box = true := check_of_batch batchCheckOK 4 rfl
theorem area1473 : StrictCut c1473 := physical c1473 f1473 t1473 check1473
theorem check1478 : FifthStrict.CornerKernel.rawCheck f1478 t1478 c1478.box = true := check_of_batch batchCheckOK 5 rfl
theorem area1478 : StrictCut c1478 := physical c1478 f1478 t1478 check1478
theorem check1498 : FifthStrict.CornerKernel.rawCheck f1498 t1498 c1498.box = true := check_of_batch batchCheckOK 6 rfl
theorem area1498 : StrictCut c1498 := physical c1498 f1498 t1498 check1498
theorem check1508 : FifthStrict.CornerKernel.rawCheck f1508 t1508 c1508.box = true := check_of_batch batchCheckOK 7 rfl
theorem area1508 : StrictCut c1508 := physical c1508 f1508 t1508 check1508
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area1421
  · exact area1424
  · exact area1425
  · exact area1434
  · exact area1473
  · exact area1478
  · exact area1498
  · exact area1508
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0138

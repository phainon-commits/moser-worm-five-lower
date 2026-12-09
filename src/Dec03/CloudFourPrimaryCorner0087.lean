import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0087
def c1330 : Cut := ⟨1330,[(56593902016227524,66026219018932111),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(16318180760227669,16998104958570488),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def f1330 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 11, 2, 12, 1, 3, 4, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩]
def t1330 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) (.branch (0,1) .done .done) .done))
def c1341 : Cut := ⟨1341,[(58362461454234633,58951981266903670),(314803579965265592,318340698841279812),(219301370312881648,226375608064910089),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f1341 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 3, 5, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t1341 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) (.branch (1,0) .done .done) .done))
def c1369 : Cut := ⟨1369,[(61310060517579817,63668139768255964),(346637649849393573,353711887601422013),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-9272614755468416,-8610882487532389),(-16318180760227671,-13598483966856393),(-8610882487532389,-7127713103114373),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]⟩
def f1369 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 1, 8, 4]⟩,.terminal⟩]
def t1369 : CornerProof.Search := (.branch (1,1) (.branch (1,3) (.branch (2,0) .done .done) .done) .done)
def c1370 : Cut := ⟨1370,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f1370 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t1370 : CornerProof.Search := (.branch (1,1) (.branch (1,3) (.branch (1,0) .done .done) .done) .done)
def c1377 : Cut := ⟨1377,[(62489100142917890,63668139768255964),(339563412097365133,343100530973379353),(7074237752028440,8842797190035550),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]⟩
def f1377 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t1377 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))
def c1378 : Cut := ⟨1378,[(62489100142917890,63668139768255964),(343100530973379353,346637649849393573),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-6119317785085377,-5439393586742557),(-2152720621883098,0)]⟩
def f1378 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t1378 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))
def c1402 : Cut := ⟨1402,[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-12511483991867173,-10763603109415486),(-2719696793371279,0),(-12595648702855354,-8610882487532389),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f1402 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩]
def t1402 : CornerProof.Search := (.branch (1,1) (.branch (1,0) (.branch (2,0) .done .done) .done) .done)
def c1406 : Cut := ⟨1406,[(66026219018932111,75458536021636699),(367860363105478894,371397481981493114),(0,7074237752028440),(-15964606396074544,-13598483966856393),(-14202682209120805,-12916323731298583),(-10878787173485114,-9518938776799475),(-15069044353181680,-13992684042240132),(-5439393586742557,0),(-4305441243766195,-1380813013239019)]⟩
def f1406 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t1406 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done (.branch (2,1) .done .done)))
def cuts : List Cut := [c1330,c1341,c1369,c1370,c1377,c1378,c1402,c1406]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f1330,t1330,c1330.box),(f1341,t1341,c1341.box),(f1369,t1369,c1369.box),(f1370,t1370,c1370.box),(f1377,t1377,c1377.box),(f1378,t1378,c1378.box),(f1402,t1402,c1402.box),(f1406,t1406,c1406.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check1330 : FifthStrict.CornerKernel.rawCheck f1330 t1330 c1330.box = true := check_of_batch batchCheckOK 0 rfl
theorem area1330 : StrictCut c1330 := physical c1330 f1330 t1330 check1330
theorem check1341 : FifthStrict.CornerKernel.rawCheck f1341 t1341 c1341.box = true := check_of_batch batchCheckOK 1 rfl
theorem area1341 : StrictCut c1341 := physical c1341 f1341 t1341 check1341
theorem check1369 : FifthStrict.CornerKernel.rawCheck f1369 t1369 c1369.box = true := check_of_batch batchCheckOK 2 rfl
theorem area1369 : StrictCut c1369 := physical c1369 f1369 t1369 check1369
theorem check1370 : FifthStrict.CornerKernel.rawCheck f1370 t1370 c1370.box = true := check_of_batch batchCheckOK 3 rfl
theorem area1370 : StrictCut c1370 := physical c1370 f1370 t1370 check1370
theorem check1377 : FifthStrict.CornerKernel.rawCheck f1377 t1377 c1377.box = true := check_of_batch batchCheckOK 4 rfl
theorem area1377 : StrictCut c1377 := physical c1377 f1377 t1377 check1377
theorem check1378 : FifthStrict.CornerKernel.rawCheck f1378 t1378 c1378.box = true := check_of_batch batchCheckOK 5 rfl
theorem area1378 : StrictCut c1378 := physical c1378 f1378 t1378 check1378
theorem check1402 : FifthStrict.CornerKernel.rawCheck f1402 t1402 c1402.box = true := check_of_batch batchCheckOK 6 rfl
theorem area1402 : StrictCut c1402 := physical c1402 f1402 t1402 check1402
theorem check1406 : FifthStrict.CornerKernel.rawCheck f1406 t1406 c1406.box = true := check_of_batch batchCheckOK 7 rfl
theorem area1406 : StrictCut c1406 := physical c1406 f1406 t1406 check1406
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area1330
  · exact area1341
  · exact area1369
  · exact area1370
  · exact area1377
  · exact area1378
  · exact area1402
  · exact area1406
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0087

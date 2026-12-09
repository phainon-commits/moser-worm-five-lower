import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0137
def c1329 : Cut := ⟨1329,[(56593902016227524,66026219018932111),(314803579965265592,318340698841279812),(219301370312881648,226375608064910089),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-8341792409797002),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f1329 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 11, 2, 1, 3, 5, 10]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t1329 : CornerProof.Search := (.branch (0,3) (.branch (2,0) .done (.branch (0,1) .done (.branch (2,3) .done .done))) .done)
def c1349 : Cut := ⟨1349,[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(16318180760227669,19037877553598947),(-7428828097656008,-4305441243766195),(10878787173485113,16318180760227669),(-10225422953944712,-9687242798473938),(0,5439393586742556),(-8610882487532389,-4305441243766195)]⟩
def f1349 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 11, 2, 12, 9, 3, 5, 4]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩]
def t1349 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) (.branch (2,0) (.branch (1,0) .done .done) .done) .done))
def c1352 : Cut := ⟨1352,[(73100456770960552,75458536021636699),(226375608064910089,227259887783913644),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]⟩
def f1352 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 11, 2, 8, 12, 9, 3, 4]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩]
def t1352 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (2,3) (.branch (1,1) .done .done) .done) .done))
def c1362 : Cut := ⟨1362,[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-6996342021120067,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f1362 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t1362 : CornerProof.Search := (.branch (1,3) (.branch (2,0) .done (.branch (1,0) (.branch (0,0) .done .done) .done)) .done)
def c1363 : Cut := ⟨1363,[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-13454503886769358,-12916323731298583),(-19037877553598949,-16318180760227671),(-17221764975064777,-12986561150511112),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f1363 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 5, 2, 10, 1, 12, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t1363 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (1,0) .done (.branch (1,1) .done .done)) .done))
def c1364 : Cut := ⟨1364,[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-11839963420357035,-11301783264886261),(-19037877553598949,-16318180760227671),(-16236678577339191,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f1364 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 5, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t1364 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done))
def c1381 : Cut := ⟨1381,[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,7958517471031995),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f1381 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t1381 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) (.branch (0,1) (.branch (0,3) .done .done) .done) .done))
def c1405 : Cut := ⟨1405,[(66026219018932111,75458536021636699),(367860363105478894,369628922543486004),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-11273160547382514,-8610882487532389),(-10878787173485114,-10198862975142295),(-14530864197710906,-13992684042240132),(-5439393586742557,-2719696793371279),(-4305441243766195,-1185647902091052)]⟩
def f1405 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 7, 1, 8, 12, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t1405 : CornerProof.Search := (.branch (0,1) .done (.branch (2,0) .done (.branch (0,0) .done (.branch (2,1) .done .done))))
def cuts : List Cut := [c1329,c1349,c1352,c1362,c1363,c1364,c1381,c1405]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f1329,t1329,c1329.box),(f1349,t1349,c1349.box),(f1352,t1352,c1352.box),(f1362,t1362,c1362.box),(f1363,t1363,c1363.box),(f1364,t1364,c1364.box),(f1381,t1381,c1381.box),(f1405,t1405,c1405.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check1329 : FifthStrict.CornerKernel.rawCheck f1329 t1329 c1329.box = true := check_of_batch batchCheckOK 0 rfl
theorem area1329 : StrictCut c1329 := physical c1329 f1329 t1329 check1329
theorem check1349 : FifthStrict.CornerKernel.rawCheck f1349 t1349 c1349.box = true := check_of_batch batchCheckOK 1 rfl
theorem area1349 : StrictCut c1349 := physical c1349 f1349 t1349 check1349
theorem check1352 : FifthStrict.CornerKernel.rawCheck f1352 t1352 c1352.box = true := check_of_batch batchCheckOK 2 rfl
theorem area1352 : StrictCut c1352 := physical c1352 f1352 t1352 check1352
theorem check1362 : FifthStrict.CornerKernel.rawCheck f1362 t1362 c1362.box = true := check_of_batch batchCheckOK 3 rfl
theorem area1362 : StrictCut c1362 := physical c1362 f1362 t1362 check1362
theorem check1363 : FifthStrict.CornerKernel.rawCheck f1363 t1363 c1363.box = true := check_of_batch batchCheckOK 4 rfl
theorem area1363 : StrictCut c1363 := physical c1363 f1363 t1363 check1363
theorem check1364 : FifthStrict.CornerKernel.rawCheck f1364 t1364 c1364.box = true := check_of_batch batchCheckOK 5 rfl
theorem area1364 : StrictCut c1364 := physical c1364 f1364 t1364 check1364
theorem check1381 : FifthStrict.CornerKernel.rawCheck f1381 t1381 c1381.box = true := check_of_batch batchCheckOK 6 rfl
theorem area1381 : StrictCut c1381 := physical c1381 f1381 t1381 check1381
theorem check1405 : FifthStrict.CornerKernel.rawCheck f1405 t1405 c1405.box = true := check_of_batch batchCheckOK 7 rfl
theorem area1405 : StrictCut c1405 := physical c1405 f1405 t1405 check1405
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area1329
  · exact area1349
  · exact area1352
  · exact area1362
  · exact area1363
  · exact area1364
  · exact area1381
  · exact area1405
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0137

import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0203
def c1226 : Cut := ⟨1226,[(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-5154765369716801,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f1226 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 3, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t1226 : CornerProof.Search := (.branch (2,0) (.branch (1,1) (.branch (0,3) (.branch (2,3) .done (.branch (2,1) .done (.branch (0,1) .done .done))) .done) .done) .done)
def c1264 : Cut := ⟨1264,[(64847179393594037,66026219018932111),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-10763603109415486,-9538269487408043),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f1264 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 3, 5]⟩,(.rotate 3 .terminal)⟩]
def t1264 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) (.branch (0,1) (.branch (1,3) .done (.branch (0,3) (.branch (0,0) .done .done) .done)) .done) .done))
def c1289 : Cut := ⟨1289,[(70742377520284405,75458536021636699),(318340698841279812,321877817717294032),(0,3537118876014220),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(13598483966856391,16318180760227669),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)]⟩
def f1289 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 8, 11, 1, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩]
def t1289 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) (.branch (2,3) (.branch (2,0) .done (.branch (0,3) (.branch (0,0) .done .done) .done)) .done) .done))
def c1353 : Cut := ⟨1353,[(0,4716158501352293),(226375608064910089,240524083568966969),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(0,4305441243766194),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f1353 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 7, 8, 3, 9, 1, 5, 4, 10]⟩,(.cut 3 8 true (.side 9 true) (.cut 3 5 true (.side 4 true) .terminal .terminal) .terminal)⟩]
def t1353 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,1) (.branch (2,3) .done (.branch (1,0) (.branch (0,0) .done .done) .done)) .done) .done))
def c1356 : Cut := ⟨1356,[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-21532064341821008,-16318180760227671),(-12916323731298583,-10494920517374382),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f1356 : AnnotatedLeaf := [⟨⟨72057594037927936,[6, 2, 10, 1, 11, 8, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t1356 : CornerProof.Search := (.branch (1,0) .done (.branch (0,1) .done (.branch (2,3) .done (.branch (1,1) (.branch (2,0) (.branch (0,0) .done .done) .done) .done))))
def c1361 : Cut := ⟨1361,[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-10225422953944712),(-19037877553598949,-16318180760227671),(-8610882487532389,-7011317030313027),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f1361 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t1361 : CornerProof.Search := (.branch (1,3) .done (.branch (2,0) (.branch (1,1) (.branch (1,0) .done (.branch (2,3) (.branch (0,0) .done .done) .done)) .done) .done))
def c1390 : Cut := ⟨1390,[(66026219018932111,68384298269608258),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-6861796982252374,-6727251943384680),(-8159090380113836,-6799241983428197),(-7803612254326228,-7669067215458535),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f1390 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t1390 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) .done (.branch (1,0) (.branch (1,3) (.branch (2,3) (.branch (2,1) .done .done) .done) .done) .done)))
def c1426 : Cut := ⟨1426,[(68384298269608258,70742377520284405),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(-8610882487532389,-7219294702256877),(-18697915454427540,-18357953355256130),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f1426 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t1426 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (2,3) .done (.branch (0,3) .done (.branch (1,1) .done (.branch (1,3) .done .done)))) .done))
def cuts : List Cut := [c1226,c1264,c1289,c1353,c1356,c1361,c1390,c1426]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f1226,t1226,c1226.box),(f1264,t1264,c1264.box),(f1289,t1289,c1289.box),(f1353,t1353,c1353.box),(f1356,t1356,c1356.box),(f1361,t1361,c1361.box),(f1390,t1390,c1390.box),(f1426,t1426,c1426.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check1226 : FifthStrict.CornerKernel.rawCheck f1226 t1226 c1226.box = true := check_of_batch batchCheckOK 0 rfl
theorem area1226 : StrictCut c1226 := physical c1226 f1226 t1226 check1226
theorem check1264 : FifthStrict.CornerKernel.rawCheck f1264 t1264 c1264.box = true := check_of_batch batchCheckOK 1 rfl
theorem area1264 : StrictCut c1264 := physical c1264 f1264 t1264 check1264
theorem check1289 : FifthStrict.CornerKernel.rawCheck f1289 t1289 c1289.box = true := check_of_batch batchCheckOK 2 rfl
theorem area1289 : StrictCut c1289 := physical c1289 f1289 t1289 check1289
theorem check1353 : FifthStrict.CornerKernel.rawCheck f1353 t1353 c1353.box = true := check_of_batch batchCheckOK 3 rfl
theorem area1353 : StrictCut c1353 := physical c1353 f1353 t1353 check1353
theorem check1356 : FifthStrict.CornerKernel.rawCheck f1356 t1356 c1356.box = true := check_of_batch batchCheckOK 4 rfl
theorem area1356 : StrictCut c1356 := physical c1356 f1356 t1356 check1356
theorem check1361 : FifthStrict.CornerKernel.rawCheck f1361 t1361 c1361.box = true := check_of_batch batchCheckOK 5 rfl
theorem area1361 : StrictCut c1361 := physical c1361 f1361 t1361 check1361
theorem check1390 : FifthStrict.CornerKernel.rawCheck f1390 t1390 c1390.box = true := check_of_batch batchCheckOK 6 rfl
theorem area1390 : StrictCut c1390 := physical c1390 f1390 t1390 check1390
theorem check1426 : FifthStrict.CornerKernel.rawCheck f1426 t1426 c1426.box = true := check_of_batch batchCheckOK 7 rfl
theorem area1426 : StrictCut c1426 := physical c1426 f1426 t1426 check1426
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area1226
  · exact area1264
  · exact area1289
  · exact area1353
  · exact area1356
  · exact area1361
  · exact area1390
  · exact area1426
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0203

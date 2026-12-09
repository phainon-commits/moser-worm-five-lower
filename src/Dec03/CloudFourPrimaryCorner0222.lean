import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0222
def c862 : Cut := ⟨862,[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f862 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t862 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) .done (.branch (0,1) (.branch (2,1) .done (.branch (0,3) (.branch (1,0) .done (.branch (1,3) .done .done)) .done)) .done)))
def c1054 : Cut := ⟨1054,[(4716158501352293,7074237752028440),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]⟩
def f1054 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t1054 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done (.branch (2,1) .done (.branch (1,3) (.branch (0,0) (.branch (1,1) (.branch (1,0) .done .done) .done) .done) .done))))
def c1100 : Cut := ⟨1100,[(64847179393594037,66026219018932111),(325414936593308252,332489174345336692),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-4305441243766195,-449351156420518),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(0,679924198342819),(0,2152720621883097)]⟩
def f1100 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t1100 : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done (.branch (1,0) (.branch (2,3) (.branch (0,1) .done (.branch (0,0) .done (.branch (1,1) .done .done))) .done) .done)) .done)
def c1120 : Cut := ⟨1120,[(16506554754733027,17685594380071100),(261746796825052290,265283915701066510),(0,7074237752028440),(8159090380113834,10878787173485113),(4843621399236968,5381801554707742),(-1359848396685640,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]⟩
def f1120 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t1120 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) .done (.branch (2,0) .done (.branch (0,1) (.branch (1,3) (.branch (0,0) (.branch (2,1) .done .done) .done) .done) .done))))
def c1143 : Cut := ⟨1143,[(61310060517579817,63668139768255964),(335584153361849134,336026293221350912),(5305678314021330,7074237752028440),(4079545190056917,4759469388399736),(-5112711476972357,-4843621399236970),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f1143 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t1143 : CornerProof.Search := (.branch (2,3) (.branch (2,0) (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done (.branch (0,0) .done (.branch (1,0) .done .done)))) .done) .done) .done)
def c1148 : Cut := ⟨1148,[(63668139768255964,64257659580925000),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-4439986282633889,-4305441243766195),(-4079545190056918,-2719696793371279),(-4843621399236970,-4709076360369277),(0,1359848396685639),(-1076360310941549,0)]⟩
def f1148 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t1148 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (2,1) .done (.branch (2,3) .done (.branch (0,0) (.branch (1,1) (.branch (1,3) .done .done) .done) .done)))) .done)
def c1297 : Cut := ⟨1297,[(0,4716158501352293),(259536097527543402,259978237387045180),(3537118876014220,7074237752028440),(19037877553598947,20911795454646286),(9230340726774183,10763603109415485),(17678029156913308,19037877553598947),(15069044353181679,15338134430917066),(2719696793371278,5439393586742556),(2901431449854485,4305441243766194)]⟩
def f1297 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 10, 3, 5, 4, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t1297 : CornerProof.Search := (.branch (0,3) (.branch (2,3) .done (.branch (2,0) .done (.branch (0,1) .done (.branch (0,0) (.branch (1,1) (.branch (1,0) .done .done) .done) .done)))) .done)
def c1319 : Cut := ⟨1319,[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-13598483966856393,-12238635570170754),(1076360310941548,1614540466412322),(-16318180760227671,-13598483966856393),(-3728230371908836,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]⟩
def f1319 : AnnotatedLeaf := [⟨⟨72057594037927936,[11, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t1319 : CornerProof.Search := (.branch (1,1) .done (.branch (2,0) .done (.branch (0,1) (.branch (0,3) (.branch (1,0) (.branch (2,1) .done .done) (.branch (0,0) .done .done)) .done) .done)))
def cuts : List Cut := [c862,c1054,c1100,c1120,c1143,c1148,c1297,c1319]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f862,t862,c862.box),(f1054,t1054,c1054.box),(f1100,t1100,c1100.box),(f1120,t1120,c1120.box),(f1143,t1143,c1143.box),(f1148,t1148,c1148.box),(f1297,t1297,c1297.box),(f1319,t1319,c1319.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check862 : FifthStrict.CornerKernel.rawCheck f862 t862 c862.box = true := check_of_batch batchCheckOK 0 rfl
theorem area862 : StrictCut c862 := physical c862 f862 t862 check862
theorem check1054 : FifthStrict.CornerKernel.rawCheck f1054 t1054 c1054.box = true := check_of_batch batchCheckOK 1 rfl
theorem area1054 : StrictCut c1054 := physical c1054 f1054 t1054 check1054
theorem check1100 : FifthStrict.CornerKernel.rawCheck f1100 t1100 c1100.box = true := check_of_batch batchCheckOK 2 rfl
theorem area1100 : StrictCut c1100 := physical c1100 f1100 t1100 check1100
theorem check1120 : FifthStrict.CornerKernel.rawCheck f1120 t1120 c1120.box = true := check_of_batch batchCheckOK 3 rfl
theorem area1120 : StrictCut c1120 := physical c1120 f1120 t1120 check1120
theorem check1143 : FifthStrict.CornerKernel.rawCheck f1143 t1143 c1143.box = true := check_of_batch batchCheckOK 4 rfl
theorem area1143 : StrictCut c1143 := physical c1143 f1143 t1143 check1143
theorem check1148 : FifthStrict.CornerKernel.rawCheck f1148 t1148 c1148.box = true := check_of_batch batchCheckOK 5 rfl
theorem area1148 : StrictCut c1148 := physical c1148 f1148 t1148 check1148
theorem check1297 : FifthStrict.CornerKernel.rawCheck f1297 t1297 c1297.box = true := check_of_batch batchCheckOK 6 rfl
theorem area1297 : StrictCut c1297 := physical c1297 f1297 t1297 check1297
theorem check1319 : FifthStrict.CornerKernel.rawCheck f1319 t1319 c1319.box = true := check_of_batch batchCheckOK 7 rfl
theorem area1319 : StrictCut c1319 := physical c1319 f1319 t1319 check1319
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area862
  · exact area1054
  · exact area1100
  · exact area1120
  · exact area1143
  · exact area1148
  · exact area1297
  · exact area1319
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0222

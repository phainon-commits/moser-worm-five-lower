import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0130
def c532 : Cut := ⟨532,[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-8159090380113836,-5439393586742557),(4305441243766194,6136861377289813),(-10878787173485114,-5439393586742557),(3146780351794226,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f532 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 8, 1, 4]⟩,.terminal⟩]
def t532 : CornerProof.Search := (.branch (0,1) (.branch (1,3) (.branch (1,1) .done (.branch (2,1) .done .done)) .done) .done)
def c544 : Cut := ⟨544,[(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-15999356891375276,-13598483966856393),(11297112491640721,12679308290109329),(-2719696793371279,-1359848396685640),(4305441243766194,5624649337558428)]⟩
def f544 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7]⟩,(.rotate 2 .terminal)⟩]
def t544 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done (.branch (2,1) (.branch (0,0) .done .done) .done)) .done)
def c549 : Cut := ⟨549,[(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8476337448664694,8610882487532388),(-16318180760227671,-15638256561884852),(9687242798473936,10683379228245240),(-5439393586742557,-4079545190056918),(1391856560101271,2152720621883097)]⟩
def f549 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 10, 1, 6, 4, 7, 0, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩]
def t549 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) (.branch (2,1) .done (.branch (0,3) .done .done)) .done))
def c550 : Cut := ⟨550,[(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8476337448664694,8610882487532388),(-15638256561884852,-14958332363542032),(9687242798473936,10685716776595830),(-5439393586742557,-4079545190056918),(1391850074917808,2152720621883097)]⟩
def f550 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 10, 1, 6, 4, 7, 0, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩]
def t550 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) (.branch (2,1) .done (.branch (0,3) .done .done)) .done))
def c556 : Cut := ⟨556,[(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(8072702332061613,8610882487532388),(-16318180760227671,-14958332363542032),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(590607099164949,2152720621883097)]⟩
def f556 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4, 7]⟩,.terminal⟩]
def t556 : CornerProof.Search := (.branch (2,3) (.branch (2,0) (.branch (1,1) .done (.branch (1,0) .done .done)) .done) .done)
def c558 : Cut := ⟨558,[(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(8610882487532388,10888545933445670),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(4305441243766194,6458161865649291)]⟩
def f558 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 12]⟩,(.rotate 6 .terminal)⟩]
def t558 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done (.branch (1,1) .done (.branch (0,3) .done .done))) .done)
def c576 : Cut := ⟨576,[(4716158501352293,5895198126690366),(113187804032455044,120262041784483484),(1768559438007110,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,7308183509110186),(-21757574346970227,-16318180760227671),(5215607199242725,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]⟩
def f576 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 5, 1, 11, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩]
def t576 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) (.branch (1,3) .done (.branch (0,1) .done .done)) .done))
def c578 : Cut := ⟨578,[(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-10878787173485114,-8159090380113836),(6458161865649291,7534522176590839),(-10878787173485114,-8159090380113836),(5919981710178516,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f578 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t578 : CornerProof.Search := (.branch (2,0) .done (.branch (0,1) (.branch (2,3) .done (.branch (2,1) .done .done)) .done))
def cuts : List Cut := [c532,c544,c549,c550,c556,c558,c576,c578]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f532,t532,c532.box),(f544,t544,c544.box),(f549,t549,c549.box),(f550,t550,c550.box),(f556,t556,c556.box),(f558,t558,c558.box),(f576,t576,c576.box),(f578,t578,c578.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check532 : FifthStrict.CornerKernel.rawCheck f532 t532 c532.box = true := check_of_batch batchCheckOK 0 rfl
theorem area532 : StrictCut c532 := physical c532 f532 t532 check532
theorem check544 : FifthStrict.CornerKernel.rawCheck f544 t544 c544.box = true := check_of_batch batchCheckOK 1 rfl
theorem area544 : StrictCut c544 := physical c544 f544 t544 check544
theorem check549 : FifthStrict.CornerKernel.rawCheck f549 t549 c549.box = true := check_of_batch batchCheckOK 2 rfl
theorem area549 : StrictCut c549 := physical c549 f549 t549 check549
theorem check550 : FifthStrict.CornerKernel.rawCheck f550 t550 c550.box = true := check_of_batch batchCheckOK 3 rfl
theorem area550 : StrictCut c550 := physical c550 f550 t550 check550
theorem check556 : FifthStrict.CornerKernel.rawCheck f556 t556 c556.box = true := check_of_batch batchCheckOK 4 rfl
theorem area556 : StrictCut c556 := physical c556 f556 t556 check556
theorem check558 : FifthStrict.CornerKernel.rawCheck f558 t558 c558.box = true := check_of_batch batchCheckOK 5 rfl
theorem area558 : StrictCut c558 := physical c558 f558 t558 check558
theorem check576 : FifthStrict.CornerKernel.rawCheck f576 t576 c576.box = true := check_of_batch batchCheckOK 6 rfl
theorem area576 : StrictCut c576 := physical c576 f576 t576 check576
theorem check578 : FifthStrict.CornerKernel.rawCheck f578 t578 c578.box = true := check_of_batch batchCheckOK 7 rfl
theorem area578 : StrictCut c578 := physical c578 f578 t578 check578
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area532
  · exact area544
  · exact area549
  · exact area550
  · exact area556
  · exact area558
  · exact area576
  · exact area578
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0130

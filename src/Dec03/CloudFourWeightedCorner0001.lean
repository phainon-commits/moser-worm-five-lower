import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0001
def c16014 : Cut := ⟨16014,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f16014 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t16014 : CornerProof.Search := (.branch (2,1) .done .done)
def c16269 : Cut := ⟨16269,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(13598483966856391,14958332363542030),(-10763603109415486,-9687242798473938),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f16269 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16269 : CornerProof.Search := (.branch (1,1) .done .done)
def c16421 : Cut := ⟨16421,[(56593902016227524,58951981266903670),(141484755040568805,162707468296654125),(0,7074237752028440),(-21757574346970227,-10878787173485114),(-15069044353181680,-12916323731298583),(-21757574346970227,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f16421 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t16421 : CornerProof.Search := (.branch (2,3) .done .done)
def c17880 : Cut := ⟨17880,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f17880 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t17880 : CornerProof.Search := (.branch (2,0) .done .done)
def c17968 : Cut := ⟨17968,[(70742377520284405,75458536021636699),(86659412462348393,88427971900355503),(0,3537118876014220),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(8159090380113834,9518938776799473),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f17968 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t17968 : CornerProof.Search := (.branch (2,0) .done .done)
def c19306 : Cut := ⟨19306,[(0,2358079250676146),(314803579965265592,318340698841279812),(0,7074237752028440),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-17678029156913310,-16998104958570491),(12956613293853009,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f19306 : AnnotatedLeaf := [⟨⟨72057594037927936,[5, 2, 7, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t19306 : CornerProof.Search := (.branch (1,1) .done .done)
def c20222 : Cut := ⟨20222,[(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-1359848396685640,0),(8341792409797000,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f20222 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 12, 0, 2, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def t20222 : CornerProof.Search := (.branch (2,3) .done .done)
def c20233 : Cut := ⟨20233,[(9432317002704587,14148475504056880),(113187804032455044,141484755040568805),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(0,14242984742042159),(0,21757574346970226),(0,17221764975064777),(-2719696793371279,0),(4305441243766194,6458161865649291)]⟩
def f20233 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t20233 : CornerProof.Search := (.branch (0,1) .done .done)
def cuts : List Cut := [c16014,c16269,c16421,c17880,c17968,c19306,c20222,c20233]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16014,t16014,c16014.box),(f16269,t16269,c16269.box),(f16421,t16421,c16421.box),(f17880,t17880,c17880.box),(f17968,t17968,c17968.box),(f19306,t19306,c19306.box),(f20222,t20222,c20222.box),(f20233,t20233,c20233.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16014 : FifthStrict.CornerKernel.rawCheck f16014 t16014 c16014.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16014 : StrictCut c16014 := physical c16014 f16014 t16014 check16014
theorem check16269 : FifthStrict.CornerKernel.rawCheck f16269 t16269 c16269.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16269 : StrictCut c16269 := physical c16269 f16269 t16269 check16269
theorem check16421 : FifthStrict.CornerKernel.rawCheck f16421 t16421 c16421.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16421 : StrictCut c16421 := physical c16421 f16421 t16421 check16421
theorem check17880 : FifthStrict.CornerKernel.rawCheck f17880 t17880 c17880.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17880 : StrictCut c17880 := physical c17880 f17880 t17880 check17880
theorem check17968 : FifthStrict.CornerKernel.rawCheck f17968 t17968 c17968.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17968 : StrictCut c17968 := physical c17968 f17968 t17968 check17968
theorem check19306 : FifthStrict.CornerKernel.rawCheck f19306 t19306 c19306.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19306 : StrictCut c19306 := physical c19306 f19306 t19306 check19306
theorem check20222 : FifthStrict.CornerKernel.rawCheck f20222 t20222 c20222.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20222 : StrictCut c20222 := physical c20222 f20222 t20222 check20222
theorem check20233 : FifthStrict.CornerKernel.rawCheck f20233 t20233 c20233.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20233 : StrictCut c20233 := physical c20233 f20233 t20233 check20233
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16014
  · exact area16269
  · exact area16421
  · exact area17880
  · exact area17968
  · exact area19306
  · exact area20222
  · exact area20233
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0001

import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0274
def c16396 : Cut := ⟨16396,[(2358079250676146,3537118876014219),(124683440379501259,125567720098504814),(0,3537118876014220),(-12238635570170754,-11558711371827934),(6996342021120065,7534522176590839),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2240156027064659,4305441243766194)]⟩
def f16396 : AnnotatedLeaf := [⟨⟨4768000485116270,[2, 10, 1, 4, 7, 12, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨39667115150011376,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨27622478402800289,[0, 2, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩]
def t16396 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c16449 : Cut := ⟨16449,[(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(0,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f16449 : AnnotatedLeaf := [⟨⟨10452416192609606,[7, 0, 9, 5, 1, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16052833065696236,[9, 8, 5, 10, 1, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨45552344779622093,[7, 0, 9, 2, 5, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t16449 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done .done))
def c16453 : Cut := ⟨16453,[(0,4716158501352293),(120262041784483484,127336279536511924),(0,21222713256085320),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(6458161865649291,8610882487532388),(-8159090380113836,0),(0,4305441243766194)]⟩
def f16453 : AnnotatedLeaf := [⟨⟨15414922086185504,[0, 8, 3, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨44241058437304549,[0, 2, 8, 5, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12401613514437882,[0, 8, 5, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩]
def t16453 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done .done))
def c16477 : Cut := ⟨16477,[(58951981266903670,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-7534522176590841,-5381801554707744),(5439393586742556,6799241983428195),(-8879972565267777,-8610882487532389),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]⟩
def f16477 : AnnotatedLeaf := [⟨⟨49710674342611283,[0, 9, 7, 8, 1, 6, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨7036176316759184,[0, 9, 8, 10, 1, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨15310743378557467,[0, 9, 8, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩]
def t16477 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done .done))
def c16529 : Cut := ⟨16529,[(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f16529 : AnnotatedLeaf := [⟨⟨12414439790992686,[0, 7, 2, 10, 1, 3, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28629404116813888,[0, 7, 2, 10, 1, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨31013750130121360,[0, 9, 7, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16529 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done .done))
def c16534 : Cut := ⟨16534,[(0,4716158501352293),(113187804032455044,141484755040568805),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(13598483966856391,21757574346970226),(8610882487532388,17221764975064777),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388)]⟩
def f16534 : AnnotatedLeaf := [⟨⟨24534771082771138,[0, 9, 3, 11, 4, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨28546339912830044,[0, 9, 2, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18976483042326752,[0, 1, 3, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩]
def t16534 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done .done) .done)
def c16574 : Cut := ⟨16574,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-2719696793371279,0),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f16574 : AnnotatedLeaf := [⟨⟨22621568029972668,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20633362317210346,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28802663690744920,[0, 9, 2, 7, 10, 1, 11, 5]⟩,.terminal⟩]
def t16574 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done .done) .done)
def c16582 : Cut := ⟨16582,[(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,14148475504056880),(-21757574346970227,-10878787173485114),(12916323731298582,15069044353181679),(-19037877553598949,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def f16582 : AnnotatedLeaf := [⟨⟨33403436586555264,[9, 0, 7, 10, 1, 5]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5086914642133995,[4, 12, 0, 7, 1, 11, 8]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨33567242809238676,[5, 9, 7, 1, 11]⟩,.terminal⟩]
def t16582 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) .done .done))
def cuts : List Cut := [c16396,c16449,c16453,c16477,c16529,c16534,c16574,c16582]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16396,t16396,c16396.box),(f16449,t16449,c16449.box),(f16453,t16453,c16453.box),(f16477,t16477,c16477.box),(f16529,t16529,c16529.box),(f16534,t16534,c16534.box),(f16574,t16574,c16574.box),(f16582,t16582,c16582.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16396 : FifthStrict.CornerKernel.rawCheck f16396 t16396 c16396.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16396 : StrictCut c16396 := physical c16396 f16396 t16396 check16396
theorem check16449 : FifthStrict.CornerKernel.rawCheck f16449 t16449 c16449.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16449 : StrictCut c16449 := physical c16449 f16449 t16449 check16449
theorem check16453 : FifthStrict.CornerKernel.rawCheck f16453 t16453 c16453.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16453 : StrictCut c16453 := physical c16453 f16453 t16453 check16453
theorem check16477 : FifthStrict.CornerKernel.rawCheck f16477 t16477 c16477.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16477 : StrictCut c16477 := physical c16477 f16477 t16477 check16477
theorem check16529 : FifthStrict.CornerKernel.rawCheck f16529 t16529 c16529.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16529 : StrictCut c16529 := physical c16529 f16529 t16529 check16529
theorem check16534 : FifthStrict.CornerKernel.rawCheck f16534 t16534 c16534.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16534 : StrictCut c16534 := physical c16534 f16534 t16534 check16534
theorem check16574 : FifthStrict.CornerKernel.rawCheck f16574 t16574 c16574.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16574 : StrictCut c16574 := physical c16574 f16574 t16574 check16574
theorem check16582 : FifthStrict.CornerKernel.rawCheck f16582 t16582 c16582.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16582 : StrictCut c16582 := physical c16582 f16582 t16582 check16582
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16396
  · exact area16449
  · exact area16453
  · exact area16477
  · exact area16529
  · exact area16534
  · exact area16574
  · exact area16582
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0274

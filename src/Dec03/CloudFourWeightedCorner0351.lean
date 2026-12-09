import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0351
def c28883 : Cut := ⟨28883,[(58951981266903670,61310060517579817),(28296951008113761,42445426512170641),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f28883 : AnnotatedLeaf := [⟨⟨6844275493714906,[5, 10, 1, 11, 7, 4, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28445810994293444,[0, 5, 6, 10, 1, 4]⟩,.terminal⟩,⟨⟨26183918073411304,[0, 9, 2, 1, 11, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10583589476508280,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t28883 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done .done) .done)
def c28893 : Cut := ⟨28893,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(-12390796889340869,-10763603109415486),(10878787173485113,21484795280708068),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195)]⟩
def f28893 : AnnotatedLeaf := [⟨⟨11765258574429340,[0, 2, 9, 8, 10]⟩,.terminal⟩,⟨⟨19711420925888919,[0, 2, 7, 12, 9, 1, 5, 10]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨26693064350746752,[0, 6, 2, 7, 9, 1, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13887850186862923,[0, 11, 6, 2, 12, 3, 1, 5]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩]
def t28893 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done .done) .done)
def c28929 : Cut := ⟨28929,[(57772941641565597,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f28929 : AnnotatedLeaf := [⟨⟨12498110606816891,[0, 8, 5, 10, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨19706187094603568,[0, 9, 5, 10, 11, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨27052013274666385,[0, 2, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12801283061841090,[0, 9, 2, 3, 1, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t28929 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c28935 : Cut := ⟨28935,[(61310060517579817,66026219018932111),(0,28296951008113761),(0,14148475504056880),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]⟩
def f28935 : AnnotatedLeaf := [⟨⟨10633433876032136,[4, 0, 5, 6, 1, 11, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨23059527889582107,[4, 0, 5, 6, 10, 1, 11, 3]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17771329077472038,[4, 9, 2, 10, 1, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20593303194841653,[4, 0, 2, 1, 11, 7]⟩,(.rotate 2 .terminal)⟩]
def t28935 : CornerProof.Search := (.branch (1,0) (.branch (2,3) .done .done) .done)
def c28963 : Cut := ⟨28963,[(70742377520284405,75458536021636699),(31834069884127981,33602629322135091),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-7534522176590841),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f28963 : AnnotatedLeaf := [⟨⟨48062300579665818,[4, 9, 5, 6, 10, 1, 11, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1284128007056372,[5, 10, 1, 7, 4, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13653075376560278,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9058090074645466,[0, 5, 10, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t28963 : CornerProof.Search := (.branch (0,0) .done (.branch (1,0) .done .done))
def c28975 : Cut := ⟨28975,[(58362461454234633,58951981266903670),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f28975 : AnnotatedLeaf := [⟨⟨6693980502259169,[0, 9, 5, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨24280200682291987,[0, 9, 5, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨26845040950274552,[0, 2, 10, 1, 7]⟩,.terminal⟩,⟨⟨14238371903102226,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t28975 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) .done .done))
def c28993 : Cut := ⟨28993,[(60131020892241743,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,6119317785085375),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f28993 : AnnotatedLeaf := [⟨⟨23920615129529029,[0, 2, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20910860507363643,[0, 9, 5, 1, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨26173359041811362,[0, 9, 5, 10, 11, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨1052759359223900,[0, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t28993 : CornerProof.Search := (.branch (1,3) .done (.branch (0,0) .done .done))
def c29027 : Cut := ⟨29027,[(66026219018932111,70742377520284405),(84890853024341283,88427971900355503),(0,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(6799241983428195,7479166181771014),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f29027 : AnnotatedLeaf := [⟨⟨15665928116798824,[0, 9, 8, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14743668518219866,[0, 9, 8, 2, 10, 1, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17457886847488253,[2, 3, 1, 7, 0, 9, 8]⟩,(.rotate 3 .terminal)⟩,⟨⟨24190110555420990,[0, 9, 8, 5, 10, 1, 7]⟩,(.rotate 6 .terminal)⟩]
def t29027 : CornerProof.Search := (.branch (2,1) .done (.branch (0,0) .done .done))
def cuts : List Cut := [c28883,c28893,c28929,c28935,c28963,c28975,c28993,c29027]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28883,t28883,c28883.box),(f28893,t28893,c28893.box),(f28929,t28929,c28929.box),(f28935,t28935,c28935.box),(f28963,t28963,c28963.box),(f28975,t28975,c28975.box),(f28993,t28993,c28993.box),(f29027,t29027,c29027.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28883 : FifthStrict.CornerKernel.rawCheck f28883 t28883 c28883.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28883 : StrictCut c28883 := physical c28883 f28883 t28883 check28883
theorem check28893 : FifthStrict.CornerKernel.rawCheck f28893 t28893 c28893.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28893 : StrictCut c28893 := physical c28893 f28893 t28893 check28893
theorem check28929 : FifthStrict.CornerKernel.rawCheck f28929 t28929 c28929.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28929 : StrictCut c28929 := physical c28929 f28929 t28929 check28929
theorem check28935 : FifthStrict.CornerKernel.rawCheck f28935 t28935 c28935.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28935 : StrictCut c28935 := physical c28935 f28935 t28935 check28935
theorem check28963 : FifthStrict.CornerKernel.rawCheck f28963 t28963 c28963.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28963 : StrictCut c28963 := physical c28963 f28963 t28963 check28963
theorem check28975 : FifthStrict.CornerKernel.rawCheck f28975 t28975 c28975.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28975 : StrictCut c28975 := physical c28975 f28975 t28975 check28975
theorem check28993 : FifthStrict.CornerKernel.rawCheck f28993 t28993 c28993.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28993 : StrictCut c28993 := physical c28993 f28993 t28993 check28993
theorem check29027 : FifthStrict.CornerKernel.rawCheck f29027 t29027 c29027.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29027 : StrictCut c29027 := physical c29027 f29027 t29027 check29027
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28883
  · exact area28893
  · exact area28929
  · exact area28935
  · exact area28963
  · exact area28975
  · exact area28993
  · exact area29027
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0351

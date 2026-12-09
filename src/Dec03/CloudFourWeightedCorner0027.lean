import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0027
def c31537 : Cut := ⟨31537,[(56593902016227524,58951981266903670),(346637649849393573,367860363105478894),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f31537 : AnnotatedLeaf := [⟨⟨46150486004646866,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25907108033281069,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t31537 : CornerProof.Search := (.branch (1,0) .done .done)
def c31639 : Cut := ⟨31639,[(73100456770960552,75458536021636699),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f31639 : AnnotatedLeaf := [⟨⟨16438583811718276,[4, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨55619010226209659,[4, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31639 : CornerProof.Search := (.branch (0,1) .done .done)
def c31704 : Cut := ⟨31704,[(72805696864626033,73100456770960552),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(-18357953355256130,-18017991256084720),(-8072702332061615,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f31704 : AnnotatedLeaf := [⟨⟨38600205120470307,[4, 0, 9, 6, 2, 7, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨33457388917457628,[4, 0, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩]
def t31704 : CornerProof.Search := (.branch (2,3) .done .done)
def c31731 : Cut := ⟨31731,[(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(9237070185481385,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]⟩
def f31731 : AnnotatedLeaf := [⟨⟨16742666498270362,[4, 0, 9, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨55314927539657573,[9, 6, 10, 1, 11, 7, 8, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t31731 : CornerProof.Search := (.branch (1,0) .done .done)
def c31757 : Cut := ⟨31757,[(66026219018932111,75458536021636699),(382008838609535774,385545957485549994),(0,14148475504056880),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f31757 : AnnotatedLeaf := [⟨⟨25946515971172442,[0, 5, 6, 2, 10, 1, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨46111078066755493,[0, 5, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31757 : CornerProof.Search := (.branch (1,0) .done .done)
def c31770 : Cut := ⟨31770,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8189162536121654,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4334958196011950),(-8159090380113836,-6799241983428197),(0,2152720621883097)]⟩
def f31770 : AnnotatedLeaf := [⟨⟨44502388604921456,[12, 9, 6, 2, 1, 8]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27555205433006479,[9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t31770 : CornerProof.Search := (.branch (1,3) .done .done)
def c32008 : Cut := ⟨32008,[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(-3059658892542689,-2719696793371279),(-4305441243766195,0)]⟩
def f32008 : AnnotatedLeaf := [⟨⟨46392937326615153,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25664656711312782,[0, 9, 6, 2, 1, 3, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 4 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t32008 : CornerProof.Search := (.branch (0,1) .done .done)
def c32081 : Cut := ⟨32081,[(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(215764251436867428,219301370312881648),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(8610882487532388,12291835151417000),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]⟩
def f32081 : AnnotatedLeaf := [⟨⟨24927689397672131,[2, 6, 12, 1, 4, 10, 11, 0]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨47129904640255804,[8, 0, 2, 6, 12, 1, 9, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t32081 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c31537,c31639,c31704,c31731,c31757,c31770,c32008,c32081]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31537,t31537,c31537.box),(f31639,t31639,c31639.box),(f31704,t31704,c31704.box),(f31731,t31731,c31731.box),(f31757,t31757,c31757.box),(f31770,t31770,c31770.box),(f32008,t32008,c32008.box),(f32081,t32081,c32081.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31537 : FifthStrict.CornerKernel.rawCheck f31537 t31537 c31537.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31537 : StrictCut c31537 := physical c31537 f31537 t31537 check31537
theorem check31639 : FifthStrict.CornerKernel.rawCheck f31639 t31639 c31639.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31639 : StrictCut c31639 := physical c31639 f31639 t31639 check31639
theorem check31704 : FifthStrict.CornerKernel.rawCheck f31704 t31704 c31704.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31704 : StrictCut c31704 := physical c31704 f31704 t31704 check31704
theorem check31731 : FifthStrict.CornerKernel.rawCheck f31731 t31731 c31731.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31731 : StrictCut c31731 := physical c31731 f31731 t31731 check31731
theorem check31757 : FifthStrict.CornerKernel.rawCheck f31757 t31757 c31757.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31757 : StrictCut c31757 := physical c31757 f31757 t31757 check31757
theorem check31770 : FifthStrict.CornerKernel.rawCheck f31770 t31770 c31770.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31770 : StrictCut c31770 := physical c31770 f31770 t31770 check31770
theorem check32008 : FifthStrict.CornerKernel.rawCheck f32008 t32008 c32008.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32008 : StrictCut c32008 := physical c32008 f32008 t32008 check32008
theorem check32081 : FifthStrict.CornerKernel.rawCheck f32081 t32081 c32081.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32081 : StrictCut c32081 := physical c32081 f32081 t32081 check32081
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31537
  · exact area31639
  · exact area31704
  · exact area31731
  · exact area31757
  · exact area31770
  · exact area32008
  · exact area32081
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0027

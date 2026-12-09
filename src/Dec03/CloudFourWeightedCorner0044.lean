import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0044
def c10133 : Cut := ⟨10133,[(14148475504056880,16506554754733027),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]⟩
def f10133 : AnnotatedLeaf := [⟨⟨21781616053208988,[0, 9, 8, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨16522573190057589,[0, 8, 5, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨33753404794661357,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t10133 : CornerProof.Search := (.branch (2,3) .done .done)
def c10244 : Cut := ⟨10244,[(61310060517579817,63668139768255964),(316572139403272702,318340698841279812),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f10244 : AnnotatedLeaf := [⟨⟨35142832580108558,[0, 9, 6, 2, 7, 3, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨24483855234397677,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12430906223421699,[0, 9, 2, 7, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t10244 : CornerProof.Search := (.branch (0,3) .done .done)
def c10245 : Cut := ⟨10245,[(61310060517579817,63668139768255964),(316572139403272702,318340698841279812),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f10245 : AnnotatedLeaf := [⟨⟨30035635778008352,[0, 9, 2, 7, 3, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14391397517084030,[0, 6, 2, 7, 10, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨27630560742835553,[0, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t10245 : CornerProof.Search := (.branch (2,1) .done .done)
def c10262 : Cut := ⟨10262,[(66026219018932111,70742377520284405),(318340698841279812,321877817717294032),(0,7074237752028440),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f10262 : AnnotatedLeaf := [⟨⟨2948052932317859,[0, 9, 2, 8, 3, 5]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4441928203206341,[0, 9, 6, 2, 3, 5]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨64667612902403735,[0, 9, 6, 7, 3, 5, 12]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩]
def t10262 : CornerProof.Search := (.branch (0,0) .done .done)
def c10382 : Cut := ⟨10382,[(66026219018932111,75458536021636699),(385545957485549994,389083076361564214),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f10382 : AnnotatedLeaf := [⟨⟨26672444709924829,[2, 1, 8, 0, 5]⟩,.terminal⟩,⟨⟨4974456156558852,[0, 5, 6, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨40410693171444254,[0, 5, 6, 7, 1, 8, 4]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t10382 : CornerProof.Search := (.branch (1,0) .done .done)
def c10389 : Cut := ⟨10389,[(66026219018932111,75458536021636699),(385545957485549994,389083076361564214),(14148475504056880,21222713256085320),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def f10389 : AnnotatedLeaf := [⟨⟨26672444709924829,[2, 1, 8, 0, 5]⟩,.terminal⟩,⟨⟨4974456156558852,[0, 5, 6, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨40410693171444254,[0, 5, 6, 7, 1, 8, 4]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t10389 : CornerProof.Search := (.branch (1,0) .done .done)
def c10458 : Cut := ⟨10458,[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f10458 : AnnotatedLeaf := [⟨⟨3081291311856013,[0, 9, 6, 2, 10, 1, 3, 5, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨27133441958808945,[0, 6, 2, 10, 1, 3, 5, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨41842860767262976,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t10458 : CornerProof.Search := (.branch (0,3) .done .done)
def c10490 : Cut := ⟨10490,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f10490 : AnnotatedLeaf := [⟨⟨47372604993269087,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22991628306950544,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1693360737708304,[0, 9, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t10490 : CornerProof.Search := (.branch (0,1) .done .done)
def cuts : List Cut := [c10133,c10244,c10245,c10262,c10382,c10389,c10458,c10490]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10133,t10133,c10133.box),(f10244,t10244,c10244.box),(f10245,t10245,c10245.box),(f10262,t10262,c10262.box),(f10382,t10382,c10382.box),(f10389,t10389,c10389.box),(f10458,t10458,c10458.box),(f10490,t10490,c10490.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10133 : FifthStrict.CornerKernel.rawCheck f10133 t10133 c10133.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10133 : StrictCut c10133 := physical c10133 f10133 t10133 check10133
theorem check10244 : FifthStrict.CornerKernel.rawCheck f10244 t10244 c10244.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10244 : StrictCut c10244 := physical c10244 f10244 t10244 check10244
theorem check10245 : FifthStrict.CornerKernel.rawCheck f10245 t10245 c10245.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10245 : StrictCut c10245 := physical c10245 f10245 t10245 check10245
theorem check10262 : FifthStrict.CornerKernel.rawCheck f10262 t10262 c10262.box = true := check_of_batch batchCheckOK 3 rfl
theorem area10262 : StrictCut c10262 := physical c10262 f10262 t10262 check10262
theorem check10382 : FifthStrict.CornerKernel.rawCheck f10382 t10382 c10382.box = true := check_of_batch batchCheckOK 4 rfl
theorem area10382 : StrictCut c10382 := physical c10382 f10382 t10382 check10382
theorem check10389 : FifthStrict.CornerKernel.rawCheck f10389 t10389 c10389.box = true := check_of_batch batchCheckOK 5 rfl
theorem area10389 : StrictCut c10389 := physical c10389 f10389 t10389 check10389
theorem check10458 : FifthStrict.CornerKernel.rawCheck f10458 t10458 c10458.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10458 : StrictCut c10458 := physical c10458 f10458 t10458 check10458
theorem check10490 : FifthStrict.CornerKernel.rawCheck f10490 t10490 c10490.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10490 : StrictCut c10490 := physical c10490 f10490 t10490 check10490
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10133
  · exact area10244
  · exact area10245
  · exact area10262
  · exact area10382
  · exact area10389
  · exact area10458
  · exact area10490
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0044

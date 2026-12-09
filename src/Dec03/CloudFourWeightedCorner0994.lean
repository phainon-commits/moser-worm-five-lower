import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0994
def c30591 : Cut := ⟨30591,[(63668139768255964,66026219018932111),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-11319617519410647,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]⟩
def f30591 : AnnotatedLeaf := [⟨⟨24463661070558470,[0, 8, 5, 3, 4]⟩,.terminal⟩,⟨⟨36381041020139412,[0, 2, 10, 3, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4260979118432386,[0, 9, 5, 3, 4]⟩,.terminal⟩,⟨⟨6951912828797666,[0, 9, 2, 10, 3, 7]⟩,(.rotate 5 .terminal)⟩]
def t30591 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) (.branch (0,1) (.branch (2,0) (.branch (1,0) .done (.branch (0,3) .done (.branch (1,2) .done .done))) .done) .done) .done))
def c30766 : Cut := ⟨30766,[(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(3537118876014220,14148475504056880),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]⟩
def f30766 : AnnotatedLeaf := [⟨⟨22593244063253804,[0, 9, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 1 8 true (.side 8 true) (.cut 0 5 true (.side 8 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal) .terminal)⟩,⟨⟨15006925014571056,[0, 9, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14482616666528523,[0, 8, 3, 1, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19974808293574551,[0, 9, 8, 3, 10, 1, 11, 4, 7]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t30766 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (0,3) .done (.branch (2,1) .done (.branch (1,3) (.branch (0,1) .done (.branch (2,0) .done .done)) .done))) .done))
def c31382 : Cut := ⟨31382,[(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18017991256084717),(-8072702332061615,-7534522176590841),(10198862975142293,10878787173485113),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]⟩
def f31382 : AnnotatedLeaf := [⟨⟨44604818159163219,[0, 6, 7, 3, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17975003127586977,[0, 9, 2, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨7109489672634077,[0, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2368283078543662,[0, 9, 7, 10, 3, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t31382 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (0,0) (.branch (0,3) .done (.branch (2,0) .done (.branch (1,0) .done (.branch (2,3) .done .done)))) .done)) .done)
def c31395 : Cut := ⟨31395,[(64847179393594037,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(11558711371827932,12238635570170752),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f31395 : AnnotatedLeaf := [⟨⟨14141919138545163,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8530529262980843,[0, 6, 2, 7, 10, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18902093232200193,[0, 9, 2, 7, 8, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨30483052404201734,[0, 6, 2, 7, 3, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t31395 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) (.branch (0,3) .done (.branch (0,1) (.branch (2,0) .done (.branch (1,0) (.branch (2,1) .done .done) .done)) .done)) .done))
def c31479 : Cut := ⟨31479,[(56593902016227524,58951981266903670),(346637649849393573,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-10878787173485114,-5439393586742557),(-15508175581039799,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f31479 : AnnotatedLeaf := [⟨⟨30599646851559467,[0, 2, 7, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19598692656681698,[0, 2, 7, 10, 1, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16797250197811686,[0, 9, 2, 7, 10, 1, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5062004331875083,[0, 2, 10, 1, 11, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t31479 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) (.branch (1,1) .done (.branch (0,1) .done (.branch (0,0) .done (.branch (2,0) (.branch (1,3) .done .done) .done)))) .done))
def c31818 : Cut := ⟨31818,[(70742377520284405,75458536021636699),(339563412097365133,360786125353450453),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]⟩
def f31818 : AnnotatedLeaf := [⟨⟨27576288620330848,[0, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨28056300066841723,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12322500845826908,[0, 2, 10, 1, 11, 5, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4102504504928455,[0, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t31818 : CornerProof.Search := (.branch (1,0) (.branch (0,3) .done (.branch (2,0) (.branch (0,0) .done (.branch (2,3) (.branch (2,1) (.branch (1,3) .done .done) .done) .done)) .done)) .done)
def c31870 : Cut := ⟨31870,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,14148475504056880),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f31870 : AnnotatedLeaf := [⟨⟨2644308264991353,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨40623181648774879,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17138779558660620,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11651324565501082,[2, 7, 1, 4, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩]
def t31870 : CornerProof.Search := (.branch (0,0) (.branch (2,1) .done (.branch (0,1) .done (.branch (1,3) .done (.branch (1,1) .done (.branch (1,0) .done (.branch (0,3) .done .done)))))) .done)
def c31911 : Cut := ⟨31911,[(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f31911 : AnnotatedLeaf := [⟨⟨27521429732837893,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨871447969048071,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13000423950740099,[0, 9, 6, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨30664292385301871,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t31911 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done (.branch (2,3) .done (.branch (0,1) (.branch (2,0) .done (.branch (1,3) .done (.branch (2,1) .done .done))) .done))))
def cuts : List Cut := [c30591,c30766,c31382,c31395,c31479,c31818,c31870,c31911]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30591,t30591,c30591.box),(f30766,t30766,c30766.box),(f31382,t31382,c31382.box),(f31395,t31395,c31395.box),(f31479,t31479,c31479.box),(f31818,t31818,c31818.box),(f31870,t31870,c31870.box),(f31911,t31911,c31911.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30591 : FifthStrict.CornerKernel.rawCheck f30591 t30591 c30591.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30591 : StrictCut c30591 := physical c30591 f30591 t30591 check30591
theorem check30766 : FifthStrict.CornerKernel.rawCheck f30766 t30766 c30766.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30766 : StrictCut c30766 := physical c30766 f30766 t30766 check30766
theorem check31382 : FifthStrict.CornerKernel.rawCheck f31382 t31382 c31382.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31382 : StrictCut c31382 := physical c31382 f31382 t31382 check31382
theorem check31395 : FifthStrict.CornerKernel.rawCheck f31395 t31395 c31395.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31395 : StrictCut c31395 := physical c31395 f31395 t31395 check31395
theorem check31479 : FifthStrict.CornerKernel.rawCheck f31479 t31479 c31479.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31479 : StrictCut c31479 := physical c31479 f31479 t31479 check31479
theorem check31818 : FifthStrict.CornerKernel.rawCheck f31818 t31818 c31818.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31818 : StrictCut c31818 := physical c31818 f31818 t31818 check31818
theorem check31870 : FifthStrict.CornerKernel.rawCheck f31870 t31870 c31870.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31870 : StrictCut c31870 := physical c31870 f31870 t31870 check31870
theorem check31911 : FifthStrict.CornerKernel.rawCheck f31911 t31911 c31911.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31911 : StrictCut c31911 := physical c31911 f31911 t31911 check31911
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30591
  · exact area30766
  · exact area31382
  · exact area31395
  · exact area31479
  · exact area31818
  · exact area31870
  · exact area31911
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0994

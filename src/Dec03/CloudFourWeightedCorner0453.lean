import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0453
def c15357 : Cut := ⟨15357,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-20397725950284588,-16318180760227671),(-9687242798473938,-8610882487532389),(-16318180760227671,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-4305441243766195,0)]⟩
def f15357 : AnnotatedLeaf := [⟨⟨10249839525569274,[4, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨61807754512358661,[4, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def t15357 : CornerProof.Search := (.branch (2,3) (.branch (0,0) .done (.branch (1,0) .done .done)) .done)
def c15502 : Cut := ⟨15502,[(66026219018932111,70742377520284405),(24759832132099540,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-7590619013549367,-4305441243766195)]⟩
def f15502 : AnnotatedLeaf := [⟨⟨21913534506469225,[4, 5, 2, 10, 1, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨50144059531458710,[4, 5, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t15502 : CornerProof.Search := (.branch (1,1) (.branch (2,1) .done (.branch (2,0) .done .done)) .done)
def c15553 : Cut := ⟨15553,[(57772941641565597,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f15553 : AnnotatedLeaf := [⟨⟨45446537065861462,[0, 5, 10, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨26611056972066473,[0, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩]
def t15553 : CornerProof.Search := (.branch (2,0) (.branch (1,1) .done (.branch (1,0) .done .done)) .done)
def c15589 : Cut := ⟨15589,[(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-17678029156913310,-16318180760227671),(-16145404664123229,-15069044353181680),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f15589 : AnnotatedLeaf := [⟨⟨31226583372025706,[0, 7, 8, 2, 10, 1, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨40831010665902229,[4, 7, 8, 2, 5, 10, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t15589 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (1,3) .done .done)) .done)
def c15654 : Cut := ⟨15654,[(0,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6007687331337722)]⟩
def f15654 : AnnotatedLeaf := [⟨⟨1120349598604258,[7, 0, 8, 1, 11, 4]⟩,.terminal⟩,⟨⟨70937244439323677,[7, 0, 8, 10, 1, 11, 4]⟩,.terminal⟩]
def t15654 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)
def c15753 : Cut := ⟨15753,[(63668139768255964,66026219018932111),(215764251436867428,219301370312881648),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f15753 : AnnotatedLeaf := [⟨⟨5142447412246393,[0, 9, 7, 2, 8, 10, 3, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨66915146625681542,[0, 9, 7, 2, 8, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t15753 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) (.branch (2,0) .done .done) .done))
def c15803 : Cut := ⟨15803,[(0,9432317002704587),(316572139403272702,318340698841279812),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]⟩
def f15803 : AnnotatedLeaf := [⟨⟨45750901569663830,[0, 1, 11, 8, 4, 5]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨26306692468264105,[5, 2, 10, 1, 8]⟩,.terminal⟩]
def t15803 : CornerProof.Search := (.branch (1,1) (.branch (2,0) (.branch (2,1) .done .done) .done) .done)
def c15989 : Cut := ⟨15989,[(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(0,3537118876014220),(8159090380113834,9518938776799473),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]⟩
def f15989 : AnnotatedLeaf := [⟨⟨32327270110541677,[0, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨39730323927386258,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t15989 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (1,0) .done .done) .done))
def cuts : List Cut := [c15357,c15502,c15553,c15589,c15654,c15753,c15803,c15989]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f15357,t15357,c15357.box),(f15502,t15502,c15502.box),(f15553,t15553,c15553.box),(f15589,t15589,c15589.box),(f15654,t15654,c15654.box),(f15753,t15753,c15753.box),(f15803,t15803,c15803.box),(f15989,t15989,c15989.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check15357 : FifthStrict.CornerKernel.rawCheck f15357 t15357 c15357.box = true := check_of_batch batchCheckOK 0 rfl
theorem area15357 : StrictCut c15357 := physical c15357 f15357 t15357 check15357
theorem check15502 : FifthStrict.CornerKernel.rawCheck f15502 t15502 c15502.box = true := check_of_batch batchCheckOK 1 rfl
theorem area15502 : StrictCut c15502 := physical c15502 f15502 t15502 check15502
theorem check15553 : FifthStrict.CornerKernel.rawCheck f15553 t15553 c15553.box = true := check_of_batch batchCheckOK 2 rfl
theorem area15553 : StrictCut c15553 := physical c15553 f15553 t15553 check15553
theorem check15589 : FifthStrict.CornerKernel.rawCheck f15589 t15589 c15589.box = true := check_of_batch batchCheckOK 3 rfl
theorem area15589 : StrictCut c15589 := physical c15589 f15589 t15589 check15589
theorem check15654 : FifthStrict.CornerKernel.rawCheck f15654 t15654 c15654.box = true := check_of_batch batchCheckOK 4 rfl
theorem area15654 : StrictCut c15654 := physical c15654 f15654 t15654 check15654
theorem check15753 : FifthStrict.CornerKernel.rawCheck f15753 t15753 c15753.box = true := check_of_batch batchCheckOK 5 rfl
theorem area15753 : StrictCut c15753 := physical c15753 f15753 t15753 check15753
theorem check15803 : FifthStrict.CornerKernel.rawCheck f15803 t15803 c15803.box = true := check_of_batch batchCheckOK 6 rfl
theorem area15803 : StrictCut c15803 := physical c15803 f15803 t15803 check15803
theorem check15989 : FifthStrict.CornerKernel.rawCheck f15989 t15989 c15989.box = true := check_of_batch batchCheckOK 7 rfl
theorem area15989 : StrictCut c15989 := physical c15989 f15989 t15989 check15989
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area15357
  · exact area15502
  · exact area15553
  · exact area15589
  · exact area15654
  · exact area15753
  · exact area15803
  · exact area15989
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0453

import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0050
def c15638 : Cut := ⟨15638,[(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f15638 : AnnotatedLeaf := [⟨⟨29263005143465697,[0, 2, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨12450586966224215,[0, 2, 8, 5, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩,⟨⟨30344001928238022,[0, 2, 8, 3, 10, 1, 11, 6, 4, 7]⟩,(.rotate 9 .terminal)⟩]
def t15638 : CornerProof.Search := (.branch (2,0) .done .done)
def c15685 : Cut := ⟨15685,[(14148475504056880,18864634005409174),(136179076726547474,137947636164554584),(7074237752028440,14148475504056880),(0,1359848396685639),(4305441243766194,5381801554707742),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]⟩
def f15685 : AnnotatedLeaf := [⟨⟨21454040234881551,[4, 0, 9, 2, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18386117408159424,[4, 0, 9, 2, 10, 1, 11, 6]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32217436394886960,[8, 1, 11, 6, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩]
def t15685 : CornerProof.Search := (.branch (2,3) .done .done)
def c15712 : Cut := ⟨15712,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(-6799241983428197,-6119317785085377),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f15712 : AnnotatedLeaf := [⟨⟨18389866006706331,[9, 2, 7, 10, 1, 3, 4, 12]⟩,.terminal⟩,⟨⟨26255406006366174,[2, 10, 1, 8, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27412322024855430,[4, 0, 6, 2, 7, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t15712 : CornerProof.Search := (.branch (2,3) .done .done)
def c15942 : Cut := ⟨15942,[(56593902016227524,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f15942 : AnnotatedLeaf := [⟨⟨37100472145141170,[0, 2, 7, 10, 11, 5]⟩,.terminal⟩,⟨⟨14373464039252652,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨20583657853534112,[2, 7, 10, 1, 3, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t15942 : CornerProof.Search := (.branch (2,0) .done .done)
def c16290 : Cut := ⟨16290,[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f16290 : AnnotatedLeaf := [⟨⟨16892623412387496,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19572779684574528,[0, 9, 6, 2, 7, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨35592190940965910,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16290 : CornerProof.Search := (.branch (1,3) .done .done)
def c16389 : Cut := ⟨16389,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(10878787173485113,16318180760227669),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f16389 : AnnotatedLeaf := [⟨⟨34728505917104136,[2, 7, 1, 3, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨33005993991497411,[0, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4323094129326387,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.rotate 5 .terminal)⟩]
def t16389 : CornerProof.Search := (.branch (0,1) .done .done)
def c16397 : Cut := ⟨16397,[(2358079250676146,3537118876014219),(124683440379501259,125567720098504814),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(6996342021120065,7534522176590839),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f16397 : AnnotatedLeaf := [⟨⟨15218751915912067,[7, 0, 2, 3, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨13328251186466499,[0, 2, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.rotate 9 .terminal)⟩,⟨⟨43510590935549369,[9, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t16397 : CornerProof.Search := (.branch (2,1) .done .done)
def c16433 : Cut := ⟨16433,[(70742377520284405,73100456770960552),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f16433 : AnnotatedLeaf := [⟨⟨29378338871158142,[0, 9, 5, 1, 11, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨29914122030763245,[0, 8, 5, 10, 11, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨12765133136006548,[0, 9, 8, 5, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t16433 : CornerProof.Search := (.branch (1,1) .done .done)
def cuts : List Cut := [c15638,c15685,c15712,c15942,c16290,c16389,c16397,c16433]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f15638,t15638,c15638.box),(f15685,t15685,c15685.box),(f15712,t15712,c15712.box),(f15942,t15942,c15942.box),(f16290,t16290,c16290.box),(f16389,t16389,c16389.box),(f16397,t16397,c16397.box),(f16433,t16433,c16433.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check15638 : FifthStrict.CornerKernel.rawCheck f15638 t15638 c15638.box = true := check_of_batch batchCheckOK 0 rfl
theorem area15638 : StrictCut c15638 := physical c15638 f15638 t15638 check15638
theorem check15685 : FifthStrict.CornerKernel.rawCheck f15685 t15685 c15685.box = true := check_of_batch batchCheckOK 1 rfl
theorem area15685 : StrictCut c15685 := physical c15685 f15685 t15685 check15685
theorem check15712 : FifthStrict.CornerKernel.rawCheck f15712 t15712 c15712.box = true := check_of_batch batchCheckOK 2 rfl
theorem area15712 : StrictCut c15712 := physical c15712 f15712 t15712 check15712
theorem check15942 : FifthStrict.CornerKernel.rawCheck f15942 t15942 c15942.box = true := check_of_batch batchCheckOK 3 rfl
theorem area15942 : StrictCut c15942 := physical c15942 f15942 t15942 check15942
theorem check16290 : FifthStrict.CornerKernel.rawCheck f16290 t16290 c16290.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16290 : StrictCut c16290 := physical c16290 f16290 t16290 check16290
theorem check16389 : FifthStrict.CornerKernel.rawCheck f16389 t16389 c16389.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16389 : StrictCut c16389 := physical c16389 f16389 t16389 check16389
theorem check16397 : FifthStrict.CornerKernel.rawCheck f16397 t16397 c16397.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16397 : StrictCut c16397 := physical c16397 f16397 t16397 check16397
theorem check16433 : FifthStrict.CornerKernel.rawCheck f16433 t16433 c16433.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16433 : StrictCut c16433 := physical c16433 f16433 t16433 check16433
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area15638
  · exact area15685
  · exact area15712
  · exact area15942
  · exact area16290
  · exact area16389
  · exact area16397
  · exact area16433
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0050

import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0080
def c33310 : Cut := ⟨33310,[(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f33310 : AnnotatedLeaf := [⟨⟨22783899859440571,[0, 2, 7, 1, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27515316699332369,[0, 6, 2, 1, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21758377479154995,[0, 2, 12, 1, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t33310 : CornerProof.Search := (.branch (2,1) .done .done)
def c33356 : Cut := ⟨33356,[(66026219018932111,70742377520284405),(318340698841279812,339563412097365133),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-4527869345618410),(5439393586742556,6799241983428195),(0,2152720621883097)]⟩
def f33356 : AnnotatedLeaf := [⟨⟨37752970053981424,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24112644462412297,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10191979521534213,[0, 6, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t33356 : CornerProof.Search := (.branch (1,0) .done .done)
def c33358 : Cut := ⟨33358,[(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(222838489188895868,224607048626902978),(10878787173485113,16318180760227669),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-12916323731298583,-8768620163761114),(0,2719696793371278),(-4305441243766195,-3229080932824647)]⟩
def f33358 : AnnotatedLeaf := [⟨⟨13165257079361403,[0, 2, 12, 9, 1, 5, 10]⟩,.terminal⟩,⟨⟨18005665867666193,[0, 2, 7, 12, 1, 5, 10]⟩,.terminal⟩,⟨⟨40886671090900339,[0, 11, 6, 2, 7, 1, 10]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t33358 : CornerProof.Search := (.branch (0,0) .done .done)
def c33382 : Cut := ⟨33382,[(56593902016227524,58951981266903670),(374934600857507334,389083076361564214),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f33382 : AnnotatedLeaf := [⟨⟨19911205577333063,[0, 5, 2, 1, 11, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4214477754665347,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨47931910705929525,[0, 9, 6, 7, 10, 1, 8, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 4 true (.side 0 true) .terminal .terminal))⟩]
def t33382 : CornerProof.Search := (.branch (1,3) .done .done)
def c33383 : Cut := ⟨33383,[(56593902016227524,58951981266903670),(374934600857507334,389083076361564214),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f33383 : AnnotatedLeaf := [⟨⟨29478333698807733,[0, 5, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11437171701863370,[0, 2, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨31142088637256832,[0, 6, 7, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t33383 : CornerProof.Search := (.branch (1,3) .done .done)
def c33399 : Cut := ⟨33399,[(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f33399 : AnnotatedLeaf := [⟨⟨14249450758185557,[0, 9, 2, 7, 1, 11, 8, 4]⟩,.terminal⟩,⟨⟨31128854035132668,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26679289244609709,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t33399 : CornerProof.Search := (.branch (2,3) .done .done)
def c33420 : Cut := ⟨33420,[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2690900777353873,-2152720621883098)]⟩
def f33420 : AnnotatedLeaf := [⟨⟨31991951105492496,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6476291340136451,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33589351592298987,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33420 : CornerProof.Search := (.branch (1,3) .done .done)
def c33494 : Cut := ⟨33494,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-2039772595028460,0),(-3229080932824647,-2152720621883098)]⟩
def f33494 : AnnotatedLeaf := [⟨⟨540404285708753,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨17433485840279601,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨54083703911939581,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t33494 : CornerProof.Search := (.branch (2,0) .done .done)
def cuts : List Cut := [c33310,c33356,c33358,c33382,c33383,c33399,c33420,c33494]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33310,t33310,c33310.box),(f33356,t33356,c33356.box),(f33358,t33358,c33358.box),(f33382,t33382,c33382.box),(f33383,t33383,c33383.box),(f33399,t33399,c33399.box),(f33420,t33420,c33420.box),(f33494,t33494,c33494.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33310 : FifthStrict.CornerKernel.rawCheck f33310 t33310 c33310.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33310 : StrictCut c33310 := physical c33310 f33310 t33310 check33310
theorem check33356 : FifthStrict.CornerKernel.rawCheck f33356 t33356 c33356.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33356 : StrictCut c33356 := physical c33356 f33356 t33356 check33356
theorem check33358 : FifthStrict.CornerKernel.rawCheck f33358 t33358 c33358.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33358 : StrictCut c33358 := physical c33358 f33358 t33358 check33358
theorem check33382 : FifthStrict.CornerKernel.rawCheck f33382 t33382 c33382.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33382 : StrictCut c33382 := physical c33382 f33382 t33382 check33382
theorem check33383 : FifthStrict.CornerKernel.rawCheck f33383 t33383 c33383.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33383 : StrictCut c33383 := physical c33383 f33383 t33383 check33383
theorem check33399 : FifthStrict.CornerKernel.rawCheck f33399 t33399 c33399.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33399 : StrictCut c33399 := physical c33399 f33399 t33399 check33399
theorem check33420 : FifthStrict.CornerKernel.rawCheck f33420 t33420 c33420.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33420 : StrictCut c33420 := physical c33420 f33420 t33420 check33420
theorem check33494 : FifthStrict.CornerKernel.rawCheck f33494 t33494 c33494.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33494 : StrictCut c33494 := physical c33494 f33494 t33494 check33494
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33310
  · exact area33356
  · exact area33358
  · exact area33382
  · exact area33383
  · exact area33399
  · exact area33420
  · exact area33494
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0080

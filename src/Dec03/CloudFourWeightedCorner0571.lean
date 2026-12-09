import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0571
def c11558 : Cut := ⟨11558,[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f11558 : AnnotatedLeaf := [⟨⟨13707784168084852,[0, 6, 2, 7, 10, 1, 3, 12]⟩,.terminal⟩,⟨⟨28642266368720254,[2, 7, 1, 11, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13466664758684761,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12073761129684524,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨4167117612753542,[2, 7, 10, 1, 11, 8, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t11558 : CornerProof.Search := (.branch (1,3) (.branch (0,0) .done (.branch (1,0) .done .done)) .done)
def c11628 : Cut := ⟨11628,[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-8397280720373878,-6458161865649292),(-11898673470999344,-11558711371827934),(-8610882487532389,-8072702332061615),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f11628 : AnnotatedLeaf := [⟨⟨11997607277598322,[12, 0, 6, 2, 1, 11, 8, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨8490655400686422,[0, 6, 2, 7, 1, 3, 4, 12]⟩,.terminal⟩,⟨⟨22047664529624057,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,.terminal⟩,⟨⟨20236391843508631,[0, 9, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9285274986510502,[0, 6, 2, 1, 3, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t11628 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) (.branch (2,0) .done .done) .done))
def c11713 : Cut := ⟨11713,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f11713 : AnnotatedLeaf := [⟨⟨2792494130669599,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17625878013660313,[0, 9, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16944772629221626,[0, 6, 2, 7, 10, 11, 8, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4632308181265102,[0, 9, 6, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 6 true (.side 4 true) (.cut 3 5 true (.side 0 true) .terminal .terminal) .terminal))⟩,⟨⟨30062141083111293,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11713 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (1,3) .done .done) .done))
def c11954 : Cut := ⟨11954,[(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f11954 : AnnotatedLeaf := [⟨⟨3416953815455973,[0, 7, 2, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨36881263864820944,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7513748692805645,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨18210238512055709,[0, 9, 2, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6035389152789662,[0, 9, 7, 8, 1, 6, 12]⟩,(.rotate 4 .terminal)⟩]
def t11954 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) .done (.branch (1,3) .done .done)))
def c11961 : Cut := ⟨11961,[(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(0,14148475504056880),(10878787173485113,19037877553598947),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]⟩
def f11961 : AnnotatedLeaf := [⟨⟨8483874204626700,[0, 9, 7, 8, 11, 5]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨8489935329149201,[0, 6, 7, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨20160781089508693,[0, 6, 7, 8, 11, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10063821333350889,[0, 9, 6, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24859182081292451,[0, 9, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t11961 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) (.branch (1,3) .done .done) .done))
def c11980 : Cut := ⟨11980,[(58951981266903670,61310060517579817),(312150740808254927,313035020527258482),(4421398595017775,5305678314021330),(14958332363542030,15638256561884849),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f11980 : AnnotatedLeaf := [⟨⟨18348851310193235,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5558265702590233,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨364084252473933,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16487535994112754,[7, 10, 1, 4, 12, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨31298856778557778,[0, 9, 2, 10, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t11980 : CornerProof.Search := (.branch (0,3) .done (.branch (1,0) .done (.branch (2,0) .done .done)))
def c12370 : Cut := ⟨12370,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f12370 : AnnotatedLeaf := [⟨⟨11047380182140465,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨21252251949977589,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20067170997036426,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2015423451297515,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17675367457475939,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t12370 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (1,3) .done .done) .done))
def c12457 : Cut := ⟨12457,[(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,10611356628042660),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f12457 : AnnotatedLeaf := [⟨⟨7674494701527861,[0, 9, 2, 7, 1, 11, 3, 5, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14982514135496421,[0, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨21447179775468388,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨21233818104213212,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 6 true (.side 5 true) (.cut 3 5 true (.side 0 true) .terminal .terminal) .terminal))⟩,⟨⟨6719587321222052,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t12457 : CornerProof.Search := (.branch (0,1) (.branch (1,0) (.branch (0,0) .done .done) .done) .done)
def cuts : List Cut := [c11558,c11628,c11713,c11954,c11961,c11980,c12370,c12457]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11558,t11558,c11558.box),(f11628,t11628,c11628.box),(f11713,t11713,c11713.box),(f11954,t11954,c11954.box),(f11961,t11961,c11961.box),(f11980,t11980,c11980.box),(f12370,t12370,c12370.box),(f12457,t12457,c12457.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11558 : FifthStrict.CornerKernel.rawCheck f11558 t11558 c11558.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11558 : StrictCut c11558 := physical c11558 f11558 t11558 check11558
theorem check11628 : FifthStrict.CornerKernel.rawCheck f11628 t11628 c11628.box = true := check_of_batch batchCheckOK 1 rfl
theorem area11628 : StrictCut c11628 := physical c11628 f11628 t11628 check11628
theorem check11713 : FifthStrict.CornerKernel.rawCheck f11713 t11713 c11713.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11713 : StrictCut c11713 := physical c11713 f11713 t11713 check11713
theorem check11954 : FifthStrict.CornerKernel.rawCheck f11954 t11954 c11954.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11954 : StrictCut c11954 := physical c11954 f11954 t11954 check11954
theorem check11961 : FifthStrict.CornerKernel.rawCheck f11961 t11961 c11961.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11961 : StrictCut c11961 := physical c11961 f11961 t11961 check11961
theorem check11980 : FifthStrict.CornerKernel.rawCheck f11980 t11980 c11980.box = true := check_of_batch batchCheckOK 5 rfl
theorem area11980 : StrictCut c11980 := physical c11980 f11980 t11980 check11980
theorem check12370 : FifthStrict.CornerKernel.rawCheck f12370 t12370 c12370.box = true := check_of_batch batchCheckOK 6 rfl
theorem area12370 : StrictCut c12370 := physical c12370 f12370 t12370 check12370
theorem check12457 : FifthStrict.CornerKernel.rawCheck f12457 t12457 c12457.box = true := check_of_batch batchCheckOK 7 rfl
theorem area12457 : StrictCut c12457 := physical c12457 f12457 t12457 check12457
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11558
  · exact area11628
  · exact area11713
  · exact area11954
  · exact area11961
  · exact area11980
  · exact area12370
  · exact area12457
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0571

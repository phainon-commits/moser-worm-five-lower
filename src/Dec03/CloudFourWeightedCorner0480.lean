import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0480
def c9433 : Cut := ⟨9433,[(66026219018932111,75458536021636699),(344869090411386463,345753370130390018),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-9687242798473938,-9149062643003164),(-5439393586742557,0),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f9433 : AnnotatedLeaf := [⟨⟨7889026732225401,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨30011118902212887,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨34157448403489646,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t9433 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done (.branch (2,0) .done .done)))
def c9527 : Cut := ⟨9527,[(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(2719696793371278,5439393586742556),(-10225422953944712,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
def f9527 : AnnotatedLeaf := [⟨⟨4440855045016406,[0, 9, 8, 5, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5598883127197532,[0, 9, 5, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨62017855865713997,[0, 9, 5, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t9527 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done (.branch (1,0) .done .done)))
def c9650 : Cut := ⟨9650,[(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-12449598768379580,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f9650 : AnnotatedLeaf := [⟨⟨15925876736315850,[0, 9, 6, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨31580667399541462,[0, 9, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨24551049902070622,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t9650 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done (.branch (0,0) .done .done)) .done)
def c9801 : Cut := ⟨9801,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f9801 : AnnotatedLeaf := [⟨⟨1413355591800833,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨39306928997202111,[2, 7, 10, 1, 11, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨31337309448924990,[2, 7, 10, 1, 3, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t9801 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) (.branch (1,3) .done .done) .done))
def c10232 : Cut := ⟨10232,[(58951981266903670,61310060517579817),(311266461089251372,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f10232 : AnnotatedLeaf := [⟨⟨6323717671384453,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨4428844413184570,[2, 10, 11, 4, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨61305031953358912,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t10232 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (0,1) .done .done)))
def c10237 : Cut := ⟨10237,[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f10237 : AnnotatedLeaf := [⟨⟨14572710204296551,[0, 9, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨42886248459921491,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14598635373709893,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t10237 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done (.branch (1,3) .done .done)))
def c10295 : Cut := ⟨10295,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-9065518347899648),(-2719696793371279,-1359848396685640),(-4271645511586466,-2152720621883098)]⟩
def f10295 : AnnotatedLeaf := [⟨⟨24218377836462452,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨12753297447259739,[2, 7, 10, 1, 11, 4, 0, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨35085918754205743,[0, 9, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t10295 : CornerProof.Search := (.branch (1,0) .done (.branch (2,1) .done (.branch (2,0) .done .done)))
def c10335 : Cut := ⟨10335,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f10335 : AnnotatedLeaf := [⟨⟨24483779742522980,[2, 7, 1, 12, 0, 9, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨9938259318415136,[2, 7, 1, 3, 12, 0, 9, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨37635554976989818,[2, 7, 1, 11, 8, 4, 0, 9, 6]⟩,(.rotate 8 .terminal)⟩]
def t10335 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done (.branch (2,0) .done .done)) .done)
def cuts : List Cut := [c9433,c9527,c9650,c9801,c10232,c10237,c10295,c10335]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9433,t9433,c9433.box),(f9527,t9527,c9527.box),(f9650,t9650,c9650.box),(f9801,t9801,c9801.box),(f10232,t10232,c10232.box),(f10237,t10237,c10237.box),(f10295,t10295,c10295.box),(f10335,t10335,c10335.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9433 : FifthStrict.CornerKernel.rawCheck f9433 t9433 c9433.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9433 : StrictCut c9433 := physical c9433 f9433 t9433 check9433
theorem check9527 : FifthStrict.CornerKernel.rawCheck f9527 t9527 c9527.box = true := check_of_batch batchCheckOK 1 rfl
theorem area9527 : StrictCut c9527 := physical c9527 f9527 t9527 check9527
theorem check9650 : FifthStrict.CornerKernel.rawCheck f9650 t9650 c9650.box = true := check_of_batch batchCheckOK 2 rfl
theorem area9650 : StrictCut c9650 := physical c9650 f9650 t9650 check9650
theorem check9801 : FifthStrict.CornerKernel.rawCheck f9801 t9801 c9801.box = true := check_of_batch batchCheckOK 3 rfl
theorem area9801 : StrictCut c9801 := physical c9801 f9801 t9801 check9801
theorem check10232 : FifthStrict.CornerKernel.rawCheck f10232 t10232 c10232.box = true := check_of_batch batchCheckOK 4 rfl
theorem area10232 : StrictCut c10232 := physical c10232 f10232 t10232 check10232
theorem check10237 : FifthStrict.CornerKernel.rawCheck f10237 t10237 c10237.box = true := check_of_batch batchCheckOK 5 rfl
theorem area10237 : StrictCut c10237 := physical c10237 f10237 t10237 check10237
theorem check10295 : FifthStrict.CornerKernel.rawCheck f10295 t10295 c10295.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10295 : StrictCut c10295 := physical c10295 f10295 t10295 check10295
theorem check10335 : FifthStrict.CornerKernel.rawCheck f10335 t10335 c10335.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10335 : StrictCut c10335 := physical c10335 f10335 t10335 check10335
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9433
  · exact area9527
  · exact area9650
  · exact area9801
  · exact area10232
  · exact area10237
  · exact area10295
  · exact area10335
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0480

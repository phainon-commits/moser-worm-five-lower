import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0585
def c21498 : Cut := ⟨21498,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3094979016512442,3537118876014220),(-679924198342820,0),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-2237322001891147),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f21498 : AnnotatedLeaf := [⟨⟨14180311712878947,[0, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨24946637878773126,[0, 2, 7, 10, 1, 4, 12]⟩,.terminal⟩,⟨⟨6808899250267549,[2, 7, 1, 3, 4, 12, 0, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨16276752759745037,[0, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9844992436263273,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩]
def t21498 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done (.branch (2,0) .done .done)))
def c21577 : Cut := ⟨21577,[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-10878787173485114,-2719696793371279),(-8610882487532389,-935845120263827),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f21577 : AnnotatedLeaf := [⟨⟨20920244691030146,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2140834359317736,[0, 9, 2, 1, 11, 8, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21218806900889236,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 8 .terminal)⟩,⟨⟨13179394464736616,[0, 9, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14598313621954200,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t21577 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done (.branch (1,1) .done .done)) .done)
def c21726 : Cut := ⟨21726,[(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f21726 : AnnotatedLeaf := [⟨⟨34787997099087413,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17303897589843493,[0, 9, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨731901016261438,[0, 9, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16409169253313648,[0, 9, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2824629079421942,[0, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t21726 : CornerProof.Search := (.branch (0,3) .done (.branch (1,0) (.branch (0,0) .done .done) .done))
def c21741 : Cut := ⟨21741,[(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]⟩
def f21741 : AnnotatedLeaf := [⟨⟨34992354885737174,[2, 10, 1, 11, 5, 12, 0]⟩,(.rotate 3 .terminal)⟩,⟨⟨523559453467696,[0, 9, 6, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨8800527050228326,[0, 9, 6, 7, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨2717390373901312,[0, 9, 2, 10, 1, 3, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨25023762274593425,[0, 9, 6, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t21741 : CornerProof.Search := (.branch (2,1) (.branch (1,0) .done (.branch (2,0) .done .done)) .done)
def c21775 : Cut := ⟨21775,[(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-12238635570170754,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]⟩
def f21775 : AnnotatedLeaf := [⟨⟨21205901407015,[4, 0, 2, 1, 9, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7058662256302866,[0, 6, 2, 7, 12, 1, 9, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15031922658633942,[2, 12, 1, 8, 4, 10, 0, 6]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨29081751975825852,[2, 7, 1, 8, 4, 10, 0, 6]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨20864051245758259,[4, 0, 6, 2, 1, 9, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t21775 : CornerProof.Search := (.branch (1,3) (.branch (0,1) (.branch (0,0) .done .done) .done) .done)
def c24261 : Cut := ⟨24261,[(70742377520284405,71067360526655314),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f24261 : AnnotatedLeaf := [⟨⟨9735267878128255,[0, 6, 2, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨3445289091771812,[0, 6, 2, 7, 1, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨41949911648743631,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨15536199412343296,[0, 6, 2, 7, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨1390926006940940,[2, 1, 4, 0, 6]⟩,.terminal⟩]
def t24261 : CornerProof.Search := (.branch (0,0) .done (.branch (0,1) .done (.branch (0,3) .done .done)))
def c25791 : Cut := ⟨25791,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-15298294462713442),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10225422953944712,-9687242798473938),(-5439393586742557,0),(-3229080932824647,-1076360310941549)]⟩
def f25791 : AnnotatedLeaf := [⟨⟨3380422344661001,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7891572815253137,[2, 7, 1, 11, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨38744218491165787,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11274269009351599,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨10767111377496410,[2, 7, 10, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t25791 : CornerProof.Search := (.branch (1,0) (.branch (0,1) .done (.branch (2,0) .done .done)) .done)
def c25819 : Cut := ⟨25819,[(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,10611356628042660),(-14958332363542032,-14278408165199213),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-10225422953944712,-9687242798473938),(-5439393586742557,-1359848396685640),(-4305441243766195,-1076360310941549)]⟩
def f25819 : AnnotatedLeaf := [⟨⟨35462481975901084,[0, 9, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11214246330554698,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨8359549850926143,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13983254729599515,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3038061150946493,[0, 9, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t25819 : CornerProof.Search := (.branch (1,0) .done (.branch (1,3) .done (.branch (2,3) .done .done)))
def cuts : List Cut := [c21498,c21577,c21726,c21741,c21775,c24261,c25791,c25819]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f21498,t21498,c21498.box),(f21577,t21577,c21577.box),(f21726,t21726,c21726.box),(f21741,t21741,c21741.box),(f21775,t21775,c21775.box),(f24261,t24261,c24261.box),(f25791,t25791,c25791.box),(f25819,t25819,c25819.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check21498 : FifthStrict.CornerKernel.rawCheck f21498 t21498 c21498.box = true := check_of_batch batchCheckOK 0 rfl
theorem area21498 : StrictCut c21498 := physical c21498 f21498 t21498 check21498
theorem check21577 : FifthStrict.CornerKernel.rawCheck f21577 t21577 c21577.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21577 : StrictCut c21577 := physical c21577 f21577 t21577 check21577
theorem check21726 : FifthStrict.CornerKernel.rawCheck f21726 t21726 c21726.box = true := check_of_batch batchCheckOK 2 rfl
theorem area21726 : StrictCut c21726 := physical c21726 f21726 t21726 check21726
theorem check21741 : FifthStrict.CornerKernel.rawCheck f21741 t21741 c21741.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21741 : StrictCut c21741 := physical c21741 f21741 t21741 check21741
theorem check21775 : FifthStrict.CornerKernel.rawCheck f21775 t21775 c21775.box = true := check_of_batch batchCheckOK 4 rfl
theorem area21775 : StrictCut c21775 := physical c21775 f21775 t21775 check21775
theorem check24261 : FifthStrict.CornerKernel.rawCheck f24261 t24261 c24261.box = true := check_of_batch batchCheckOK 5 rfl
theorem area24261 : StrictCut c24261 := physical c24261 f24261 t24261 check24261
theorem check25791 : FifthStrict.CornerKernel.rawCheck f25791 t25791 c25791.box = true := check_of_batch batchCheckOK 6 rfl
theorem area25791 : StrictCut c25791 := physical c25791 f25791 t25791 check25791
theorem check25819 : FifthStrict.CornerKernel.rawCheck f25819 t25819 c25819.box = true := check_of_batch batchCheckOK 7 rfl
theorem area25819 : StrictCut c25819 := physical c25819 f25819 t25819 check25819
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area21498
  · exact area21577
  · exact area21726
  · exact area21741
  · exact area21775
  · exact area24261
  · exact area25791
  · exact area25819
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0585

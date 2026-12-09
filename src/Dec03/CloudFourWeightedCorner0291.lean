import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0291
def c29356 : Cut := ⟨29356,[(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(0,21222713256085320),(6799241983428195,8159090380113834),(3229080932824645,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,4305441243766194)]⟩
def f29356 : AnnotatedLeaf := [⟨⟨24303783763726314,[0, 8, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨19946115824319776,[0, 2, 3, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨27807694449881844,[0, 8, 3, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t29356 : CornerProof.Search := (.branch (0,1) .done (.branch (0,3) .done .done))
def c29366 : Cut := ⟨29366,[(60131020892241743,61310060517579817),(208690013684838987,209574293403842542),(3537118876014220,7074237752028440),(13767714469046197,16318180760227669),(-6996342021120067,-6727251943384680),(5439393586742556,8159090380113834),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f29366 : AnnotatedLeaf := [⟨⟨20246901227426280,[0, 9, 2, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15399468774098240,[2, 8, 10, 1, 6, 12, 0, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨36411224036403414,[0, 2, 1, 6, 12]⟩,.terminal⟩]
def t29366 : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done .done) .done)
def c29384 : Cut := ⟨29384,[(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,10611356628042660),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f29384 : AnnotatedLeaf := [⟨⟨5345457793945238,[0, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨16193233612741843,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨50518902631240853,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t29384 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done .done) .done)
def c29397 : Cut := ⟨29397,[(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(2699240002711880,8610882487532388),(5439393586742556,10878787173485113),(-4305441243766195,0)]⟩
def f29397 : AnnotatedLeaf := [⟨⟨1126300042662316,[0, 9, 2, 3, 1, 11, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨18036688733564082,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨52894605261701536,[0, 2, 3, 11, 1, 4]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩]
def t29397 : CornerProof.Search := (.branch (0,1) .done (.branch (2,0) .done .done))
def c29454 : Cut := ⟨29454,[(9432317002704587,14148475504056880),(141484755040568805,162707468296654125),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,14829923389094637),(2719696793371278,4079545190056917),(0,2152720621883097)]⟩
def f29454 : AnnotatedLeaf := [⟨⟨8435635752701168,[0, 2, 3, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19040984965284239,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨44580973319942528,[0, 9, 2, 10, 3, 11, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t29454 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done .done))
def c29480 : Cut := ⟨29480,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,4421398595017775),(-7139204082599607,-6799241983428197),(-2690900777353873,-2152720621883098),(-9518938776799475,-6799241983428197),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]⟩
def f29480 : AnnotatedLeaf := [⟨⟨11633432736959059,[9, 2, 7, 10, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨20846594140681066,[0, 9, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨39577567160287809,[2, 7, 10, 1, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t29480 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done .done))
def c29750 : Cut := ⟨29750,[(66026219018932111,70742377520284405),(332489174345336692,336026293221350912),(0,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8001614633239437,0)]⟩
def f29750 : AnnotatedLeaf := [⟨⟨1643124128700099,[0, 2, 7, 1, 3, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1470424918048496,[0, 6, 2, 1, 3, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨68944044991179339,[0, 6, 2, 7, 1, 5]⟩,(.rotate 5 .terminal)⟩]
def t29750 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done .done))
def c29780 : Cut := ⟨29780,[(63668139768255964,66026219018932111),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]⟩
def f29780 : AnnotatedLeaf := [⟨⟨30559164679056177,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1041526445004515,[0, 9, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨40456902913867243,[0, 9, 6, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t29780 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done .done) .done)
def cuts : List Cut := [c29356,c29366,c29384,c29397,c29454,c29480,c29750,c29780]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29356,t29356,c29356.box),(f29366,t29366,c29366.box),(f29384,t29384,c29384.box),(f29397,t29397,c29397.box),(f29454,t29454,c29454.box),(f29480,t29480,c29480.box),(f29750,t29750,c29750.box),(f29780,t29780,c29780.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29356 : FifthStrict.CornerKernel.rawCheck f29356 t29356 c29356.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29356 : StrictCut c29356 := physical c29356 f29356 t29356 check29356
theorem check29366 : FifthStrict.CornerKernel.rawCheck f29366 t29366 c29366.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29366 : StrictCut c29366 := physical c29366 f29366 t29366 check29366
theorem check29384 : FifthStrict.CornerKernel.rawCheck f29384 t29384 c29384.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29384 : StrictCut c29384 := physical c29384 f29384 t29384 check29384
theorem check29397 : FifthStrict.CornerKernel.rawCheck f29397 t29397 c29397.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29397 : StrictCut c29397 := physical c29397 f29397 t29397 check29397
theorem check29454 : FifthStrict.CornerKernel.rawCheck f29454 t29454 c29454.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29454 : StrictCut c29454 := physical c29454 f29454 t29454 check29454
theorem check29480 : FifthStrict.CornerKernel.rawCheck f29480 t29480 c29480.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29480 : StrictCut c29480 := physical c29480 f29480 t29480 check29480
theorem check29750 : FifthStrict.CornerKernel.rawCheck f29750 t29750 c29750.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29750 : StrictCut c29750 := physical c29750 f29750 t29750 check29750
theorem check29780 : FifthStrict.CornerKernel.rawCheck f29780 t29780 c29780.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29780 : StrictCut c29780 := physical c29780 f29780 t29780 check29780
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29356
  · exact area29366
  · exact area29384
  · exact area29397
  · exact area29454
  · exact area29480
  · exact area29750
  · exact area29780
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0291

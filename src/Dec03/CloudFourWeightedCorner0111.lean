import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0111
def c19337 : Cut := ⟨19337,[(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]⟩
def f19337 : AnnotatedLeaf := [⟨⟨10167951268259891,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8788950934477490,[0, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨28233310223347550,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24867381611843003,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t19337 : CornerProof.Search := (.branch (0,1) .done .done)
def c19363 : Cut := ⟨19363,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f19363 : AnnotatedLeaf := [⟨⟨16550735620173194,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13782634642410096,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24138257742445999,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨17585966032898646,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 8 true) .terminal .terminal))⟩]
def t19363 : CornerProof.Search := (.branch (0,0) .done .done)
def c19389 : Cut := ⟨19389,[(9432317002704587,14148475504056880),(311266461089251372,332489174345336692),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-10878787173485114),(9053953104056561,16614929785146546),(-4079545190056918,-2719696793371279),(0,2152720621883097)]⟩
def f19389 : AnnotatedLeaf := [⟨⟨10587904274651367,[2, 7, 10, 1, 11, 4, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18037333558935794,[4, 0, 9, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10974200063928414,[5, 0, 2, 10, 1, 11, 8]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32458156140412360,[5, 0, 2, 7, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t19389 : CornerProof.Search := (.branch (1,3) .done .done)
def c19443 : Cut := ⟨19443,[(56593902016227524,61310060517579817),(311266461089251372,321877817717294032),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-5381801554707744,-4305441243766195),(2719696793371278,8159090380113834),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f19443 : AnnotatedLeaf := [⟨⟨3900776968477043,[0, 2, 10, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19947190583282042,[2, 1, 3, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20786635325699118,[2, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27422991160469730,[0, 9, 2, 10, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩]
def t19443 : CornerProof.Search := (.branch (0,3) .done .done)
def c19505 : Cut := ⟨19505,[(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,0)]⟩
def f19505 : AnnotatedLeaf := [⟨⟨44089750648548074,[0, 7, 12, 1, 5, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨107691443383970,[7, 12, 3, 5, 10, 0]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨27450376405488072,[0, 11, 7, 12, 1, 5, 10]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨409775540507819,[0, 7, 8, 3, 4, 10]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩]
def t19505 : CornerProof.Search := (.branch (1,0) .done .done)
def c19548 : Cut := ⟨19548,[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13992684042240132,-12916323731298583),(-17678029156913310,-16318180760227671),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-7212772769420506,-4305441243766195)]⟩
def f19548 : AnnotatedLeaf := [⟨⟨11451765598441465,[2, 10, 1, 11, 8, 0, 4, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22204433823846507,[2, 10, 1, 0, 4, 6]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10648764705624457,[0, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨27752629910015505,[0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t19548 : CornerProof.Search := (.branch (1,1) .done .done)
def c19560 : Cut := ⟨19560,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-17678029156913310,-17338067057741901),(-7534522176590841,-6996342021120067),(-17338067057741901,-16998104958570491),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-390060006318290)]⟩
def f19560 : AnnotatedLeaf := [⟨⟨35152789173307582,[4, 0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5699269011409967,[4, 0, 9, 6, 2, 1, 11, 3, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4054965588125842,[4, 0, 9, 6, 2, 1, 11, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨27150570265084543,[4, 0, 9, 6, 2, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t19560 : CornerProof.Search := (.branch (2,3) .done .done)
def c19630 : Cut := ⟨19630,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-4305441243766195,-1076360310941549)]⟩
def f19630 : AnnotatedLeaf := [⟨⟨11872111111431410,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2891966321697667,[6, 2, 7, 1, 11, 8, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨50946976426231688,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6346540178567170,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t19630 : CornerProof.Search := (.branch (1,3) .done .done)
def cuts : List Cut := [c19337,c19363,c19389,c19443,c19505,c19548,c19560,c19630]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19337,t19337,c19337.box),(f19363,t19363,c19363.box),(f19389,t19389,c19389.box),(f19443,t19443,c19443.box),(f19505,t19505,c19505.box),(f19548,t19548,c19548.box),(f19560,t19560,c19560.box),(f19630,t19630,c19630.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19337 : FifthStrict.CornerKernel.rawCheck f19337 t19337 c19337.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19337 : StrictCut c19337 := physical c19337 f19337 t19337 check19337
theorem check19363 : FifthStrict.CornerKernel.rawCheck f19363 t19363 c19363.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19363 : StrictCut c19363 := physical c19363 f19363 t19363 check19363
theorem check19389 : FifthStrict.CornerKernel.rawCheck f19389 t19389 c19389.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19389 : StrictCut c19389 := physical c19389 f19389 t19389 check19389
theorem check19443 : FifthStrict.CornerKernel.rawCheck f19443 t19443 c19443.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19443 : StrictCut c19443 := physical c19443 f19443 t19443 check19443
theorem check19505 : FifthStrict.CornerKernel.rawCheck f19505 t19505 c19505.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19505 : StrictCut c19505 := physical c19505 f19505 t19505 check19505
theorem check19548 : FifthStrict.CornerKernel.rawCheck f19548 t19548 c19548.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19548 : StrictCut c19548 := physical c19548 f19548 t19548 check19548
theorem check19560 : FifthStrict.CornerKernel.rawCheck f19560 t19560 c19560.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19560 : StrictCut c19560 := physical c19560 f19560 t19560 check19560
theorem check19630 : FifthStrict.CornerKernel.rawCheck f19630 t19630 c19630.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19630 : StrictCut c19630 := physical c19630 f19630 t19630 check19630
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19337
  · exact area19363
  · exact area19389
  · exact area19443
  · exact area19505
  · exact area19548
  · exact area19560
  · exact area19630
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0111

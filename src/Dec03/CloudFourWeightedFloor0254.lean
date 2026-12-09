import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0254
def c10121 : Cut := ⟨10121,[(14148475504056880,16506554754733027),(141484755040568805,148558992792597245),(0,7074237752028440),(0,5439393586742556),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f10121 : AnnotatedLeaf := [⟨⟨17374476345878981,[0, 8, 3, 1, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨13743492380867941,[0, 8, 3, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨40939625311181013,[9, 2, 10, 1, 6, 4, 12]⟩,(.rotate 6 .terminal)⟩]
def t10121 : CornerProof.Search := .done
def c10126 : Cut := ⟨10126,[(14148475504056880,16506554754733027),(141484755040568805,148558992792597245),(0,7074237752028440),(0,5439393586742556),(2152720621883097,3229080932824645),(-2719696793371279,0),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]⟩
def f10126 : AnnotatedLeaf := [⟨⟨33454673931429467,[0, 8, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30194261059680437,[0, 9, 2, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8408659046818030,[0, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩]
def t10126 : CornerProof.Search := .done
def c10131 : Cut := ⟨10131,[(14148475504056880,16506554754733027),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f10131 : AnnotatedLeaf := [⟨⟨38822375511131025,[0, 9, 2, 3, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨25656494845350194,[0, 9, 8, 10, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨7578723681446715,[0, 9, 8, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t10131 : CornerProof.Search := .done
def c10185 : Cut := ⟨10185,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-2719696793371279,0),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]⟩
def f10185 : AnnotatedLeaf := [⟨⟨27151801657309057,[0, 6, 2, 1, 11, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11575572002156078,[0, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨33330220378462800,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t10185 : CornerProof.Search := .done
def c10199 : Cut := ⟨10199,[(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f10199 : AnnotatedLeaf := [⟨⟨21709328019057615,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨37410904869756943,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12937361149113376,[2, 10, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t10199 : CornerProof.Search := .done
def c10234 : Cut := ⟨10234,[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(2719696793371278,3059658892542687),(-2152720621883098,-1076360310941549)]⟩
def f10234 : AnnotatedLeaf := [⟨⟨14572710204296551,[0, 9, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨42886248459921491,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14598635373709893,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t10234 : CornerProof.Search := .done
def c10251 : Cut := ⟨10251,[(66026219018932111,70742377520284405),(318340698841279812,321877817717294032),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]⟩
def f10251 : AnnotatedLeaf := [⟨⟨6669392433560795,[0, 9, 2, 7, 10, 1, 3, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1350748062990604,[0, 6, 2, 7, 10, 11, 1, 3, 5, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 1 5 true (.side 11 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨64037453541376536,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t10251 : CornerProof.Search := .done
def c10253 : Cut := ⟨10253,[(66026219018932111,70742377520284405),(318340698841279812,321877817717294032),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]⟩
def f10253 : AnnotatedLeaf := [⟨⟨24987869306139223,[0, 6, 7, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨37334431551709682,[0, 9, 6, 2, 1, 5]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9735293180079030,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t10253 : CornerProof.Search := .done
def c10257 : Cut := ⟨10257,[(66026219018932111,70742377520284405),(318340698841279812,321877817717294032),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]⟩
def f10257 : AnnotatedLeaf := [⟨⟨5617732312933944,[0, 9, 6, 7, 8, 1, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4921648532595374,[0, 9, 2, 10, 3, 5]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨61518213192398617,[0, 9, 6, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t10257 : CornerProof.Search := .done
def c10261 : Cut := ⟨10261,[(66026219018932111,70742377520284405),(318340698841279812,321877817717294032),(0,7074237752028440),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]⟩
def f10261 : AnnotatedLeaf := [⟨⟨2948052932317859,[0, 9, 2, 8, 3, 5]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4441928203206341,[0, 9, 6, 2, 3, 5]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨64667612902403735,[0, 9, 6, 7, 3, 5, 12]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩]
def t10261 : CornerProof.Search := .done
def c10263 : Cut := ⟨10263,[(66026219018932111,70742377520284405),(318340698841279812,321877817717294032),(0,7074237752028440),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f10263 : AnnotatedLeaf := [⟨⟨3547612391960434,[0, 9, 2, 10, 3, 5]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨867227843995646,[0, 9, 6, 7, 8, 3, 5]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨67642753801971855,[0, 9, 6, 7, 3, 5, 12]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩]
def t10263 : CornerProof.Search := .done
def c10276 : Cut := ⟨10276,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f10276 : AnnotatedLeaf := [⟨⟨6685504871875646,[2, 7, 10, 1, 11, 4, 0, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨10842678680767143,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨54529410485285146,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t10276 : CornerProof.Search := .done
def c10297 : Cut := ⟨10297,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-9003231763613263),(-1359848396685640,0),(-4300656619522076,-2152720621883098)]⟩
def f10297 : AnnotatedLeaf := [⟨⟨4959388846547316,[0, 6, 2, 10, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨31966572957242069,[6, 2, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨35131632234138550,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t10297 : CornerProof.Search := .done
def c10352 : Cut := ⟨10352,[(73100456770960552,75458536021636699),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-8610882487532389,-8341792409797002),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-6458161865649292,-4305441243766195)]⟩
def f10352 : AnnotatedLeaf := [⟨⟨10329212478611527,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12480200763876358,[4, 0, 9, 6, 2, 1, 11, 8]⟩,(.rotate 4 .terminal)⟩,⟨⟨49248180795440049,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t10352 : CornerProof.Search := .done
def c10354 : Cut := ⟨10354,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f10354 : AnnotatedLeaf := [⟨⟨3613700590793072,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19120812169399307,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨49323081277735556,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t10354 : CornerProof.Search := .done
def c10360 : Cut := ⟨10360,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f10360 : AnnotatedLeaf := [⟨⟨10329212478611527,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12480200763876358,[4, 0, 9, 6, 2, 1, 11, 8]⟩,(.rotate 4 .terminal)⟩,⟨⟨49248180795440049,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t10360 : CornerProof.Search := .done
def c10363 : Cut := ⟨10363,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f10363 : AnnotatedLeaf := [⟨⟨39760986955665187,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10221157864953606,[0, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨22075449217309141,[6, 2, 7, 10, 1, 11, 3, 5, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t10363 : CornerProof.Search := .done
def c10366 : Cut := ⟨10366,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f10366 : AnnotatedLeaf := [⟨⟨10329212478611527,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12480200763876358,[4, 0, 9, 6, 2, 1, 11, 8]⟩,(.rotate 4 .terminal)⟩,⟨⟨49248180795440049,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t10366 : CornerProof.Search := .done
def cuts : List Cut := [c10121,c10126,c10131,c10185,c10199,c10234,c10251,c10253,c10257,c10261,c10263,c10276,c10297,c10352,c10354,c10360,c10363,c10366]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10121,t10121,c10121.box),(f10126,t10126,c10126.box),(f10131,t10131,c10131.box),(f10185,t10185,c10185.box),(f10199,t10199,c10199.box),(f10234,t10234,c10234.box),(f10251,t10251,c10251.box),(f10253,t10253,c10253.box),(f10257,t10257,c10257.box),(f10261,t10261,c10261.box),(f10263,t10263,c10263.box),(f10276,t10276,c10276.box),(f10297,t10297,c10297.box),(f10352,t10352,c10352.box),(f10354,t10354,c10354.box),(f10360,t10360,c10360.box),(f10363,t10363,c10363.box),(f10366,t10366,c10366.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10121 : FifthStrict.CornerKernel.rawCheck f10121 t10121 c10121.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10121 : StrictCut c10121 := physical c10121 f10121 t10121 check10121
theorem check10126 : FifthStrict.CornerKernel.rawCheck f10126 t10126 c10126.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10126 : StrictCut c10126 := physical c10126 f10126 t10126 check10126
theorem check10131 : FifthStrict.CornerKernel.rawCheck f10131 t10131 c10131.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10131 : StrictCut c10131 := physical c10131 f10131 t10131 check10131
theorem check10185 : FifthStrict.CornerKernel.rawCheck f10185 t10185 c10185.box = true := check_of_batch batchCheckOK 3 rfl
theorem area10185 : StrictCut c10185 := physical c10185 f10185 t10185 check10185
theorem check10199 : FifthStrict.CornerKernel.rawCheck f10199 t10199 c10199.box = true := check_of_batch batchCheckOK 4 rfl
theorem area10199 : StrictCut c10199 := physical c10199 f10199 t10199 check10199
theorem check10234 : FifthStrict.CornerKernel.rawCheck f10234 t10234 c10234.box = true := check_of_batch batchCheckOK 5 rfl
theorem area10234 : StrictCut c10234 := physical c10234 f10234 t10234 check10234
theorem check10251 : FifthStrict.CornerKernel.rawCheck f10251 t10251 c10251.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10251 : StrictCut c10251 := physical c10251 f10251 t10251 check10251
theorem check10253 : FifthStrict.CornerKernel.rawCheck f10253 t10253 c10253.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10253 : StrictCut c10253 := physical c10253 f10253 t10253 check10253
theorem check10257 : FifthStrict.CornerKernel.rawCheck f10257 t10257 c10257.box = true := check_of_batch batchCheckOK 8 rfl
theorem area10257 : StrictCut c10257 := physical c10257 f10257 t10257 check10257
theorem check10261 : FifthStrict.CornerKernel.rawCheck f10261 t10261 c10261.box = true := check_of_batch batchCheckOK 9 rfl
theorem area10261 : StrictCut c10261 := physical c10261 f10261 t10261 check10261
theorem check10263 : FifthStrict.CornerKernel.rawCheck f10263 t10263 c10263.box = true := check_of_batch batchCheckOK 10 rfl
theorem area10263 : StrictCut c10263 := physical c10263 f10263 t10263 check10263
theorem check10276 : FifthStrict.CornerKernel.rawCheck f10276 t10276 c10276.box = true := check_of_batch batchCheckOK 11 rfl
theorem area10276 : StrictCut c10276 := physical c10276 f10276 t10276 check10276
theorem check10297 : FifthStrict.CornerKernel.rawCheck f10297 t10297 c10297.box = true := check_of_batch batchCheckOK 12 rfl
theorem area10297 : StrictCut c10297 := physical c10297 f10297 t10297 check10297
theorem check10352 : FifthStrict.CornerKernel.rawCheck f10352 t10352 c10352.box = true := check_of_batch batchCheckOK 13 rfl
theorem area10352 : StrictCut c10352 := physical c10352 f10352 t10352 check10352
theorem check10354 : FifthStrict.CornerKernel.rawCheck f10354 t10354 c10354.box = true := check_of_batch batchCheckOK 14 rfl
theorem area10354 : StrictCut c10354 := physical c10354 f10354 t10354 check10354
theorem check10360 : FifthStrict.CornerKernel.rawCheck f10360 t10360 c10360.box = true := check_of_batch batchCheckOK 15 rfl
theorem area10360 : StrictCut c10360 := physical c10360 f10360 t10360 check10360
theorem check10363 : FifthStrict.CornerKernel.rawCheck f10363 t10363 c10363.box = true := check_of_batch batchCheckOK 16 rfl
theorem area10363 : StrictCut c10363 := physical c10363 f10363 t10363 check10363
theorem check10366 : FifthStrict.CornerKernel.rawCheck f10366 t10366 c10366.box = true := check_of_batch batchCheckOK 17 rfl
theorem area10366 : StrictCut c10366 := physical c10366 f10366 t10366 check10366
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10121
  · exact area10126
  · exact area10131
  · exact area10185
  · exact area10199
  · exact area10234
  · exact area10251
  · exact area10253
  · exact area10257
  · exact area10261
  · exact area10263
  · exact area10276
  · exact area10297
  · exact area10352
  · exact area10354
  · exact area10360
  · exact area10363
  · exact area10366
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0254

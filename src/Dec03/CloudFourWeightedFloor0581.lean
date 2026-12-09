import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0581
def c33308 : Cut := ⟨33308,[(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(3537118876014220,7074237752028440),(12238635570170752,16318180760227669),(5381801554707742,5919981710178516),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]⟩
def f33308 : AnnotatedLeaf := [⟨⟨31977217673435125,[7, 10, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21980535364807411,[0, 9, 7, 10, 1, 4, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7221274621546983,[2, 10, 1, 11, 5, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10878566378138414,[2, 10, 1, 5, 4, 12, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩]
def t33308 : CornerProof.Search := .done
def c33312 : Cut := ⟨33312,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-7276162555471611,-2093174387897974),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f33312 : AnnotatedLeaf := [⟨⟨20652417639070883,[0, 6, 2, 12, 1, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20143838311393904,[0, 6, 2, 1, 8, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5792554910974102,[0, 6, 2, 7, 1, 9, 4, 10]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨25468783176489045,[2, 7, 1, 5, 0, 6]⟩,(.rotate 3 .terminal)⟩]
def t33312 : CornerProof.Search := .done
def c33317 : Cut := ⟨33317,[(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]⟩
def f33317 : AnnotatedLeaf := [⟨⟨18367329561802868,[11, 0, 2, 7, 1, 9, 5, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10599981364772791,[2, 7, 1, 10, 11, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨22327718985253568,[2, 1, 8, 10, 11, 0, 6]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨20762564126098707,[2, 1, 9, 4, 11, 0, 6]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩]
def t33317 : CornerProof.Search := .done
def c33328 : Cut := ⟨33328,[(57772941641565597,58951981266903670),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(-5439393586742557,0),(-6458161865649292,-5919981710178518),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f33328 : AnnotatedLeaf := [⟨⟨11684478901351800,[0, 6, 2, 12, 1, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19228423249337501,[0, 6, 2, 1, 8, 5, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24508814904083545,[2, 7, 1, 4, 10, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16635876983155088,[0, 6, 2, 7, 12, 1, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t33328 : CornerProof.Search := .done
def c33332 : Cut := ⟨33332,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(217532810874874538,219301370312881648),(-16318180760227671,-13598483966856393),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f33332 : AnnotatedLeaf := [⟨⟨10290107687018272,[2, 7, 12, 1, 8, 4, 11, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20827365715827233,[2, 7, 12, 1, 3, 4, 11, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15531612745846199,[2, 12, 1, 8, 4, 11, 0, 6]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25408507889236230,[2, 7, 12, 1, 5, 11, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t33332 : CornerProof.Search := .done
def c33337 : Cut := ⟨33337,[(61310060517579817,63668139768255964),(328952055469322472,339563412097365133),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8609892416190308,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,0)]⟩
def f33337 : AnnotatedLeaf := [⟨⟨29989274888742347,[2, 3, 11, 5, 0, 9]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨25645349625211609,[0, 9, 6, 2, 7, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨10106270111816932,[0, 6, 2, 3, 11, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6316699412157047,[0, 2, 7, 3, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t33337 : CornerProof.Search := .done
def c33344 : Cut := ⟨33344,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(530880721194732,10878787173485113),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f33344 : AnnotatedLeaf := [⟨⟨23544627706640598,[0, 2, 12, 1, 8, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24650426644328982,[2, 1, 8, 5, 10, 0]⟩,.terminal⟩,⟨⟨9223085328911184,[0, 6, 2, 12, 1, 5, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14639454358047170,[2, 1, 4, 5, 11]⟩,.terminal⟩]
def t33344 : CornerProof.Search := .done
def c33347 : Cut := ⟨33347,[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-16318180760227671,-5439393586742557),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]⟩
def f33347 : AnnotatedLeaf := [⟨⟨28380514420188907,[9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6294791663467402,[9, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8932945057006411,[9, 2, 7, 1, 8, 4, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28449342897265213,[9, 6, 2, 7, 1, 4, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t33347 : CornerProof.Search := .done
def c33355 : Cut := ⟨33355,[(66026219018932111,70742377520284405),(313035020527258482,314803579965265592),(7074237752028440,8842797190035550),(16998104958570488,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873)]⟩
def f33355 : AnnotatedLeaf := [⟨⟨15075655493319471,[0, 9, 2, 8, 3, 5]⟩,.terminal⟩,⟨⟨8244834953851297,[0, 9, 7, 8, 3, 11, 5, 4]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10435510111954021,[7, 10, 3, 5, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨38301593478803145,[0, 9, 6, 7, 10, 3, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33355 : CornerProof.Search := .done
def c33368 : Cut := ⟨33368,[(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-24477271140341506,-23117422743655867),(-12228990120776821,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-9104706870417175),(-6119317785085377,-5439393586742557),(-5381801554707744,-4305441243766195)]⟩
def f33368 : AnnotatedLeaf := [⟨⟨27992337134687640,[4, 6, 2, 7, 10, 1, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10769002240821559,[4, 6, 2, 1, 8, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3939894150075696,[4, 6, 2, 7, 10, 1, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29356360512343040,[4, 9, 2, 7, 1, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t33368 : CornerProof.Search := .done
def c33369 : Cut := ⟨33369,[(70742377520284405,75458536021636699),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-5439393586742557),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]⟩
def f33369 : AnnotatedLeaf := [⟨⟨7439191925233700,[11, 0, 6, 2, 7, 1, 3, 10]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16759756541963525,[11, 0, 2, 7, 1, 8, 5, 10]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) .terminal)⟩,⟨⟨27294709952742372,[11, 6, 2, 7, 12, 1, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20563935617988337,[11, 0, 6, 2, 1, 5, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t33369 : CornerProof.Search := .done
def c33373 : Cut := ⟨33373,[(70742377520284405,75458536021636699),(343100530973379353,353711887601422013),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744)]⟩
def f33373 : AnnotatedLeaf := [⟨⟨16615607342703284,[4, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨28484096418984894,[4, 9, 6, 2, 1, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16839548870203079,[9, 6, 2, 7, 1, 5, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨10118341406036678,[9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t33373 : CornerProof.Search := .done
def c33375 : Cut := ⟨33375,[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-11676814939392000,-10763603109415486),(-19037877553598949,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195)]⟩
def f33375 : AnnotatedLeaf := [⟨⟨8809895041856415,[9, 6, 2, 7, 10, 1, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13419805056763550,[9, 6, 2, 7, 1, 5, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6397824943684790,[9, 6, 2, 1, 8, 5, 0]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨43430068995623178,[9, 6, 2, 7, 1, 8, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t33375 : CornerProof.Search := .done
def c33376 : Cut := ⟨33376,[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-11127620780672529,-10763603109415486),(-18689532769333125,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195)]⟩
def f33376 : AnnotatedLeaf := [⟨⟨8809895041856415,[9, 6, 2, 7, 10, 1, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13419805056763550,[9, 6, 2, 7, 1, 5, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6397824943684790,[9, 6, 2, 1, 8, 5, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨43430068995623178,[9, 6, 2, 7, 1, 8, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t33376 : CornerProof.Search := .done
def c33379 : Cut := ⟨33379,[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-13598483966856393),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f33379 : AnnotatedLeaf := [⟨⟨758528242813491,[4, 0, 6, 7, 10, 1]⟩,(.rotate 1 .terminal)⟩,⟨⟨30264066998019868,[4, 0, 6, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9556664350014046,[2, 10, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31478334447080529,[4, 0, 2, 10, 1, 11, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t33379 : CornerProof.Search := .done
def c33380 : Cut := ⟨33380,[(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-13598483966856393),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f33380 : AnnotatedLeaf := [⟨⟨12553674925601803,[2, 1, 11, 8, 4, 0]⟩,.terminal⟩,⟨⟨9626875602693064,[4, 5, 2, 1, 11, 8]⟩,(.rotate 2 .terminal)⟩,⟨⟨19728895521232568,[6, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30148147988400500,[4, 9, 6, 7, 10, 1, 8]⟩,(.rotate 1 .terminal)⟩]
def t33380 : CornerProof.Search := .done
def c33381 : Cut := ⟨33381,[(56593902016227524,58951981266903670),(374934600857507334,389083076361564214),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f33381 : AnnotatedLeaf := [⟨⟨9255676753298671,[0, 5, 2, 1, 11, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2927339973963604,[9, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28056713749489095,[0, 5, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨31817863561176564,[9, 6, 7, 1, 8, 4, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t33381 : CornerProof.Search := .done
def c33384 : Cut := ⟨33384,[(56593902016227524,58951981266903670),(374934600857507334,389083076361564214),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f33384 : AnnotatedLeaf := [⟨⟨25917706310352055,[0, 5, 2, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4367269321214446,[0, 6, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨17307504919808715,[0, 9, 2, 7, 1, 8, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24465113486552718,[0, 9, 6, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t33384 : CornerProof.Search := .done
def cuts : List Cut := [c33308,c33312,c33317,c33328,c33332,c33337,c33344,c33347,c33355,c33368,c33369,c33373,c33375,c33376,c33379,c33380,c33381,c33384]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33308,t33308,c33308.box),(f33312,t33312,c33312.box),(f33317,t33317,c33317.box),(f33328,t33328,c33328.box),(f33332,t33332,c33332.box),(f33337,t33337,c33337.box),(f33344,t33344,c33344.box),(f33347,t33347,c33347.box),(f33355,t33355,c33355.box),(f33368,t33368,c33368.box),(f33369,t33369,c33369.box),(f33373,t33373,c33373.box),(f33375,t33375,c33375.box),(f33376,t33376,c33376.box),(f33379,t33379,c33379.box),(f33380,t33380,c33380.box),(f33381,t33381,c33381.box),(f33384,t33384,c33384.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33308 : FifthStrict.CornerKernel.rawCheck f33308 t33308 c33308.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33308 : StrictCut c33308 := physical c33308 f33308 t33308 check33308
theorem check33312 : FifthStrict.CornerKernel.rawCheck f33312 t33312 c33312.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33312 : StrictCut c33312 := physical c33312 f33312 t33312 check33312
theorem check33317 : FifthStrict.CornerKernel.rawCheck f33317 t33317 c33317.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33317 : StrictCut c33317 := physical c33317 f33317 t33317 check33317
theorem check33328 : FifthStrict.CornerKernel.rawCheck f33328 t33328 c33328.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33328 : StrictCut c33328 := physical c33328 f33328 t33328 check33328
theorem check33332 : FifthStrict.CornerKernel.rawCheck f33332 t33332 c33332.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33332 : StrictCut c33332 := physical c33332 f33332 t33332 check33332
theorem check33337 : FifthStrict.CornerKernel.rawCheck f33337 t33337 c33337.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33337 : StrictCut c33337 := physical c33337 f33337 t33337 check33337
theorem check33344 : FifthStrict.CornerKernel.rawCheck f33344 t33344 c33344.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33344 : StrictCut c33344 := physical c33344 f33344 t33344 check33344
theorem check33347 : FifthStrict.CornerKernel.rawCheck f33347 t33347 c33347.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33347 : StrictCut c33347 := physical c33347 f33347 t33347 check33347
theorem check33355 : FifthStrict.CornerKernel.rawCheck f33355 t33355 c33355.box = true := check_of_batch batchCheckOK 8 rfl
theorem area33355 : StrictCut c33355 := physical c33355 f33355 t33355 check33355
theorem check33368 : FifthStrict.CornerKernel.rawCheck f33368 t33368 c33368.box = true := check_of_batch batchCheckOK 9 rfl
theorem area33368 : StrictCut c33368 := physical c33368 f33368 t33368 check33368
theorem check33369 : FifthStrict.CornerKernel.rawCheck f33369 t33369 c33369.box = true := check_of_batch batchCheckOK 10 rfl
theorem area33369 : StrictCut c33369 := physical c33369 f33369 t33369 check33369
theorem check33373 : FifthStrict.CornerKernel.rawCheck f33373 t33373 c33373.box = true := check_of_batch batchCheckOK 11 rfl
theorem area33373 : StrictCut c33373 := physical c33373 f33373 t33373 check33373
theorem check33375 : FifthStrict.CornerKernel.rawCheck f33375 t33375 c33375.box = true := check_of_batch batchCheckOK 12 rfl
theorem area33375 : StrictCut c33375 := physical c33375 f33375 t33375 check33375
theorem check33376 : FifthStrict.CornerKernel.rawCheck f33376 t33376 c33376.box = true := check_of_batch batchCheckOK 13 rfl
theorem area33376 : StrictCut c33376 := physical c33376 f33376 t33376 check33376
theorem check33379 : FifthStrict.CornerKernel.rawCheck f33379 t33379 c33379.box = true := check_of_batch batchCheckOK 14 rfl
theorem area33379 : StrictCut c33379 := physical c33379 f33379 t33379 check33379
theorem check33380 : FifthStrict.CornerKernel.rawCheck f33380 t33380 c33380.box = true := check_of_batch batchCheckOK 15 rfl
theorem area33380 : StrictCut c33380 := physical c33380 f33380 t33380 check33380
theorem check33381 : FifthStrict.CornerKernel.rawCheck f33381 t33381 c33381.box = true := check_of_batch batchCheckOK 16 rfl
theorem area33381 : StrictCut c33381 := physical c33381 f33381 t33381 check33381
theorem check33384 : FifthStrict.CornerKernel.rawCheck f33384 t33384 c33384.box = true := check_of_batch batchCheckOK 17 rfl
theorem area33384 : StrictCut c33384 := physical c33384 f33384 t33384 check33384
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33308
  · exact area33312
  · exact area33317
  · exact area33328
  · exact area33332
  · exact area33337
  · exact area33344
  · exact area33347
  · exact area33355
  · exact area33368
  · exact area33369
  · exact area33373
  · exact area33375
  · exact area33376
  · exact area33379
  · exact area33380
  · exact area33381
  · exact area33384
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0581

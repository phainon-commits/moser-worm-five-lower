import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0379
def c33354 : Cut := ⟨33354,[(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f33354 : AnnotatedLeaf := [⟨⟨25472675032611817,[0, 9, 2, 7, 10, 11, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨32569235187865397,[0, 9, 6, 2, 7, 10, 3, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨14015683817450721,[0, 9, 6, 2, 7, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t33354 : CornerProof.Search := .done
def c33361 : Cut := ⟨33361,[(66026219018932111,70742377520284405),(336026293221350912,337794852659358022),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f33361 : AnnotatedLeaf := [⟨⟨25472675032611817,[0, 9, 2, 7, 10, 11, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨32569235187865397,[0, 9, 6, 2, 7, 10, 3, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨14015683817450721,[0, 9, 6, 2, 7, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t33361 : CornerProof.Search := .done
def c33371 : Cut := ⟨33371,[(70742377520284405,75458536021636699),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f33371 : AnnotatedLeaf := [⟨⟨17406680541979194,[0, 9, 6, 2, 7, 10, 11, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15537549282788607,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨39113364213160133,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩]
def t33371 : CornerProof.Search := .done
def c33386 : Cut := ⟨33386,[(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-10878787173485114,-8159090380113836),(-8610882487532389,-5382963123123634),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f33386 : AnnotatedLeaf := [⟨⟨30719722833630735,[9, 2, 1, 8, 5, 12]⟩,.terminal⟩,⟨⟨647279243954275,[12, 9, 2, 1, 8]⟩,.terminal⟩,⟨⟨40690591960342925,[9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t33386 : CornerProof.Search := .done
def c33390 : Cut := ⟨33390,[(58951981266903670,61310060517579817),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f33390 : AnnotatedLeaf := [⟨⟨50802211761950151,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4292530612584824,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨16962851663392960,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩]
def t33390 : CornerProof.Search := .done
def c33391 : Cut := ⟨33391,[(58951981266903670,61310060517579817),(339563412097365133,353711887601422013),(3537118876014220,5305678314021330),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f33391 : AnnotatedLeaf := [⟨⟨9482625450887825,[0, 9, 6, 2, 7, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨43610971847687434,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18963996739352675,[0, 9, 6, 2, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33391 : CornerProof.Search := .done
def c33402 : Cut := ⟨33402,[(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]⟩
def f33402 : AnnotatedLeaf := [⟨⟨16358642772963272,[0, 9, 6, 2, 7, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29067726498617254,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨26631224766347409,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33402 : CornerProof.Search := .done
def c33405 : Cut := ⟨33405,[(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f33405 : AnnotatedLeaf := [⟨⟨8489561638466520,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨35491256518755468,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨28076775880705947,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33405 : CornerProof.Search := .done
def c33406 : Cut := ⟨33406,[(61310060517579817,63668139768255964),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-12916323731298583,-8711904352069801),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f33406 : AnnotatedLeaf := [⟨⟨19086332754767346,[0, 9, 6, 2, 10, 1, 8, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12407581625008093,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨40563679658152495,[0, 9, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t33406 : CornerProof.Search := .done
def c33410 : Cut := ⟨33410,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f33410 : AnnotatedLeaf := [⟨⟨25271141950434795,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9462363503982968,[0, 9, 2, 7, 10, 1, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨37324088583510171,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33410 : CornerProof.Search := .done
def c33418 : Cut := ⟨33418,[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f33418 : AnnotatedLeaf := [⟨⟨12536467067759595,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8307290504888410,[0, 9, 2, 7, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨51213836465279929,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33418 : CornerProof.Search := .done
def c33421 : Cut := ⟨33421,[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f33421 : AnnotatedLeaf := [⟨⟨19395596958791511,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18864395797476093,[4, 0, 9, 6, 2, 1, 11, 8]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨33797601281660331,[4, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t33421 : CornerProof.Search := .done
def c33422 : Cut := ⟨33422,[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(-9687242798473938,-8610882487532389),(-10878787173485114,-5439393586742557),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f33422 : AnnotatedLeaf := [⟨⟨54177055407680735,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3329888498077390,[0, 9, 6, 2, 7, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨14550650132169809,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩]
def t33422 : CornerProof.Search := .done
def c33429 : Cut := ⟨33429,[(63668139768255964,66026219018932111),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-10763603109415486,-9687242798473938),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f33429 : AnnotatedLeaf := [⟨⟨25700793548366002,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨40650007074360543,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5706793415201389,[2, 10, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t33429 : CornerProof.Search := .done
def c33431 : Cut := ⟨33431,[(63668139768255964,66026219018932111),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(-6799241983428197,-2719696793371279),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]⟩
def f33431 : AnnotatedLeaf := [⟨⟨9773465618463028,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨37395764597854163,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24888363821610743,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩]
def t33431 : CornerProof.Search := .done
def c33434 : Cut := ⟨33434,[(63668139768255964,66026219018932111),(346637649849393573,350174768725407793),(5305678314021330,7074237752028440),(-17678029156913310,-16318180760227671),(-12916323731298583,-11839963420357035),(-14958332363542032,-10878787173485114),(-12916323731298583,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]⟩
def f33434 : AnnotatedLeaf := [⟨⟨37006148106027176,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12726912058746574,[0, 9, 2, 7, 10, 1, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22324533873154184,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t33434 : CornerProof.Search := .done
def c33438 : Cut := ⟨33438,[(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-12809786578513507,-11839963420357035),(-16318180760227671,-10878787173485114),(-12916323731298583,-10763603109415486),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]⟩
def f33438 : AnnotatedLeaf := [⟨⟨19071266664775520,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨34650610577085225,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18335716796067189,[0, 9, 6, 2, 10, 1, 5]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t33438 : CornerProof.Search := .done
def c33443 : Cut := ⟨33443,[(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-12916323731298583,-11839963420357035),(-10878787173485114,-5439393586742557),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f33443 : AnnotatedLeaf := [⟨⟨16918525235166271,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7936186778134749,[2, 1, 11, 8, 4, 12, 0, 9, 6]⟩,(.cut 3 8 true (.side 4 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨47202882024626914,[0, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33443 : CornerProof.Search := .done
def cuts : List Cut := [c33354,c33361,c33371,c33386,c33390,c33391,c33402,c33405,c33406,c33410,c33418,c33421,c33422,c33429,c33431,c33434,c33438,c33443]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33354,t33354,c33354.box),(f33361,t33361,c33361.box),(f33371,t33371,c33371.box),(f33386,t33386,c33386.box),(f33390,t33390,c33390.box),(f33391,t33391,c33391.box),(f33402,t33402,c33402.box),(f33405,t33405,c33405.box),(f33406,t33406,c33406.box),(f33410,t33410,c33410.box),(f33418,t33418,c33418.box),(f33421,t33421,c33421.box),(f33422,t33422,c33422.box),(f33429,t33429,c33429.box),(f33431,t33431,c33431.box),(f33434,t33434,c33434.box),(f33438,t33438,c33438.box),(f33443,t33443,c33443.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33354 : FifthStrict.CornerKernel.rawCheck f33354 t33354 c33354.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33354 : StrictCut c33354 := physical c33354 f33354 t33354 check33354
theorem check33361 : FifthStrict.CornerKernel.rawCheck f33361 t33361 c33361.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33361 : StrictCut c33361 := physical c33361 f33361 t33361 check33361
theorem check33371 : FifthStrict.CornerKernel.rawCheck f33371 t33371 c33371.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33371 : StrictCut c33371 := physical c33371 f33371 t33371 check33371
theorem check33386 : FifthStrict.CornerKernel.rawCheck f33386 t33386 c33386.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33386 : StrictCut c33386 := physical c33386 f33386 t33386 check33386
theorem check33390 : FifthStrict.CornerKernel.rawCheck f33390 t33390 c33390.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33390 : StrictCut c33390 := physical c33390 f33390 t33390 check33390
theorem check33391 : FifthStrict.CornerKernel.rawCheck f33391 t33391 c33391.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33391 : StrictCut c33391 := physical c33391 f33391 t33391 check33391
theorem check33402 : FifthStrict.CornerKernel.rawCheck f33402 t33402 c33402.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33402 : StrictCut c33402 := physical c33402 f33402 t33402 check33402
theorem check33405 : FifthStrict.CornerKernel.rawCheck f33405 t33405 c33405.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33405 : StrictCut c33405 := physical c33405 f33405 t33405 check33405
theorem check33406 : FifthStrict.CornerKernel.rawCheck f33406 t33406 c33406.box = true := check_of_batch batchCheckOK 8 rfl
theorem area33406 : StrictCut c33406 := physical c33406 f33406 t33406 check33406
theorem check33410 : FifthStrict.CornerKernel.rawCheck f33410 t33410 c33410.box = true := check_of_batch batchCheckOK 9 rfl
theorem area33410 : StrictCut c33410 := physical c33410 f33410 t33410 check33410
theorem check33418 : FifthStrict.CornerKernel.rawCheck f33418 t33418 c33418.box = true := check_of_batch batchCheckOK 10 rfl
theorem area33418 : StrictCut c33418 := physical c33418 f33418 t33418 check33418
theorem check33421 : FifthStrict.CornerKernel.rawCheck f33421 t33421 c33421.box = true := check_of_batch batchCheckOK 11 rfl
theorem area33421 : StrictCut c33421 := physical c33421 f33421 t33421 check33421
theorem check33422 : FifthStrict.CornerKernel.rawCheck f33422 t33422 c33422.box = true := check_of_batch batchCheckOK 12 rfl
theorem area33422 : StrictCut c33422 := physical c33422 f33422 t33422 check33422
theorem check33429 : FifthStrict.CornerKernel.rawCheck f33429 t33429 c33429.box = true := check_of_batch batchCheckOK 13 rfl
theorem area33429 : StrictCut c33429 := physical c33429 f33429 t33429 check33429
theorem check33431 : FifthStrict.CornerKernel.rawCheck f33431 t33431 c33431.box = true := check_of_batch batchCheckOK 14 rfl
theorem area33431 : StrictCut c33431 := physical c33431 f33431 t33431 check33431
theorem check33434 : FifthStrict.CornerKernel.rawCheck f33434 t33434 c33434.box = true := check_of_batch batchCheckOK 15 rfl
theorem area33434 : StrictCut c33434 := physical c33434 f33434 t33434 check33434
theorem check33438 : FifthStrict.CornerKernel.rawCheck f33438 t33438 c33438.box = true := check_of_batch batchCheckOK 16 rfl
theorem area33438 : StrictCut c33438 := physical c33438 f33438 t33438 check33438
theorem check33443 : FifthStrict.CornerKernel.rawCheck f33443 t33443 c33443.box = true := check_of_batch batchCheckOK 17 rfl
theorem area33443 : StrictCut c33443 := physical c33443 f33443 t33443 check33443
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33354
  · exact area33361
  · exact area33371
  · exact area33386
  · exact area33390
  · exact area33391
  · exact area33402
  · exact area33405
  · exact area33406
  · exact area33410
  · exact area33418
  · exact area33421
  · exact area33422
  · exact area33429
  · exact area33431
  · exact area33434
  · exact area33438
  · exact area33443
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0379

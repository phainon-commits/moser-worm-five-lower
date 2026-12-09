import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0380
def c33455 : Cut := ⟨33455,[(66026219018932111,70742377520284405),(367860363105478894,382008838609535774),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(-4305441243766195,-105264615674366),(-21757574346970227,-10878787173485114),(-12197879254550946,-8610882487532389),(-8159090380113836,-6799241983428197),(-2152720621883098,0)]⟩
def f33455 : AnnotatedLeaf := [⟨⟨25833005300609157,[9, 6, 7, 1, 11, 3, 4]⟩,.terminal⟩,⟨⟨14790631175699289,[4, 5, 2, 1, 8]⟩,.terminal⟩,⟨⟨31433957561619489,[4, 9, 2, 1, 11, 8]⟩,(.rotate 1 .terminal)⟩]
def t33455 : CornerProof.Search := .done
def c33463 : Cut := ⟨33463,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-19717801751941769,-19037877553598949),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f33463 : AnnotatedLeaf := [⟨⟨24365166961956246,[4, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25967041432718958,[4, 9, 6, 2, 7, 1, 3]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21725385643252731,[4, 0, 6, 2, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t33463 : CornerProof.Search := .done
def c33486 : Cut := ⟨33486,[(71331897332953441,71921417145622478),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-9687242798473938,-9418152720738551),(-18017991256084720,-17678029156913310),(-10898148148283180,-10763603109415486),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f33486 : AnnotatedLeaf := [⟨⟨9963632156406545,[4, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15677694009697685,[2, 10, 1, 4, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨46416267871823704,[4, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33486 : CornerProof.Search := .done
def c33488 : Cut := ⟨33488,[(71331897332953441,71921417145622478),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-12918559768513574,-12578597669342164),(-9687242798473938,-9418152720738551),(-12238635570170754,-11558711371827934),(-11032693187150874,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f33488 : AnnotatedLeaf := [⟨⟨33952697470606814,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨23412106057497658,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14692790509823462,[0, 9, 6, 2, 7, 1, 12]⟩,(.rotate 4 .terminal)⟩]
def t33488 : CornerProof.Search := .done
def c33491 : Cut := ⟨33491,[(71921417145622478,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8465525747111259,-8072702332061615),(-15638256561884852,-14958332363542032),(-9687242798473938,-9198296714705517),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f33491 : AnnotatedLeaf := [⟨⟨23608798141120882,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨37977245386561427,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10471550510245625,[2, 7, 10, 1, 11, 12, 0, 6]⟩,(.rotate 7 .terminal)⟩]
def t33491 : CornerProof.Search := .done
def c33511 : Cut := ⟨33511,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-16318180760227671,-15638256561884852),(-8610882487532389,-8072702332061615),(-16318180760227671,-15638256561884852),(-10225422953944712,-9687242798473938),(-3399620991714099,-2039772595028460),(-2152720621883098,-1614540466412324)]⟩
def f33511 : AnnotatedLeaf := [⟨⟨54529436930422158,[0, 9, 6, 2, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13325671609985787,[0, 9, 6, 2, 7, 1, 11, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4202485497519990,[0, 6, 2, 10, 1, 11, 8, 12, 4]⟩,.terminal⟩]
def t33511 : CornerProof.Search := .done
def c33512 : Cut := ⟨33512,[(73100456770960552,73689976583629588),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-12578597669342164,-12238635570170754),(-10763603109415486,-10225422953944712),(-3059658892542689,-2719696793371279),(-2690900777353873,-2152720621883098)]⟩
def f33512 : AnnotatedLeaf := [⟨⟨25763761411503222,[6, 2, 7, 10, 1, 5, 4, 12, 0, 9]⟩,.terminal⟩,⟨⟨34895157694176106,[0, 9, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11398674932248607,[0, 9, 6, 2, 1, 11, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t33512 : CornerProof.Search := .done
def c33524 : Cut := ⟨33524,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-19037877553598949,-18357953355256130),(-12082601515609068,-8610882487532389),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f33524 : AnnotatedLeaf := [⟨⟨30810379429438575,[4, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20017574980039219,[4, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21229639628450140,[4, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t33524 : CornerProof.Search := .done
def c33533 : Cut := ⟨33533,[(73689976583629588,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-9687242798473938,-9418152720738551),(-18357953355256130,-17678029156913310),(-11570873342621648,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-2317801687520228)]⟩
def f33533 : AnnotatedLeaf := [⟨⟨47668944658996233,[4, 9, 6, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12622272254470110,[4, 9, 6, 2, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11766377124461591,[4, 6, 2, 10, 1, 3, 8, 5]⟩,(.rotate 1 .terminal)⟩]
def t33533 : CornerProof.Search := .done
def c33534 : Cut := ⟨33534,[(74279496396298625,74869016208967662),(347521929568397128,348406209287400683),(7074237752028440,8842797190035550),(-18357953355256130,-18017991256084720),(-9528762208450680,-9149062643003164),(-18017991256084720,-17678029156913310),(-10763603109415486,-10494513031680099),(-4079545190056918,-3399620991714099),(-3229080932824647,-2389370010494638)]⟩
def f33534 : AnnotatedLeaf := [⟨⟨47668944658996233,[4, 9, 6, 2, 10, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨12622272254470110,[4, 9, 6, 2, 10, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11766377124461591,[4, 6, 2, 10, 1, 3, 8, 5]⟩,(.rotate 1 .terminal)⟩]
def t33534 : CornerProof.Search := .done
def c33536 : Cut := ⟨33536,[(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,8842797190035550),(-14958332363542032,-14278408165199213),(-9687242798473938,-9552697759606245),(-13598483966856393,-12918559768513574),(-11570873342621648,-11301783264886261),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f33536 : AnnotatedLeaf := [⟨⟨19939099360215521,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨14901297877141085,[6, 2, 7, 10, 1, 11, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨37217196800571329,[0, 9, 6, 2, 7, 10, 1, 11, 3, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33536 : CornerProof.Search := .done
def c33541 : Cut := ⟨33541,[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(-19037877553598949,-18357953355256130),(-10225422953944712,-9687242798473938),(-18017991256084720,-17678029156913310),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f33541 : AnnotatedLeaf := [⟨⟨47668944658996233,[4, 9, 6, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12622272254470110,[4, 9, 6, 2, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11766377124461591,[4, 6, 2, 10, 1, 3, 8, 5]⟩,(.rotate 1 .terminal)⟩]
def t33541 : CornerProof.Search := .done
def c33543 : Cut := ⟨33543,[(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f33543 : AnnotatedLeaf := [⟨⟨47668944658996233,[4, 9, 6, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12622272254470110,[4, 9, 6, 2, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11766377124461591,[4, 6, 2, 10, 1, 3, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t33543 : CornerProof.Search := .done
def c33545 : Cut := ⟨33545,[(74279496396298625,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-17678029156913310,-16998104958570491),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f33545 : AnnotatedLeaf := [⟨⟨2430647410605731,[4, 0, 9, 6, 2, 1, 11]⟩,(.rotate 4 .terminal)⟩,⟨⟨41023625370566817,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨28603321256755387,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33545 : CornerProof.Search := .done
def c33554 : Cut := ⟨33554,[(60131020892241743,61310060517579817),(339563412097365133,346637649849393573),(3537118876014220,4421398595017775),(-10878787173485114,-8159090380113836),(-5381801554707744,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,538180155470774)]⟩
def f33554 : AnnotatedLeaf := [⟨⟨3207737401413017,[2, 7, 1, 11, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12644110965667967,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨56205745670846950,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t33554 : CornerProof.Search := .done
def c33556 : Cut := ⟨33556,[(66026219018932111,67205258644270184),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-8072702332061615,-7534522176590841),(-6799241983428197,-5439393586742557),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f33556 : AnnotatedLeaf := [⟨⟨35537043427216642,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨18950951523549640,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨17569599087161653,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t33556 : CornerProof.Search := .done
def c33564 : Cut := ⟨33564,[(66026219018932111,70742377520284405),(339563412097365133,340447691816368688),(5305678314021330,7074237752028440),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f33564 : AnnotatedLeaf := [⟨⟨17892069790848307,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 6 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal))⟩,⟨⟨10786411715829092,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨43379112531250535,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33564 : CornerProof.Search := .done
def c33566 : Cut := ⟨33566,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-4305441243766195,0)]⟩
def f33566 : AnnotatedLeaf := [⟨⟨24487887072952849,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1388692437700779,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨46181014527274306,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33566 : CornerProof.Search := .done
def cuts : List Cut := [c33455,c33463,c33486,c33488,c33491,c33511,c33512,c33524,c33533,c33534,c33536,c33541,c33543,c33545,c33554,c33556,c33564,c33566]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33455,t33455,c33455.box),(f33463,t33463,c33463.box),(f33486,t33486,c33486.box),(f33488,t33488,c33488.box),(f33491,t33491,c33491.box),(f33511,t33511,c33511.box),(f33512,t33512,c33512.box),(f33524,t33524,c33524.box),(f33533,t33533,c33533.box),(f33534,t33534,c33534.box),(f33536,t33536,c33536.box),(f33541,t33541,c33541.box),(f33543,t33543,c33543.box),(f33545,t33545,c33545.box),(f33554,t33554,c33554.box),(f33556,t33556,c33556.box),(f33564,t33564,c33564.box),(f33566,t33566,c33566.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33455 : FifthStrict.CornerKernel.rawCheck f33455 t33455 c33455.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33455 : StrictCut c33455 := physical c33455 f33455 t33455 check33455
theorem check33463 : FifthStrict.CornerKernel.rawCheck f33463 t33463 c33463.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33463 : StrictCut c33463 := physical c33463 f33463 t33463 check33463
theorem check33486 : FifthStrict.CornerKernel.rawCheck f33486 t33486 c33486.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33486 : StrictCut c33486 := physical c33486 f33486 t33486 check33486
theorem check33488 : FifthStrict.CornerKernel.rawCheck f33488 t33488 c33488.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33488 : StrictCut c33488 := physical c33488 f33488 t33488 check33488
theorem check33491 : FifthStrict.CornerKernel.rawCheck f33491 t33491 c33491.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33491 : StrictCut c33491 := physical c33491 f33491 t33491 check33491
theorem check33511 : FifthStrict.CornerKernel.rawCheck f33511 t33511 c33511.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33511 : StrictCut c33511 := physical c33511 f33511 t33511 check33511
theorem check33512 : FifthStrict.CornerKernel.rawCheck f33512 t33512 c33512.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33512 : StrictCut c33512 := physical c33512 f33512 t33512 check33512
theorem check33524 : FifthStrict.CornerKernel.rawCheck f33524 t33524 c33524.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33524 : StrictCut c33524 := physical c33524 f33524 t33524 check33524
theorem check33533 : FifthStrict.CornerKernel.rawCheck f33533 t33533 c33533.box = true := check_of_batch batchCheckOK 8 rfl
theorem area33533 : StrictCut c33533 := physical c33533 f33533 t33533 check33533
theorem check33534 : FifthStrict.CornerKernel.rawCheck f33534 t33534 c33534.box = true := check_of_batch batchCheckOK 9 rfl
theorem area33534 : StrictCut c33534 := physical c33534 f33534 t33534 check33534
theorem check33536 : FifthStrict.CornerKernel.rawCheck f33536 t33536 c33536.box = true := check_of_batch batchCheckOK 10 rfl
theorem area33536 : StrictCut c33536 := physical c33536 f33536 t33536 check33536
theorem check33541 : FifthStrict.CornerKernel.rawCheck f33541 t33541 c33541.box = true := check_of_batch batchCheckOK 11 rfl
theorem area33541 : StrictCut c33541 := physical c33541 f33541 t33541 check33541
theorem check33543 : FifthStrict.CornerKernel.rawCheck f33543 t33543 c33543.box = true := check_of_batch batchCheckOK 12 rfl
theorem area33543 : StrictCut c33543 := physical c33543 f33543 t33543 check33543
theorem check33545 : FifthStrict.CornerKernel.rawCheck f33545 t33545 c33545.box = true := check_of_batch batchCheckOK 13 rfl
theorem area33545 : StrictCut c33545 := physical c33545 f33545 t33545 check33545
theorem check33554 : FifthStrict.CornerKernel.rawCheck f33554 t33554 c33554.box = true := check_of_batch batchCheckOK 14 rfl
theorem area33554 : StrictCut c33554 := physical c33554 f33554 t33554 check33554
theorem check33556 : FifthStrict.CornerKernel.rawCheck f33556 t33556 c33556.box = true := check_of_batch batchCheckOK 15 rfl
theorem area33556 : StrictCut c33556 := physical c33556 f33556 t33556 check33556
theorem check33564 : FifthStrict.CornerKernel.rawCheck f33564 t33564 c33564.box = true := check_of_batch batchCheckOK 16 rfl
theorem area33564 : StrictCut c33564 := physical c33564 f33564 t33564 check33564
theorem check33566 : FifthStrict.CornerKernel.rawCheck f33566 t33566 c33566.box = true := check_of_batch batchCheckOK 17 rfl
theorem area33566 : StrictCut c33566 := physical c33566 f33566 t33566 check33566
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33455
  · exact area33463
  · exact area33486
  · exact area33488
  · exact area33491
  · exact area33511
  · exact area33512
  · exact area33524
  · exact area33533
  · exact area33534
  · exact area33536
  · exact area33541
  · exact area33543
  · exact area33545
  · exact area33554
  · exact area33556
  · exact area33564
  · exact area33566
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0380

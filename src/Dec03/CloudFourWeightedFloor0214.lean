import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0214
def c5341 : Cut := ⟨5341,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f5341 : AnnotatedLeaf := [⟨⟨5482926749835006,[0, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨32855718527649659,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨33718948760443269,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t5341 : CornerProof.Search := .done
def c5348 : Cut := ⟨5348,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-7534522176590841,-6996342021120067),(-6799241983428197,-5439393586742557),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f5348 : AnnotatedLeaf := [⟨⟨38937801866067027,[9, 6, 2, 7, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨23878519515437636,[0, 6, 2, 7, 1, 8, 4, 12]⟩,.terminal⟩,⟨⟨9241272656423271,[9, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t5348 : CornerProof.Search := .done
def c5354 : Cut := ⟨5354,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f5354 : AnnotatedLeaf := [⟨⟨1454815009394466,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨40969021062553597,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨29633757965979871,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩]
def t5354 : CornerProof.Search := .done
def c5373 : Cut := ⟨5373,[(70742377520284405,71921417145622478),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-7534522176590841,-6458161865649292),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f5373 : AnnotatedLeaf := [⟨⟨27364158197184998,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18419369754022512,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26274066086720424,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5373 : CornerProof.Search := .done
def c5376 : Cut := ⟨5376,[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f5376 : AnnotatedLeaf := [⟨⟨4856874231932424,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨46016494980590933,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21184224825404578,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t5376 : CornerProof.Search := .done
def c5454 : Cut := ⟨5454,[(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(8341792409797000,8610882487532388),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(0,1359848396685639),(1076360310941548,2152720621883097)]⟩
def f5454 : AnnotatedLeaf := [⟨⟨5554581176079711,[0, 9, 2, 10, 1, 6, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨8100139261697732,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨58402873600150492,[0, 9, 8, 5, 3, 1, 6, 4, 7, 12]⟩,(.rotate 6 .terminal)⟩]
def t5454 : CornerProof.Search := .done
def c5456 : Cut := ⟨5456,[(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,4305441243766194)]⟩
def f5456 : AnnotatedLeaf := [⟨⟨38285018791022541,[0, 9, 8, 5, 3, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5007047518111830,[0, 9, 2, 5, 3, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨28765527728793563,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t5456 : CornerProof.Search := .done
def c5459 : Cut := ⟨5459,[(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(0,2152720621883097)]⟩
def f5459 : AnnotatedLeaf := [⟨⟨18257805531319996,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1809974280328456,[0, 2, 5, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨51989814226279482,[0, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩]
def t5459 : CornerProof.Search := .done
def c5465 : Cut := ⟨5465,[(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(0,2152720621883097)]⟩
def f5465 : AnnotatedLeaf := [⟨⟨36351981309004379,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨11579040710617875,[0, 9, 2, 5, 3, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨24126572018305680,[0, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t5465 : CornerProof.Search := .done
def c5468 : Cut := ⟨5468,[(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,4305441243766194)]⟩
def f5468 : AnnotatedLeaf := [⟨⟨49758319305845400,[0, 9, 2, 8, 5, 3, 1, 6, 4, 12]⟩,(.cut 3 8 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19609841839976810,[0, 9, 2, 5, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2689432892105724,[0, 9, 8, 5, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t5468 : CornerProof.Search := .done
def c5469 : Cut := ⟨5469,[(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(0,2152720621883097)]⟩
def f5469 : AnnotatedLeaf := [⟨⟨19902867793126934,[0, 9, 8, 5, 3, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 2 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨35414570881625266,[0, 9, 2, 5, 3, 1, 6, 4, 7]⟩,(.rotate 6 .terminal)⟩,⟨⟨16740155363175734,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t5469 : CornerProof.Search := .done
def c5470 : Cut := ⟨5470,[(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f5470 : AnnotatedLeaf := [⟨⟨2337149437412638,[0, 9, 2, 5, 3, 1, 6, 4, 7, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨11166456642158377,[0, 9, 2, 5, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨58553987958356920,[0, 9, 8, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 7 true (.side 8 true) (.cut 0 4 true (.side 8 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t5470 : CornerProof.Search := .done
def c5474 : Cut := ⟨5474,[(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(0,1359848396685639),(0,2152720621883097)]⟩
def f5474 : AnnotatedLeaf := [⟨⟨11893366816508017,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨22357660334400489,[0, 9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨37806566887019429,[0, 9, 8, 5, 3, 1, 6, 4, 7]⟩,(.rotate 6 .terminal)⟩]
def t5474 : CornerProof.Search := .done
def c5481 : Cut := ⟨5481,[(0,1179039625338073),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,4305441243766194)]⟩
def f5481 : AnnotatedLeaf := [⟨⟨2337149437412638,[0, 9, 2, 5, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11166456642158377,[0, 9, 2, 5, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨58553987958356920,[0, 9, 8, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 9 true) (.cut 2 6 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t5481 : CornerProof.Search := .done
def c5482 : Cut := ⟨5482,[(0,1179039625338073),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f5482 : AnnotatedLeaf := [⟨⟨2337149437412638,[0, 9, 2, 5, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11166456642158377,[0, 9, 2, 5, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨58553987958356920,[0, 9, 8, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 9 true) (.cut 2 6 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t5482 : CornerProof.Search := .done
def c5483 : Cut := ⟨5483,[(0,1179039625338073),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]⟩
def f5483 : AnnotatedLeaf := [⟨⟨37625817113731532,[0, 9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨10922012794766209,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨23509764129430193,[0, 9, 8, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 9 true) (.cut 2 6 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t5483 : CornerProof.Search := .done
def c5485 : Cut := ⟨5485,[(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(8341792409797000,8610882487532388),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(0,1359848396685639),(1076360310941548,2152720621883097)]⟩
def f5485 : AnnotatedLeaf := [⟨⟨5554581176079711,[0, 9, 2, 10, 1, 6, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨8100139261697732,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨58402873600150492,[0, 9, 8, 5, 3, 1, 6, 4, 7, 12]⟩,(.rotate 6 .terminal)⟩]
def t5485 : CornerProof.Search := .done
def c5490 : Cut := ⟨5490,[(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,3537118876014220),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-7534522176590841,-7399977137723148),(0,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f5490 : AnnotatedLeaf := [⟨⟨4399088157669013,[0, 9, 2, 7, 3, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨41841712097156417,[0, 9, 6, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨25816793783102504,[0, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t5490 : CornerProof.Search := .done
def cuts : List Cut := [c5341,c5348,c5354,c5373,c5376,c5454,c5456,c5459,c5465,c5468,c5469,c5470,c5474,c5481,c5482,c5483,c5485,c5490]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f5341,t5341,c5341.box),(f5348,t5348,c5348.box),(f5354,t5354,c5354.box),(f5373,t5373,c5373.box),(f5376,t5376,c5376.box),(f5454,t5454,c5454.box),(f5456,t5456,c5456.box),(f5459,t5459,c5459.box),(f5465,t5465,c5465.box),(f5468,t5468,c5468.box),(f5469,t5469,c5469.box),(f5470,t5470,c5470.box),(f5474,t5474,c5474.box),(f5481,t5481,c5481.box),(f5482,t5482,c5482.box),(f5483,t5483,c5483.box),(f5485,t5485,c5485.box),(f5490,t5490,c5490.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check5341 : FifthStrict.CornerKernel.rawCheck f5341 t5341 c5341.box = true := check_of_batch batchCheckOK 0 rfl
theorem area5341 : StrictCut c5341 := physical c5341 f5341 t5341 check5341
theorem check5348 : FifthStrict.CornerKernel.rawCheck f5348 t5348 c5348.box = true := check_of_batch batchCheckOK 1 rfl
theorem area5348 : StrictCut c5348 := physical c5348 f5348 t5348 check5348
theorem check5354 : FifthStrict.CornerKernel.rawCheck f5354 t5354 c5354.box = true := check_of_batch batchCheckOK 2 rfl
theorem area5354 : StrictCut c5354 := physical c5354 f5354 t5354 check5354
theorem check5373 : FifthStrict.CornerKernel.rawCheck f5373 t5373 c5373.box = true := check_of_batch batchCheckOK 3 rfl
theorem area5373 : StrictCut c5373 := physical c5373 f5373 t5373 check5373
theorem check5376 : FifthStrict.CornerKernel.rawCheck f5376 t5376 c5376.box = true := check_of_batch batchCheckOK 4 rfl
theorem area5376 : StrictCut c5376 := physical c5376 f5376 t5376 check5376
theorem check5454 : FifthStrict.CornerKernel.rawCheck f5454 t5454 c5454.box = true := check_of_batch batchCheckOK 5 rfl
theorem area5454 : StrictCut c5454 := physical c5454 f5454 t5454 check5454
theorem check5456 : FifthStrict.CornerKernel.rawCheck f5456 t5456 c5456.box = true := check_of_batch batchCheckOK 6 rfl
theorem area5456 : StrictCut c5456 := physical c5456 f5456 t5456 check5456
theorem check5459 : FifthStrict.CornerKernel.rawCheck f5459 t5459 c5459.box = true := check_of_batch batchCheckOK 7 rfl
theorem area5459 : StrictCut c5459 := physical c5459 f5459 t5459 check5459
theorem check5465 : FifthStrict.CornerKernel.rawCheck f5465 t5465 c5465.box = true := check_of_batch batchCheckOK 8 rfl
theorem area5465 : StrictCut c5465 := physical c5465 f5465 t5465 check5465
theorem check5468 : FifthStrict.CornerKernel.rawCheck f5468 t5468 c5468.box = true := check_of_batch batchCheckOK 9 rfl
theorem area5468 : StrictCut c5468 := physical c5468 f5468 t5468 check5468
theorem check5469 : FifthStrict.CornerKernel.rawCheck f5469 t5469 c5469.box = true := check_of_batch batchCheckOK 10 rfl
theorem area5469 : StrictCut c5469 := physical c5469 f5469 t5469 check5469
theorem check5470 : FifthStrict.CornerKernel.rawCheck f5470 t5470 c5470.box = true := check_of_batch batchCheckOK 11 rfl
theorem area5470 : StrictCut c5470 := physical c5470 f5470 t5470 check5470
theorem check5474 : FifthStrict.CornerKernel.rawCheck f5474 t5474 c5474.box = true := check_of_batch batchCheckOK 12 rfl
theorem area5474 : StrictCut c5474 := physical c5474 f5474 t5474 check5474
theorem check5481 : FifthStrict.CornerKernel.rawCheck f5481 t5481 c5481.box = true := check_of_batch batchCheckOK 13 rfl
theorem area5481 : StrictCut c5481 := physical c5481 f5481 t5481 check5481
theorem check5482 : FifthStrict.CornerKernel.rawCheck f5482 t5482 c5482.box = true := check_of_batch batchCheckOK 14 rfl
theorem area5482 : StrictCut c5482 := physical c5482 f5482 t5482 check5482
theorem check5483 : FifthStrict.CornerKernel.rawCheck f5483 t5483 c5483.box = true := check_of_batch batchCheckOK 15 rfl
theorem area5483 : StrictCut c5483 := physical c5483 f5483 t5483 check5483
theorem check5485 : FifthStrict.CornerKernel.rawCheck f5485 t5485 c5485.box = true := check_of_batch batchCheckOK 16 rfl
theorem area5485 : StrictCut c5485 := physical c5485 f5485 t5485 check5485
theorem check5490 : FifthStrict.CornerKernel.rawCheck f5490 t5490 c5490.box = true := check_of_batch batchCheckOK 17 rfl
theorem area5490 : StrictCut c5490 := physical c5490 f5490 t5490 check5490
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area5341
  · exact area5348
  · exact area5354
  · exact area5373
  · exact area5376
  · exact area5454
  · exact area5456
  · exact area5459
  · exact area5465
  · exact area5468
  · exact area5469
  · exact area5470
  · exact area5474
  · exact area5481
  · exact area5482
  · exact area5483
  · exact area5485
  · exact area5490
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0214

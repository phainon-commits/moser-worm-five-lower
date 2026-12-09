import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0403
def c35319 : Cut := ⟨35319,[(73100456770960552,74279496396298625),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-1149447607998278),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]⟩
def f35319 : AnnotatedLeaf := [⟨⟨20854641151640611,[11, 0, 6, 2, 1, 8, 5, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5020442875707850,[11, 0, 6, 2, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨46182510010579474,[11, 6, 2, 7, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t35319 : CornerProof.Search := .done
def c35320 : Cut := ⟨35320,[(73100456770960552,74279496396298625),(343100530973379353,346637649849393573),(224607048626902978,226375608064910089),(-13598483966856393,-12238635570170754),(-6114455788999660,-4305441243766195),(-12238635570170754,-10878787173485114),(-6458161865649292,-4629381201795281),(-5779355685913967,-5439393586742557),(0,538180155470774)]⟩
def f35320 : AnnotatedLeaf := [⟨⟨13294790319254516,[10, 11, 6, 2, 1, 8, 5]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨10728614103478488,[11, 6, 2, 1, 8, 10]⟩,(.rotate 3 .terminal)⟩,⟨⟨48034189615194930,[11, 6, 2, 7, 1, 3, 5, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t35320 : CornerProof.Search := .done
def c35323 : Cut := ⟨35323,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-4305441243766195,-3767261088295421),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]⟩
def f35323 : AnnotatedLeaf := [⟨⟨15465611880817535,[0, 9, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13085590550515783,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨43506391606594617,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩]
def t35323 : CornerProof.Search := .done
def c35329 : Cut := ⟨35329,[(73100456770960552,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,15032755223060435),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]⟩
def f35329 : AnnotatedLeaf := [⟨⟨13617050398593798,[0, 9, 2, 7, 3, 11, 8, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22060349116132929,[0, 6, 2, 7, 1, 3, 11, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨36380194523201208,[0, 9, 6, 2, 7, 1, 3, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def t35329 : CornerProof.Search := .done
def c35330 : Cut := ⟨35330,[(73984736489964106,74279496396298625),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(18357953355256127,19037877553598947),(-8610882487532389,-8072702332061615),(16318180760227669,16488161809813373),(-10763603109415486,-9687242798473938),(5439393586742556,6119317785085375),(-3229080932824647,-2152720621883098)]⟩
def f35330 : AnnotatedLeaf := [⟨⟨16755522637155116,[0, 6, 2, 7, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23395250681993026,[0, 2, 7, 11, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31906820718779792,[0, 9, 2, 7, 11, 3, 8, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t35330 : CornerProof.Search := .done
def c35331 : Cut := ⟨35331,[(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(14958332363542030,16318180760227669),(-10763603109415486,-9687242798473938),(6799241983428195,6969223033013899),(-2152720621883098,-1076360310941549)]⟩
def f35331 : AnnotatedLeaf := [⟨⟨40269670839419694,[0, 6, 2, 7, 10, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20229361400231132,[0, 9, 2, 7, 11, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨11558561798277108,[0, 2, 7, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t35331 : CornerProof.Search := .done
def c2441 : Cut := ⟨2441,[(63668139768255964,66026219018932111),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-6323616826781599),(5099431487571146,5439393586742556),(-9956332876209325,-9687242798473938),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]⟩
def f2441 : AnnotatedLeaf := [⟨⟨16407997020373839,[0, 9, 5, 1, 3, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨38364469782439137,[0, 9, 8, 5, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9690265254255857,[5, 2, 10, 1, 3, 7, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨7594861980859102,[5, 2, 1, 11, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t2441 : CornerProof.Search := .done
def c2453 : Cut := ⟨2453,[(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(3537118876014220,10611356628042660),(17678029156913308,20397725950284586),(-8610882487532389,-7534522176590841),(15638256561884849,16318180760227669),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-4305441243766195,0)]⟩
def f2453 : AnnotatedLeaf := [⟨⟨33002255826689250,[0, 2, 5, 10, 3, 7, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨9204334915708778,[0, 9, 5, 3, 7, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7727021581377945,[0, 5, 3, 12]⟩,.terminal⟩,⟨⟨22123981714151961,[0, 9, 2, 5, 3, 7]⟩,(.rotate 4 .terminal)⟩]
def t2453 : CornerProof.Search := .done
def c2456 : Cut := ⟨2456,[(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(0,7074237752028440),(-24477271140341506,-23117422743655867),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-15496197447182875,-9447618872380509),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]⟩
def f2456 : AnnotatedLeaf := [⟨⟨8908879901359091,[4, 9, 2, 1, 6]⟩,.terminal⟩,⟨⟨8622203663682265,[4, 7, 2, 10, 1, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨33417299929827703,[4, 9, 8, 5, 10, 1, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21109210543058875,[4, 8, 5, 10, 1, 11, 6]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t2456 : CornerProof.Search := .done
def c2467 : Cut := ⟨2467,[(0,4716158501352293),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-19037877553598949,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-6119317785085377),(1076360310941548,2152720621883097)]⟩
def f2467 : AnnotatedLeaf := [⟨⟨28743325890636023,[9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨5409101577606226,[9, 8, 5, 10, 1, 6, 4, 7, 12, 0]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨2194462214820519,[9, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨35710704354865165,[9, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t2467 : CornerProof.Search := .done
def c2479 : Cut := ⟨2479,[(0,9432317002704587),(120262041784483484,123799160660497704),(0,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f2479 : AnnotatedLeaf := [⟨⟨1989426008117354,[9, 8, 5, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2306129005804430,[2, 10, 1, 6, 4, 7, 12]⟩,(.cut 3 5 true (.side 4 true) .terminal (.cut 3 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨64986519068418502,[7, 0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨2775519955587649,[2, 5, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩]
def t2479 : CornerProof.Search := .done
def c2488 : Cut := ⟨2488,[(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-16318180760227671,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]⟩
def f2488 : AnnotatedLeaf := [⟨⟨2389843717117844,[0, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨13967022531563373,[0, 2, 5, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7054857110934505,[9, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨48645870678312212,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t2488 : CornerProof.Search := .done
def c2499 : Cut := ⟨2499,[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f2499 : AnnotatedLeaf := [⟨⟨7680735681805080,[0, 2, 5, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3281539149514633,[0, 8, 5, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨16513173077265133,[4, 7, 0, 8, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨44582146129343089,[4, 7, 0, 2, 5, 1, 6]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩]
def t2499 : CornerProof.Search := .done
def c2511 : Cut := ⟨2511,[(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(0,339962099171409),(8610882487532388,9687242798473936),(-4249526239642623,-4079545190056918),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]⟩
def f2511 : AnnotatedLeaf := [⟨⟨3784080411607782,[0, 8, 5, 3, 1, 11, 4, 7, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨13828948003653311,[7, 12, 0, 2, 3, 1, 11, 4]⟩,.terminal⟩,⟨⟨23309596708046520,[7, 12, 0, 8, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨31134968914620320,[7, 12, 0, 2, 10, 1, 11, 4]⟩,.terminal⟩]
def t2511 : CornerProof.Search := .done
def c2512 : Cut := ⟨2512,[(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(9687242798473936,10763603109415485),(-3399620991714099,-2719696793371279),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]⟩
def f2512 : AnnotatedLeaf := [⟨⟨7441158240300965,[7, 12, 0, 2, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨702906842563333,[7, 12, 0, 8, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨34644231929390031,[7, 12, 0, 9, 2, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨29269297025673604,[8, 1, 11, 6, 4, 7, 12, 0]⟩,.terminal⟩]
def t2512 : CornerProof.Search := .done
def c2516 : Cut := ⟨2516,[(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(10763603109415485,12916323731298582),(2719696793371278,8159090380113834),(8649832499413649,10763603109415485),(-2719696793371279,0),(1076360310941548,2152720621883097)]⟩
def f2516 : AnnotatedLeaf := [⟨⟨19822280597567549,[0, 9, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3113555027528901,[0, 9, 5, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1687579268708265,[0, 9, 8, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨47434179144123219,[0, 9, 8, 5, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t2516 : CornerProof.Search := .done
def c2561 : Cut := ⟨2561,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-538180155470775,0)]⟩
def f2561 : AnnotatedLeaf := [⟨⟨21482499093416455,[0, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28112094622193261,[2, 7, 10, 1, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3609597343158176,[0, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18853402979160042,[0, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t2561 : CornerProof.Search := .done
def c2567 : Cut := ⟨2567,[(60720540704910780,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195),(-1359848396685640,-1019886297514230),(-538180155470775,-269090077735388)]⟩
def f2567 : AnnotatedLeaf := [⟨⟨27753955337400238,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22696895021167285,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10564116055834718,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11042627623525693,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t2567 : CornerProof.Search := .done
def cuts : List Cut := [c35319,c35320,c35323,c35329,c35330,c35331,c2441,c2453,c2456,c2467,c2479,c2488,c2499,c2511,c2512,c2516,c2561,c2567]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f35319,t35319,c35319.box),(f35320,t35320,c35320.box),(f35323,t35323,c35323.box),(f35329,t35329,c35329.box),(f35330,t35330,c35330.box),(f35331,t35331,c35331.box),(f2441,t2441,c2441.box),(f2453,t2453,c2453.box),(f2456,t2456,c2456.box),(f2467,t2467,c2467.box),(f2479,t2479,c2479.box),(f2488,t2488,c2488.box),(f2499,t2499,c2499.box),(f2511,t2511,c2511.box),(f2512,t2512,c2512.box),(f2516,t2516,c2516.box),(f2561,t2561,c2561.box),(f2567,t2567,c2567.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check35319 : FifthStrict.CornerKernel.rawCheck f35319 t35319 c35319.box = true := check_of_batch batchCheckOK 0 rfl
theorem area35319 : StrictCut c35319 := physical c35319 f35319 t35319 check35319
theorem check35320 : FifthStrict.CornerKernel.rawCheck f35320 t35320 c35320.box = true := check_of_batch batchCheckOK 1 rfl
theorem area35320 : StrictCut c35320 := physical c35320 f35320 t35320 check35320
theorem check35323 : FifthStrict.CornerKernel.rawCheck f35323 t35323 c35323.box = true := check_of_batch batchCheckOK 2 rfl
theorem area35323 : StrictCut c35323 := physical c35323 f35323 t35323 check35323
theorem check35329 : FifthStrict.CornerKernel.rawCheck f35329 t35329 c35329.box = true := check_of_batch batchCheckOK 3 rfl
theorem area35329 : StrictCut c35329 := physical c35329 f35329 t35329 check35329
theorem check35330 : FifthStrict.CornerKernel.rawCheck f35330 t35330 c35330.box = true := check_of_batch batchCheckOK 4 rfl
theorem area35330 : StrictCut c35330 := physical c35330 f35330 t35330 check35330
theorem check35331 : FifthStrict.CornerKernel.rawCheck f35331 t35331 c35331.box = true := check_of_batch batchCheckOK 5 rfl
theorem area35331 : StrictCut c35331 := physical c35331 f35331 t35331 check35331
theorem check2441 : FifthStrict.CornerKernel.rawCheck f2441 t2441 c2441.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2441 : StrictCut c2441 := physical c2441 f2441 t2441 check2441
theorem check2453 : FifthStrict.CornerKernel.rawCheck f2453 t2453 c2453.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2453 : StrictCut c2453 := physical c2453 f2453 t2453 check2453
theorem check2456 : FifthStrict.CornerKernel.rawCheck f2456 t2456 c2456.box = true := check_of_batch batchCheckOK 8 rfl
theorem area2456 : StrictCut c2456 := physical c2456 f2456 t2456 check2456
theorem check2467 : FifthStrict.CornerKernel.rawCheck f2467 t2467 c2467.box = true := check_of_batch batchCheckOK 9 rfl
theorem area2467 : StrictCut c2467 := physical c2467 f2467 t2467 check2467
theorem check2479 : FifthStrict.CornerKernel.rawCheck f2479 t2479 c2479.box = true := check_of_batch batchCheckOK 10 rfl
theorem area2479 : StrictCut c2479 := physical c2479 f2479 t2479 check2479
theorem check2488 : FifthStrict.CornerKernel.rawCheck f2488 t2488 c2488.box = true := check_of_batch batchCheckOK 11 rfl
theorem area2488 : StrictCut c2488 := physical c2488 f2488 t2488 check2488
theorem check2499 : FifthStrict.CornerKernel.rawCheck f2499 t2499 c2499.box = true := check_of_batch batchCheckOK 12 rfl
theorem area2499 : StrictCut c2499 := physical c2499 f2499 t2499 check2499
theorem check2511 : FifthStrict.CornerKernel.rawCheck f2511 t2511 c2511.box = true := check_of_batch batchCheckOK 13 rfl
theorem area2511 : StrictCut c2511 := physical c2511 f2511 t2511 check2511
theorem check2512 : FifthStrict.CornerKernel.rawCheck f2512 t2512 c2512.box = true := check_of_batch batchCheckOK 14 rfl
theorem area2512 : StrictCut c2512 := physical c2512 f2512 t2512 check2512
theorem check2516 : FifthStrict.CornerKernel.rawCheck f2516 t2516 c2516.box = true := check_of_batch batchCheckOK 15 rfl
theorem area2516 : StrictCut c2516 := physical c2516 f2516 t2516 check2516
theorem check2561 : FifthStrict.CornerKernel.rawCheck f2561 t2561 c2561.box = true := check_of_batch batchCheckOK 16 rfl
theorem area2561 : StrictCut c2561 := physical c2561 f2561 t2561 check2561
theorem check2567 : FifthStrict.CornerKernel.rawCheck f2567 t2567 c2567.box = true := check_of_batch batchCheckOK 17 rfl
theorem area2567 : StrictCut c2567 := physical c2567 f2567 t2567 check2567
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area35319
  · exact area35320
  · exact area35323
  · exact area35329
  · exact area35330
  · exact area35331
  · exact area2441
  · exact area2453
  · exact area2456
  · exact area2467
  · exact area2479
  · exact area2488
  · exact area2499
  · exact area2511
  · exact area2512
  · exact area2516
  · exact area2561
  · exact area2567
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0403

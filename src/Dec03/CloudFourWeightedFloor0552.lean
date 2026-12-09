import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0552
def c30293 : Cut := ⟨30293,[(70152857707615368,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f30293 : AnnotatedLeaf := [⟨⟨14703332406419355,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10273454610848809,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1577395066493542,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨45503411954166228,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t30293 : CornerProof.Search := .done
def c30319 : Cut := ⟨30319,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,8842797190035550),(4079545190056917,4759469388399736),(-8610882487532389,-8072702332061615),(-339962099171410,0),(-9687242798473938,-9149062643003164),(679924198342819,2039772595028458),(-3229080932824647,-1076360310941549)]⟩
def f30319 : AnnotatedLeaf := [⟨⟨11318576215119204,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6101053076508604,[0, 9, 6, 2, 1, 11, 3, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨14041170084058777,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨40596794662241348,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t30319 : CornerProof.Search := .done
def c30324 : Cut := ⟨30324,[(14148475504056880,18864634005409174),(374934600857507334,396157314113592655),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def f30324 : AnnotatedLeaf := [⟨⟨48663602418274275,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13653233817556333,[0, 9, 6, 10, 1, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3441753802096659,[0, 9, 2, 10, 1, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6299004000000667,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t30324 : CornerProof.Search := .done
def c30329 : Cut := ⟨30329,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-10763603109415486,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,0)]⟩
def f30329 : AnnotatedLeaf := [⟨⟨30456241646957666,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15434335065952590,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4365139735447518,[0, 2, 10, 1, 8, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21801877589570159,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t30329 : CornerProof.Search := .done
def c30337 : Cut := ⟨30337,[(64847179393594037,66026219018932111),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]⟩
def f30337 : AnnotatedLeaf := [⟨⟨6916817386842363,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17782190534794157,[0, 6, 2, 1, 11, 8, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9726552377749447,[0, 9, 6, 2, 7, 1, 11, 8, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨37632033738541967,[0, 9, 6, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩]
def t30337 : CornerProof.Search := .done
def c30342 : Cut := ⟨30342,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195)]⟩
def f30342 : AnnotatedLeaf := [⟨⟨1392830272976676,[0, 9, 2, 10, 1, 3, 8, 5]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨35521303202911288,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4709309930351038,[0, 9, 2, 7, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨30434150631688932,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t30342 : CornerProof.Search := .done
def c30346 : Cut := ⟨30346,[(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,10611356628042660),(1359848396685639,2039772595028458),(-8324885176219912,-4305441243766195),(-3399620991714099,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f30346 : AnnotatedLeaf := [⟨⟨22948770179399041,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8869469882706371,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8674636452663761,[0, 9, 6, 2, 7, 1, 11, 3, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨31564717523158761,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t30346 : CornerProof.Search := .done
def c30347 : Cut := ⟨30347,[(68384298269608258,69563337894946331),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(0,4079545190056917),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f30347 : AnnotatedLeaf := [⟨⟨23777035401434469,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨7890077187831286,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12194341586971653,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28196139861690527,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t30347 : CornerProof.Search := .done
def c30350 : Cut := ⟨30350,[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(6632097892526662,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-8072702332061615),(5439393586742556,6799241983428195),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f30350 : AnnotatedLeaf := [⟨⟨6944232858359830,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10007660447198923,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9737962131042563,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨45367738601326619,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t30350 : CornerProof.Search := .done
def c30351 : Cut := ⟨30351,[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f30351 : AnnotatedLeaf := [⟨⟨26576237274899228,[0, 6, 2, 10, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6163019214511283,[0, 9, 6, 2, 7, 10, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨11784103496983600,[0, 9, 6, 2, 7, 10, 3, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨27534234051533823,[0, 9, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t30351 : CornerProof.Search := .done
def c30361 : Cut := ⟨30361,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(0,1359848396685639),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-10763603109415486,-4305441243766195),(0,1359848396685639),(-6458161865649292,-4305441243766195)]⟩
def f30361 : AnnotatedLeaf := [⟨⟨15685716701722780,[0, 9, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15589486378958513,[0, 9, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17883339725100236,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22899051232146405,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t30361 : CornerProof.Search := .done
def c30362 : Cut := ⟨30362,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]⟩
def f30362 : AnnotatedLeaf := [⟨⟨33293513447426345,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13800964797296652,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11309560513068367,[0, 9, 2, 7, 10, 1, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨13653555280136570,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩]
def t30362 : CornerProof.Search := .done
def c30364 : Cut := ⟨30364,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-12753598228410552,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195)]⟩
def f30364 : AnnotatedLeaf := [⟨⟨21941252518938572,[0, 9, 2, 7, 10, 1, 8, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨26901562683963558,[0, 9, 6, 2, 10, 11]⟩,(.rotate 4 .terminal)⟩,⟨⟨12394682870935056,[0, 9, 6, 2, 7, 10, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10820095964090748,[0, 9, 6, 2, 7, 10, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t30364 : CornerProof.Search := .done
def c30372 : Cut := ⟨30372,[(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f30372 : AnnotatedLeaf := [⟨⟨9586445177169169,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7840648200337059,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25063643558820033,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29566857101601674,[0, 9, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t30372 : CornerProof.Search := .done
def c30374 : Cut := ⟨30374,[(14148475504056880,16506554754733027),(374934600857507334,389083076361564214),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]⟩
def f30374 : AnnotatedLeaf := [⟨⟨13256833188961503,[0, 9, 6, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32332509274088987,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5565547698928518,[0, 9, 2, 10, 1, 8, 5]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20902703875948926,[0, 9, 2, 3, 1, 11, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩]
def t30374 : CornerProof.Search := .done
def c30377 : Cut := ⟨30377,[(66026219018932111,67205258644270184),(341331971535372243,343100530973379353),(0,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(10878787173485113,13598483966856391),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f30377 : AnnotatedLeaf := [⟨⟨20655023550554088,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23737280362112616,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15825826496376444,[2, 7, 10, 1, 4, 5, 0, 9, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨11839463628884786,[0, 9, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t30377 : CornerProof.Search := .done
def c30381 : Cut := ⟨30381,[(66026219018932111,70742377520284405),(339563412097365133,360786125353450453),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(-12379617153625884,-8610882487532389),(2719696793371278,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]⟩
def f30381 : AnnotatedLeaf := [⟨⟨11088501577560465,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19569038867064864,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30841627781553875,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10558425811748731,[0, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t30381 : CornerProof.Search := .done
def c30391 : Cut := ⟨30391,[(68384298269608258,69563337894946331),(346637649849393573,353711887601422013),(3537118876014220,10611356628042660),(14881690285227424,16318180760227669),(-12378143575827809,-11839963420357035),(12238635570170752,12918559768513571),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f30391 : AnnotatedLeaf := [⟨⟨21540437578363403,[0, 9, 6, 2, 7, 3, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6517635033234059,[0, 9, 6, 2, 7, 10, 11]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨34482502083692184,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9517019342638288,[0, 9, 2, 7, 10, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t30391 : CornerProof.Search := .done
def cuts : List Cut := [c30293,c30319,c30324,c30329,c30337,c30342,c30346,c30347,c30350,c30351,c30361,c30362,c30364,c30372,c30374,c30377,c30381,c30391]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30293,t30293,c30293.box),(f30319,t30319,c30319.box),(f30324,t30324,c30324.box),(f30329,t30329,c30329.box),(f30337,t30337,c30337.box),(f30342,t30342,c30342.box),(f30346,t30346,c30346.box),(f30347,t30347,c30347.box),(f30350,t30350,c30350.box),(f30351,t30351,c30351.box),(f30361,t30361,c30361.box),(f30362,t30362,c30362.box),(f30364,t30364,c30364.box),(f30372,t30372,c30372.box),(f30374,t30374,c30374.box),(f30377,t30377,c30377.box),(f30381,t30381,c30381.box),(f30391,t30391,c30391.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30293 : FifthStrict.CornerKernel.rawCheck f30293 t30293 c30293.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30293 : StrictCut c30293 := physical c30293 f30293 t30293 check30293
theorem check30319 : FifthStrict.CornerKernel.rawCheck f30319 t30319 c30319.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30319 : StrictCut c30319 := physical c30319 f30319 t30319 check30319
theorem check30324 : FifthStrict.CornerKernel.rawCheck f30324 t30324 c30324.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30324 : StrictCut c30324 := physical c30324 f30324 t30324 check30324
theorem check30329 : FifthStrict.CornerKernel.rawCheck f30329 t30329 c30329.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30329 : StrictCut c30329 := physical c30329 f30329 t30329 check30329
theorem check30337 : FifthStrict.CornerKernel.rawCheck f30337 t30337 c30337.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30337 : StrictCut c30337 := physical c30337 f30337 t30337 check30337
theorem check30342 : FifthStrict.CornerKernel.rawCheck f30342 t30342 c30342.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30342 : StrictCut c30342 := physical c30342 f30342 t30342 check30342
theorem check30346 : FifthStrict.CornerKernel.rawCheck f30346 t30346 c30346.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30346 : StrictCut c30346 := physical c30346 f30346 t30346 check30346
theorem check30347 : FifthStrict.CornerKernel.rawCheck f30347 t30347 c30347.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30347 : StrictCut c30347 := physical c30347 f30347 t30347 check30347
theorem check30350 : FifthStrict.CornerKernel.rawCheck f30350 t30350 c30350.box = true := check_of_batch batchCheckOK 8 rfl
theorem area30350 : StrictCut c30350 := physical c30350 f30350 t30350 check30350
theorem check30351 : FifthStrict.CornerKernel.rawCheck f30351 t30351 c30351.box = true := check_of_batch batchCheckOK 9 rfl
theorem area30351 : StrictCut c30351 := physical c30351 f30351 t30351 check30351
theorem check30361 : FifthStrict.CornerKernel.rawCheck f30361 t30361 c30361.box = true := check_of_batch batchCheckOK 10 rfl
theorem area30361 : StrictCut c30361 := physical c30361 f30361 t30361 check30361
theorem check30362 : FifthStrict.CornerKernel.rawCheck f30362 t30362 c30362.box = true := check_of_batch batchCheckOK 11 rfl
theorem area30362 : StrictCut c30362 := physical c30362 f30362 t30362 check30362
theorem check30364 : FifthStrict.CornerKernel.rawCheck f30364 t30364 c30364.box = true := check_of_batch batchCheckOK 12 rfl
theorem area30364 : StrictCut c30364 := physical c30364 f30364 t30364 check30364
theorem check30372 : FifthStrict.CornerKernel.rawCheck f30372 t30372 c30372.box = true := check_of_batch batchCheckOK 13 rfl
theorem area30372 : StrictCut c30372 := physical c30372 f30372 t30372 check30372
theorem check30374 : FifthStrict.CornerKernel.rawCheck f30374 t30374 c30374.box = true := check_of_batch batchCheckOK 14 rfl
theorem area30374 : StrictCut c30374 := physical c30374 f30374 t30374 check30374
theorem check30377 : FifthStrict.CornerKernel.rawCheck f30377 t30377 c30377.box = true := check_of_batch batchCheckOK 15 rfl
theorem area30377 : StrictCut c30377 := physical c30377 f30377 t30377 check30377
theorem check30381 : FifthStrict.CornerKernel.rawCheck f30381 t30381 c30381.box = true := check_of_batch batchCheckOK 16 rfl
theorem area30381 : StrictCut c30381 := physical c30381 f30381 t30381 check30381
theorem check30391 : FifthStrict.CornerKernel.rawCheck f30391 t30391 c30391.box = true := check_of_batch batchCheckOK 17 rfl
theorem area30391 : StrictCut c30391 := physical c30391 f30391 t30391 check30391
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30293
  · exact area30319
  · exact area30324
  · exact area30329
  · exact area30337
  · exact area30342
  · exact area30346
  · exact area30347
  · exact area30350
  · exact area30351
  · exact area30361
  · exact area30362
  · exact area30364
  · exact area30372
  · exact area30374
  · exact area30377
  · exact area30381
  · exact area30391
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0552

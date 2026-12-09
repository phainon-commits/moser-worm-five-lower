import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0680
def c29497 : Cut := ⟨29497,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-2235325285960356),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f29497 : AnnotatedLeaf := [⟨⟨12173450937538553,[9, 2, 1, 8, 5, 0]⟩,.terminal⟩,⟨⟨20530113296556409,[0, 9, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨3491986019033381,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29315329981549121,[2, 10, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6546713803250471,[2, 10, 1, 11, 5, 0, 9]⟩,(.rotate 5 .terminal)⟩]
def t29497 : CornerProof.Search := .done
def c29498 : Cut := ⟨29498,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-679924198342820,0),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-2284225010426375),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f29498 : AnnotatedLeaf := [⟨⟨12173450937538553,[9, 2, 1, 8, 5, 0]⟩,.terminal⟩,⟨⟨20530113296556409,[0, 9, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨3491986019033381,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29315329981549121,[2, 10, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6546713803250471,[2, 10, 1, 11, 5, 0, 9]⟩,(.rotate 5 .terminal)⟩]
def t29498 : CornerProof.Search := .done
def c29502 : Cut := ⟨29502,[(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-3229080932824647,-1131096700524639),(-3399620991714099,-2719696793371279),(-538180155470775,0)]⟩
def f29502 : AnnotatedLeaf := [⟨⟨5463790780338115,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨31145192477207614,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14588826476252712,[4, 12, 0, 6, 2, 10, 1, 8]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6856286204460622,[0, 9, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨14003498099668871,[2, 7, 10, 1, 11, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t29502 : CornerProof.Search := .done
def c29503 : Cut := ⟨29503,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-3229080932824647,-1076360310941549),(-3399620991714099,-2719696793371279),(-538180155470775,0)]⟩
def f29503 : AnnotatedLeaf := [⟨⟨5463790780338115,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨31145192477207614,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14588826476252712,[4, 12, 0, 6, 2, 10, 1, 8]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6856286204460622,[0, 9, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨14003498099668871,[2, 7, 10, 1, 11, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t29503 : CornerProof.Search := .done
def c29504 : Cut := ⟨29504,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-3229080932824647,-1076360310941549),(-4079545190056918,-3399620991714099),(-538180155470775,0)]⟩
def f29504 : AnnotatedLeaf := [⟨⟨5278230076320485,[2, 7, 10, 1, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5455946224899385,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10220578738070323,[2, 7, 1, 3, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨27490194134916738,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨23612644863721003,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t29504 : CornerProof.Search := .done
def c29505 : Cut := ⟨29505,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-9518938776799475,-6799241983428197),(-3229080932824647,-1076360310941549),(-3399620991714099,-2719696793371279),(-538180155470775,0)]⟩
def f29505 : AnnotatedLeaf := [⟨⟨6802828823512589,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨15889808291730357,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4757374579311687,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26787427922692445,[2, 7, 10, 1, 8, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨17820154420680856,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t29505 : CornerProof.Search := .done
def c29510 : Cut := ⟨29510,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-3229080932824647,-1076360310941549),(-4079545190056918,-3399620991714099),(-1076360310941549,-538180155470775)]⟩
def f29510 : AnnotatedLeaf := [⟨⟨24182936525043121,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6125695686679970,[0, 9, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨19094741424551267,[4, 0, 9, 6, 2, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13305847759926571,[9, 6, 2, 1, 8, 4, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9348372641727005,[4, 0, 9, 6, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t29510 : CornerProof.Search := .done
def c29512 : Cut := ⟨29512,[(60131020892241743,61310060517579817),(334257733783343802,337794852659358022),(2652839157010665,3537118876014220),(-1359848396685640,-1019886297514230),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2039772595028460,-1699810495857050),(-1076360310941549,-538180155470775)]⟩
def f29512 : AnnotatedLeaf := [⟨⟨2253409147990491,[0, 2, 7, 10, 1, 8, 4, 12]⟩,.terminal⟩,⟨⟨33026874480809752,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨21185157466844211,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.rotate 8 .terminal)⟩,⟨⟨7321779480068449,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨8270373462215031,[0, 9, 2, 7, 1, 3, 4, 12]⟩,(.rotate 7 .terminal)⟩]
def t29512 : CornerProof.Search := .done
def c29514 : Cut := ⟨29514,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(2652839157010665,3537118876014220),(-1019886297514230,-679924198342820),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f29514 : AnnotatedLeaf := [⟨⟨2253409147990491,[0, 2, 7, 10, 1, 8, 4, 12]⟩,.terminal⟩,⟨⟨33026874480809752,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21185157466844211,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.rotate 8 .terminal)⟩,⟨⟨7321779480068449,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨8270373462215031,[0, 9, 2, 7, 1, 3, 4, 12]⟩,(.rotate 7 .terminal)⟩]
def t29514 : CornerProof.Search := .done
def c29518 : Cut := ⟨29518,[(61310060517579817,62489100142917890),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-3229080932824647,-1076360310941549),(-4079545190056918,-3399620991714099),(-538180155470775,0)]⟩
def f29518 : AnnotatedLeaf := [⟨⟨17321398883547230,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨862593820985661,[2, 1, 3, 4, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨21724302062877891,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨16899393511584506,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨15249905758932646,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t29518 : CornerProof.Search := .done
def c29521 : Cut := ⟨29521,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]⟩
def f29521 : AnnotatedLeaf := [⟨⟨20928297940717664,[4, 0, 9, 6, 2, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8978828450586002,[4, 0, 9, 6, 2, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5416700344537003,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19459037329273632,[0, 9, 2, 7, 1, 11, 3, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨17274729972813633,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t29521 : CornerProof.Search := .done
def c29525 : Cut := ⟨29525,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-10878787173485114,-2719696793371279),(-8610882487532389,-594739602183024),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f29525 : AnnotatedLeaf := [⟨⟨20319829061027404,[9, 2, 1, 8, 5, 12, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨21450353768370571,[9, 6, 2, 7, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨9004939384476774,[9, 2, 7, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2706250774266206,[9, 6, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨18576221049786978,[2, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩]
def t29525 : CornerProof.Search := .done
def c29534 : Cut := ⟨29534,[(60131020892241743,60720540704910780),(332489174345336692,336026293221350912),(3537118876014220,4421398595017775),(-4419507289228328,-4079545190056918),(-2690900777353873,-2421810699618486),(-7479166181771017,-6119317785085377),(-3767261088295421,-2690900777353873),(-1699810495857050,-1359848396685640),(-807270233206162,-538180155470775)]⟩
def f29534 : AnnotatedLeaf := [⟨⟨15441394692555674,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨17766083212568483,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨11889494153174042,[0, 9, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2339504065750165,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24621117913879569,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t29534 : CornerProof.Search := .done
def c29537 : Cut := ⟨29537,[(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2172137981748497),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f29537 : AnnotatedLeaf := [⟨⟨12915646678145002,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21732153724830338,[2, 7, 1, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6174268131679564,[0, 9, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨12633690789051737,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18601834714221294,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t29537 : CornerProof.Search := .done
def c29538 : Cut := ⟨29538,[(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]⟩
def f29538 : AnnotatedLeaf := [⟨⟨7251473245853613,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8622060637980304,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17865216663738945,[2, 7, 10, 1, 3, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨3309546351050107,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨35009297139304966,[2, 7, 10, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t29538 : CornerProof.Search := .done
def c29539 : Cut := ⟨29539,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,4421398595017775),(-4759469388399738,-4079545190056918),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2208560213230908),(-2039772595028460,-1699810495857050),(-538180155470775,0)]⟩
def f29539 : AnnotatedLeaf := [⟨⟨31973661294748330,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10098407701649217,[2, 7, 10, 1, 8, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15304075647069656,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨84178978560158,[0, 9, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨14597270415900573,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t29539 : CornerProof.Search := .done
def c29542 : Cut := ⟨29542,[(60131020892241743,61310060517579817),(332489174345336692,337794852659358022),(3537118876014220,4421398595017775),(-4419507289228328,-4079545190056918),(-3229080932824647,-2690900777353873),(-8159090380113836,-6119317785085377),(-4305441243766195,-3229080932824647),(-2719696793371279,-2379734694199870),(-538180155470775,0)]⟩
def f29542 : AnnotatedLeaf := [⟨⟨10009858698212577,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨5150625732996915,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.rotate 9 .terminal)⟩,⟨⟨1957109690400818,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 9 .terminal)⟩,⟨⟨20748185228618656,[0, 9, 6, 2, 1, 8, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨34191814687698967,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.rotate 6 .terminal)⟩]
def t29542 : CornerProof.Search := .done
def c29548 : Cut := ⟨29548,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-679924198342820,0),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f29548 : AnnotatedLeaf := [⟨⟨4132362793997169,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8630732553249986,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7055148439787200,[2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨38268528842972525,[2, 7, 10, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13970821407921053,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t29548 : CornerProof.Search := .done
def cuts : List Cut := [c29497,c29498,c29502,c29503,c29504,c29505,c29510,c29512,c29514,c29518,c29521,c29525,c29534,c29537,c29538,c29539,c29542,c29548]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29497,t29497,c29497.box),(f29498,t29498,c29498.box),(f29502,t29502,c29502.box),(f29503,t29503,c29503.box),(f29504,t29504,c29504.box),(f29505,t29505,c29505.box),(f29510,t29510,c29510.box),(f29512,t29512,c29512.box),(f29514,t29514,c29514.box),(f29518,t29518,c29518.box),(f29521,t29521,c29521.box),(f29525,t29525,c29525.box),(f29534,t29534,c29534.box),(f29537,t29537,c29537.box),(f29538,t29538,c29538.box),(f29539,t29539,c29539.box),(f29542,t29542,c29542.box),(f29548,t29548,c29548.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29497 : FifthStrict.CornerKernel.rawCheck f29497 t29497 c29497.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29497 : StrictCut c29497 := physical c29497 f29497 t29497 check29497
theorem check29498 : FifthStrict.CornerKernel.rawCheck f29498 t29498 c29498.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29498 : StrictCut c29498 := physical c29498 f29498 t29498 check29498
theorem check29502 : FifthStrict.CornerKernel.rawCheck f29502 t29502 c29502.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29502 : StrictCut c29502 := physical c29502 f29502 t29502 check29502
theorem check29503 : FifthStrict.CornerKernel.rawCheck f29503 t29503 c29503.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29503 : StrictCut c29503 := physical c29503 f29503 t29503 check29503
theorem check29504 : FifthStrict.CornerKernel.rawCheck f29504 t29504 c29504.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29504 : StrictCut c29504 := physical c29504 f29504 t29504 check29504
theorem check29505 : FifthStrict.CornerKernel.rawCheck f29505 t29505 c29505.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29505 : StrictCut c29505 := physical c29505 f29505 t29505 check29505
theorem check29510 : FifthStrict.CornerKernel.rawCheck f29510 t29510 c29510.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29510 : StrictCut c29510 := physical c29510 f29510 t29510 check29510
theorem check29512 : FifthStrict.CornerKernel.rawCheck f29512 t29512 c29512.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29512 : StrictCut c29512 := physical c29512 f29512 t29512 check29512
theorem check29514 : FifthStrict.CornerKernel.rawCheck f29514 t29514 c29514.box = true := check_of_batch batchCheckOK 8 rfl
theorem area29514 : StrictCut c29514 := physical c29514 f29514 t29514 check29514
theorem check29518 : FifthStrict.CornerKernel.rawCheck f29518 t29518 c29518.box = true := check_of_batch batchCheckOK 9 rfl
theorem area29518 : StrictCut c29518 := physical c29518 f29518 t29518 check29518
theorem check29521 : FifthStrict.CornerKernel.rawCheck f29521 t29521 c29521.box = true := check_of_batch batchCheckOK 10 rfl
theorem area29521 : StrictCut c29521 := physical c29521 f29521 t29521 check29521
theorem check29525 : FifthStrict.CornerKernel.rawCheck f29525 t29525 c29525.box = true := check_of_batch batchCheckOK 11 rfl
theorem area29525 : StrictCut c29525 := physical c29525 f29525 t29525 check29525
theorem check29534 : FifthStrict.CornerKernel.rawCheck f29534 t29534 c29534.box = true := check_of_batch batchCheckOK 12 rfl
theorem area29534 : StrictCut c29534 := physical c29534 f29534 t29534 check29534
theorem check29537 : FifthStrict.CornerKernel.rawCheck f29537 t29537 c29537.box = true := check_of_batch batchCheckOK 13 rfl
theorem area29537 : StrictCut c29537 := physical c29537 f29537 t29537 check29537
theorem check29538 : FifthStrict.CornerKernel.rawCheck f29538 t29538 c29538.box = true := check_of_batch batchCheckOK 14 rfl
theorem area29538 : StrictCut c29538 := physical c29538 f29538 t29538 check29538
theorem check29539 : FifthStrict.CornerKernel.rawCheck f29539 t29539 c29539.box = true := check_of_batch batchCheckOK 15 rfl
theorem area29539 : StrictCut c29539 := physical c29539 f29539 t29539 check29539
theorem check29542 : FifthStrict.CornerKernel.rawCheck f29542 t29542 c29542.box = true := check_of_batch batchCheckOK 16 rfl
theorem area29542 : StrictCut c29542 := physical c29542 f29542 t29542 check29542
theorem check29548 : FifthStrict.CornerKernel.rawCheck f29548 t29548 c29548.box = true := check_of_batch batchCheckOK 17 rfl
theorem area29548 : StrictCut c29548 := physical c29548 f29548 t29548 check29548
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29497
  · exact area29498
  · exact area29502
  · exact area29503
  · exact area29504
  · exact area29505
  · exact area29510
  · exact area29512
  · exact area29514
  · exact area29518
  · exact area29521
  · exact area29525
  · exact area29534
  · exact area29537
  · exact area29538
  · exact area29539
  · exact area29542
  · exact area29548
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0680

import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0636
def c15471 : Cut := ⟨15471,[(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(0,10611356628042660),(-4079545190056918,-2719696793371279),(-8610882487532389,-8072702332061615),(-5439393586742557,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f15471 : AnnotatedLeaf := [⟨⟨9611753182901329,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20644179191525935,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨624242647937374,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨26129553887430973,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15047865128132322,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩]
def t15471 : CornerProof.Search := .done
def c15525 : Cut := ⟨15525,[(56593902016227524,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f15525 : AnnotatedLeaf := [⟨⟨3481907755700860,[5, 3, 11, 4, 0, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨23154582664757239,[0, 9, 2, 10, 11, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨3208888233247397,[0, 9, 8, 5, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨8519726964943430,[0, 8, 5, 10, 11, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨33692488419279008,[0, 9, 8, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩]
def t15525 : CornerProof.Search := .done
def c15529 : Cut := ⟨15529,[(56593902016227524,61310060517579817),(84890853024341283,91965090776369723),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-5381801554707744,-4843621399236970),(0,5439393586742556),(-7534522176590841,-6996342021120067),(1359848396685639,4079545190056917),(-2152720621883098,0)]⟩
def f15529 : AnnotatedLeaf := [⟨⟨22617394021780427,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24878874484994295,[0, 9, 2, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10048500015360980,[0, 2, 10, 1, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨990116594250185,[0, 8, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨13522708921542046,[0, 9, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t15529 : CornerProof.Search := .done
def c15593 : Cut := ⟨15593,[(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-16145404664123229,-15069044353181680),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f15593 : AnnotatedLeaf := [⟨⟨895236486683000,[4, 7, 8, 10, 1]⟩,.terminal⟩,⟨⟨483136007903547,[0, 9, 8, 2, 10, 1, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8007635693739651,[4, 8, 2, 10, 1, 11, 6, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨44107032509556566,[8, 2, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18564553340045169,[4, 9, 8, 2, 5, 10, 1, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t15593 : CornerProof.Search := .done
def c15701 : Cut := ⟨15701,[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(0,3537118876014220),(-6799241983428197,-6119317785085377),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-538180155470775,0)]⟩
def f15701 : AnnotatedLeaf := [⟨⟨22317202589421578,[9, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3347204658500644,[2, 10, 1, 5, 0]⟩,.terminal⟩,⟨⟨2892161240381505,[0, 2, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25057283107051899,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18443742442572307,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t15701 : CornerProof.Search := .done
def c15702 : Cut := ⟨15702,[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(0,7074237752028440),(-6799241983428197,-6119317785085377),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,-284256399840520),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f15702 : AnnotatedLeaf := [⟨⟨22317202589421578,[9, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3347204658500644,[2, 10, 1, 5, 0]⟩,.terminal⟩,⟨⟨2892161240381505,[0, 2, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25057283107051899,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18443742442572307,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t15702 : CornerProof.Search := .done
def c15704 : Cut := ⟨15704,[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-538180155470775,0)]⟩
def f15704 : AnnotatedLeaf := [⟨⟨22317202589421578,[9, 2, 1, 11, 5, 12]⟩,.terminal⟩,⟨⟨3347204658500644,[2, 10, 1, 5, 0]⟩,.terminal⟩,⟨⟨2892161240381505,[0, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨25057283107051899,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18443742442572307,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t15704 : CornerProof.Search := .done
def c15709 : Cut := ⟨15709,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(-6799241983428197,-6119317785085377),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f15709 : AnnotatedLeaf := [⟨⟨26737336320350873,[0, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨457828372071110,[9, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11042326855128179,[9, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20676330548765539,[0, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13143771941612233,[0, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t15709 : CornerProof.Search := .done
def c15715 : Cut := ⟨15715,[(61310060517579817,63668139768255964),(205152894808824767,206921454246831877),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5398397859766558),(8159090380113834,9518938776799473),(-9319760598095551,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f15715 : AnnotatedLeaf := [⟨⟨18421843941993243,[2, 10, 1, 11, 6, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19635310183879262,[8, 10, 1, 11, 4, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨829597063375628,[2, 10, 1, 11, 6, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15204478129589918,[0, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17966364719089883,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩]
def t15715 : CornerProof.Search := .done
def c15718 : Cut := ⟨15718,[(61310060517579817,63668139768255964),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-9482222370189404,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f15718 : AnnotatedLeaf := [⟨⟨18421843941993243,[2, 10, 1, 11, 6, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19635310183879262,[8, 10, 1, 11, 4, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨829597063375628,[2, 10, 1, 11, 6, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15204478129589918,[0, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17966364719089883,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩]
def t15718 : CornerProof.Search := .done
def c15719 : Cut := ⟨15719,[(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,14278408165199210),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f15719 : AnnotatedLeaf := [⟨⟨21011880837679701,[0, 9, 2, 10, 1, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨3667469603508734,[0, 9, 2, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12033149601766787,[0, 9, 7, 8, 1, 3, 6, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8796190038962182,[0, 2, 10, 1, 3, 6, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26548903956010530,[0, 9, 7, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t15719 : CornerProof.Search := .done
def c15722 : Cut := ⟨15722,[(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f15722 : AnnotatedLeaf := [⟨⟨21011880837679701,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3667469603508734,[0, 9, 2, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12033149601766787,[0, 9, 7, 8, 1, 3, 6, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8796190038962182,[0, 2, 10, 1, 3, 6, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26548903956010530,[0, 9, 7, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩]
def t15722 : CornerProof.Search := .done
def c15729 : Cut := ⟨15729,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-9655564838982984,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f15729 : AnnotatedLeaf := [⟨⟨18421843941993243,[2, 10, 1, 11, 6, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19635310183879262,[8, 10, 1, 11, 4, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨829597063375628,[2, 10, 1, 11, 6, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15204478129589918,[0, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17966364719089883,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩]
def t15729 : CornerProof.Search := .done
def c15745 : Cut := ⟨15745,[(63668139768255964,66026219018932111),(215764251436867428,219301370312881648),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f15745 : AnnotatedLeaf := [⟨⟨12536628056961143,[0, 9, 7, 8, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨10489152162856458,[0, 9, 7, 8, 1, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨16007837133444816,[0, 9, 7, 2, 10, 3, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨27082641427069800,[0, 9, 7, 2, 10, 1, 11, 6, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨5941335257595716,[0, 9, 2, 1, 11, 5, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t15745 : CornerProof.Search := .done
def c15764 : Cut := ⟨15764,[(66026219018932111,70742377520284405),(208247873825337209,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f15764 : AnnotatedLeaf := [⟨⟨4199602973386088,[0, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3832454327977652,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨44085823321471995,[0, 9, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3017704661440291,[0, 9, 8, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16922008753651907,[0, 8, 1, 11, 6, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t15764 : CornerProof.Search := .done
def c15851 : Cut := ⟨15851,[(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(0,2719696793371278),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f15851 : AnnotatedLeaf := [⟨⟨35176639660473383,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18420834324621333,[0, 6, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨4943743264424848,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3783227249694373,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨9733149538713996,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t15851 : CornerProof.Search := .done
def c15867 : Cut := ⟨15867,[(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(1019886297514229,1359848396685639),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-4305441243766195,-2562520085512137),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f15867 : AnnotatedLeaf := [⟨⟨6426661894842272,[0, 9, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨25152400669543839,[0, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19944933307088953,[0, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13946698773169269,[0, 9, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6586899393283600,[0, 9, 2, 7, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t15867 : CornerProof.Search := .done
def c15878 : Cut := ⟨15878,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f15878 : AnnotatedLeaf := [⟨⟨18637990332605765,[0, 9, 6, 2, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10325667533215237,[0, 9, 6, 2, 1, 11, 3, 8, 4, 5]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨30925132444980668,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11500941015262273,[0, 9, 6, 2, 1, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨667862711863991,[0, 9, 6, 2, 7, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t15878 : CornerProof.Search := .done
def cuts : List Cut := [c15471,c15525,c15529,c15593,c15701,c15702,c15704,c15709,c15715,c15718,c15719,c15722,c15729,c15745,c15764,c15851,c15867,c15878]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f15471,t15471,c15471.box),(f15525,t15525,c15525.box),(f15529,t15529,c15529.box),(f15593,t15593,c15593.box),(f15701,t15701,c15701.box),(f15702,t15702,c15702.box),(f15704,t15704,c15704.box),(f15709,t15709,c15709.box),(f15715,t15715,c15715.box),(f15718,t15718,c15718.box),(f15719,t15719,c15719.box),(f15722,t15722,c15722.box),(f15729,t15729,c15729.box),(f15745,t15745,c15745.box),(f15764,t15764,c15764.box),(f15851,t15851,c15851.box),(f15867,t15867,c15867.box),(f15878,t15878,c15878.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check15471 : FifthStrict.CornerKernel.rawCheck f15471 t15471 c15471.box = true := check_of_batch batchCheckOK 0 rfl
theorem area15471 : StrictCut c15471 := physical c15471 f15471 t15471 check15471
theorem check15525 : FifthStrict.CornerKernel.rawCheck f15525 t15525 c15525.box = true := check_of_batch batchCheckOK 1 rfl
theorem area15525 : StrictCut c15525 := physical c15525 f15525 t15525 check15525
theorem check15529 : FifthStrict.CornerKernel.rawCheck f15529 t15529 c15529.box = true := check_of_batch batchCheckOK 2 rfl
theorem area15529 : StrictCut c15529 := physical c15529 f15529 t15529 check15529
theorem check15593 : FifthStrict.CornerKernel.rawCheck f15593 t15593 c15593.box = true := check_of_batch batchCheckOK 3 rfl
theorem area15593 : StrictCut c15593 := physical c15593 f15593 t15593 check15593
theorem check15701 : FifthStrict.CornerKernel.rawCheck f15701 t15701 c15701.box = true := check_of_batch batchCheckOK 4 rfl
theorem area15701 : StrictCut c15701 := physical c15701 f15701 t15701 check15701
theorem check15702 : FifthStrict.CornerKernel.rawCheck f15702 t15702 c15702.box = true := check_of_batch batchCheckOK 5 rfl
theorem area15702 : StrictCut c15702 := physical c15702 f15702 t15702 check15702
theorem check15704 : FifthStrict.CornerKernel.rawCheck f15704 t15704 c15704.box = true := check_of_batch batchCheckOK 6 rfl
theorem area15704 : StrictCut c15704 := physical c15704 f15704 t15704 check15704
theorem check15709 : FifthStrict.CornerKernel.rawCheck f15709 t15709 c15709.box = true := check_of_batch batchCheckOK 7 rfl
theorem area15709 : StrictCut c15709 := physical c15709 f15709 t15709 check15709
theorem check15715 : FifthStrict.CornerKernel.rawCheck f15715 t15715 c15715.box = true := check_of_batch batchCheckOK 8 rfl
theorem area15715 : StrictCut c15715 := physical c15715 f15715 t15715 check15715
theorem check15718 : FifthStrict.CornerKernel.rawCheck f15718 t15718 c15718.box = true := check_of_batch batchCheckOK 9 rfl
theorem area15718 : StrictCut c15718 := physical c15718 f15718 t15718 check15718
theorem check15719 : FifthStrict.CornerKernel.rawCheck f15719 t15719 c15719.box = true := check_of_batch batchCheckOK 10 rfl
theorem area15719 : StrictCut c15719 := physical c15719 f15719 t15719 check15719
theorem check15722 : FifthStrict.CornerKernel.rawCheck f15722 t15722 c15722.box = true := check_of_batch batchCheckOK 11 rfl
theorem area15722 : StrictCut c15722 := physical c15722 f15722 t15722 check15722
theorem check15729 : FifthStrict.CornerKernel.rawCheck f15729 t15729 c15729.box = true := check_of_batch batchCheckOK 12 rfl
theorem area15729 : StrictCut c15729 := physical c15729 f15729 t15729 check15729
theorem check15745 : FifthStrict.CornerKernel.rawCheck f15745 t15745 c15745.box = true := check_of_batch batchCheckOK 13 rfl
theorem area15745 : StrictCut c15745 := physical c15745 f15745 t15745 check15745
theorem check15764 : FifthStrict.CornerKernel.rawCheck f15764 t15764 c15764.box = true := check_of_batch batchCheckOK 14 rfl
theorem area15764 : StrictCut c15764 := physical c15764 f15764 t15764 check15764
theorem check15851 : FifthStrict.CornerKernel.rawCheck f15851 t15851 c15851.box = true := check_of_batch batchCheckOK 15 rfl
theorem area15851 : StrictCut c15851 := physical c15851 f15851 t15851 check15851
theorem check15867 : FifthStrict.CornerKernel.rawCheck f15867 t15867 c15867.box = true := check_of_batch batchCheckOK 16 rfl
theorem area15867 : StrictCut c15867 := physical c15867 f15867 t15867 check15867
theorem check15878 : FifthStrict.CornerKernel.rawCheck f15878 t15878 c15878.box = true := check_of_batch batchCheckOK 17 rfl
theorem area15878 : StrictCut c15878 := physical c15878 f15878 t15878 check15878
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area15471
  · exact area15525
  · exact area15529
  · exact area15593
  · exact area15701
  · exact area15702
  · exact area15704
  · exact area15709
  · exact area15715
  · exact area15718
  · exact area15719
  · exact area15722
  · exact area15729
  · exact area15745
  · exact area15764
  · exact area15851
  · exact area15867
  · exact area15878
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0636

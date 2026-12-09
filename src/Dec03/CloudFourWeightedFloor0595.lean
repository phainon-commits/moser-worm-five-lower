import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0595
def c35275 : Cut := ⟨35275,[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(6189958033024885,7074237752028440),(679924198342819,1019886297514229),(-9418152720738551,-9149062643003164),(-2889677842956984,-2719696793371279),(-10763603109415486,-10494513031680099),(0,679924198342819),(-2690900777353873,-2152720621883098)]⟩
def f35275 : AnnotatedLeaf := [⟨⟨2013245870805689,[0, 9, 6, 2, 1, 11, 8, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨35893862688944484,[0, 9, 6, 2, 10, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7942608398864034,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 3 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨26207877079313727,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t35275 : CornerProof.Search := .done
def c35280 : Cut := ⟨35280,[(0,4716158501352293),(431528502873734856,438602740625763297),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(8610882487532388,11090983096983944),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]⟩
def f35280 : AnnotatedLeaf := [⟨⟨318895998504026,[8, 11, 2, 6, 12, 1, 7]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨15959912852629289,[0, 6, 12, 1, 9, 4, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨46303020257894925,[0, 6, 12, 1, 9, 7, 8, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨9475764928899694,[8, 11, 2, 6, 12, 1, 9]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩]
def t35280 : CornerProof.Search := .done
def c35314 : Cut := ⟨35314,[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-11418325614603503,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(9518938776799473,9858900875970883),(-4305441243766195,-2152720621883098)]⟩
def f35314 : AnnotatedLeaf := [⟨⟨16743297273705273,[0, 2, 7, 10, 11, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23508065708430654,[0, 6, 2, 7, 10, 11, 1, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4762900171789772,[0, 2, 7, 10, 11, 8, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨27043330884002236,[0, 6, 2, 7, 10, 11, 1, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t35314 : CornerProof.Search := .done
def c35316 : Cut := ⟨35316,[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(15120575620981963,16318180760227669),(-11191061007039461,-10763603109415486),(13598483966856391,16094733043419817),(-12902746639429957,-10763603109415486),(5439393586742556,6799241983428195),(-7534522176590841,-6458161865649292)]⟩
def f35316 : AnnotatedLeaf := [⟨⟨3574203229427498,[2, 7, 12, 9, 1, 8, 10, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨26140999057192839,[0, 2, 7, 12, 9, 1, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22240695655124590,[2, 7, 12, 9, 1, 0, 11, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨20101696096183007,[0, 11, 2, 7, 12, 9, 1, 5]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩]
def t35316 : CornerProof.Search := .done
def c2421 : Cut := ⟨2421,[(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-14166298888739175,-12916323731298583),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)]⟩
def f2421 : AnnotatedLeaf := [⟨⟨3004811687387166,[4, 9, 5, 6, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8877290221329713,[4, 9, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨33532110624862326,[4, 9, 5, 6, 10, 1, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨280649629028545,[4, 9, 5, 1, 7]⟩,.terminal⟩,⟨⟨26362731875320184,[4, 8, 5, 6, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩]
def t2421 : CornerProof.Search := .done
def c2439 : Cut := ⟨2439,[(66026219018932111,68384298269608258),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f2439 : AnnotatedLeaf := [⟨⟨1737329993359871,[0, 9, 5, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨23697522656659783,[0, 5, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5212090572480892,[0, 5, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3098868248712091,[0, 9, 5, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨38311782566715296,[0, 9, 5, 10, 11, 7]⟩,(.rotate 3 .terminal)⟩]
def t2439 : CornerProof.Search := .done
def c2455 : Cut := ⟨2455,[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8072702332061615,-7534522176590841),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def f2455 : AnnotatedLeaf := [⟨⟨2595477355527640,[5, 12, 1, 4, 0, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨33523789125672450,[5, 12, 1, 7, 0, 11]⟩,(.rotate 3 .terminal)⟩,⟨⟨5705966908890981,[0, 2, 12, 1, 7, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3531529713431921,[0, 5, 12, 3, 7, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨26700830934404942,[0, 5, 1, 7, 10]⟩,.terminal⟩]
def t2455 : CornerProof.Search := .done
def c2472 : Cut := ⟨2472,[(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f2472 : AnnotatedLeaf := [⟨⟨5534283638257718,[7, 0, 8, 5, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12298985858818947,[7, 0, 8, 10, 1, 6, 4]⟩,.terminal⟩,⟨⟨39031806545924245,[7, 12, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3833988149756798,[9, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨11358529845170226,[9, 8, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t2472 : CornerProof.Search := .done
def c2494 : Cut := ⟨2494,[(0,589519812669036),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]⟩
def f2494 : AnnotatedLeaf := [⟨⟨8784323747287394,[9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨9754857897724238,[7, 12, 9, 2, 5, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨19042787125711128,[9, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨9289350491971693,[7, 12, 9, 5, 10, 1, 6, 4]⟩,.terminal⟩,⟨⟨25186274775233481,[9, 8, 5, 3, 1, 6, 4, 7, 12]⟩,(.rotate 7 .terminal)⟩]
def t2494 : CornerProof.Search := .done
def c2553 : Cut := ⟨2553,[(4716158501352293,9432317002704587),(113187804032455044,141484755040568805),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f2553 : AnnotatedLeaf := [⟨⟨982973308780423,[4, 11, 8, 12, 1]⟩,.terminal⟩,⟨⟨982356856063429,[2, 3, 12, 1, 6, 4, 11]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨30747563510066387,[4, 11, 0, 2, 3, 12, 1, 9]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨24867164261272003,[4, 11, 0, 2, 12, 1, 9]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨14477536101745691,[4, 11, 2, 12, 1]⟩,.terminal⟩]
def t2553 : CornerProof.Search := .done
def c2562 : Cut := ⟨2562,[(58951981266903670,60131020892241743),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-9518938776799475,-6799241983428197),(-4305441243766195,-2398287858332772),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f2562 : AnnotatedLeaf := [⟨⟨3569764625749950,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13325015237361695,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9791229328602852,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29443125853957643,[2, 7, 10, 1, 8, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15928458992255793,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t2562 : CornerProof.Search := .done
def c2563 : Cut := ⟨2563,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-3399620991714099,-2719696793371279),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]⟩
def f2563 : AnnotatedLeaf := [⟨⟨825404606784311,[2, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13690409627320017,[2, 7, 10, 1, 3, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13519531384298225,[2, 7, 10, 1, 11, 8, 4, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16361213250795531,[2, 10, 1, 8, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27661035168729850,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t2563 : CornerProof.Search := .done
def c2566 : Cut := ⟨2566,[(58951981266903670,60131020892241743),(332489174345336692,339563412097365133),(4421398595017775,5305678314021330),(-6799241983428197,-6119317785085377),(-2690900777353873,-2152720621883098),(-10878787173485114,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f2566 : AnnotatedLeaf := [⟨⟨5227506208633890,[5, 0, 9, 6, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨838216807279413,[0, 9, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21512827969119002,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18935409185983408,[0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25543633866912221,[4, 0, 9, 6, 2, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t2566 : CornerProof.Search := .done
def c2578 : Cut := ⟨2578,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(4421398595017775,5305678314021330),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-1019886297514230),(-538180155470775,-269090077735388)]⟩
def f2578 : AnnotatedLeaf := [⟨⟨993667521420448,[0, 9, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8945186498257137,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨21008356614833137,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨18157101603044580,[0, 9, 2, 7, 10, 1, 11, 5, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨22953281800372631,[2, 10, 1, 11, 8, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t2578 : CornerProof.Search := .done
def c2599 : Cut := ⟨2599,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(538180155470774,1076360310941548)]⟩
def f2599 : AnnotatedLeaf := [⟨⟨2238323384037169,[12, 0, 6, 2, 1, 11, 8, 5]⟩,.terminal⟩,⟨⟨13168338163691275,[12, 0, 6, 2, 7, 1, 11, 5]⟩,.terminal⟩,⟨⟨17088239425978089,[0, 6, 2, 1, 3, 5, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨29323330939237385,[12, 0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨10239362124984016,[12, 0, 6, 2, 7, 1, 5]⟩,.terminal⟩]
def t2599 : CornerProof.Search := .done
def c2600 : Cut := ⟨2600,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-10878787173485114,-6799241983428197),(-3229080932824647,-1076360310941549),(-2039772595028460,-1359848396685640),(0,1076360310941548)]⟩
def f2600 : AnnotatedLeaf := [⟨⟨14007982676095900,[4, 0, 6, 2, 10, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16098753152689946,[0, 2, 7, 10, 1, 11, 8, 4]⟩,.terminal⟩,⟨⟨27754399888452258,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7152018136735384,[0, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨7044440183954446,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩]
def t2600 : CornerProof.Search := .done
def c2618 : Cut := ⟨2618,[(60131020892241743,61310060517579817),(334257733783343802,339563412097365133),(3537118876014220,5305678314021330),(0,679924198342819),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(-2039772595028460,-1359848396685640),(-538180155470775,0)]⟩
def f2618 : AnnotatedLeaf := [⟨⟨4475026985419579,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨28590312886886189,[0, 6, 2, 7, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨11731399708065835,[12, 0, 6, 2, 1, 11, 8, 5]⟩,.terminal⟩,⟨⟨5282320276248539,[2, 7, 10, 1, 8, 5, 12, 0, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨21978534181307791,[2, 7, 1, 11, 5, 12, 0, 6]⟩,(.rotate 5 .terminal)⟩]
def t2618 : CornerProof.Search := .done
def c2622 : Cut := ⟨2622,[(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-3399620991714099,-2039772595028460),(-4305441243766195,-3767261088295421),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f2622 : AnnotatedLeaf := [⟨⟨17383889788465018,[2, 1, 11, 5, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16437931241708738,[0, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19060310072368961,[0, 9, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15943061375686924,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3232401559698293,[0, 2, 7, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t2622 : CornerProof.Search := .done
def cuts : List Cut := [c35275,c35280,c35314,c35316,c2421,c2439,c2455,c2472,c2494,c2553,c2562,c2563,c2566,c2578,c2599,c2600,c2618,c2622]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f35275,t35275,c35275.box),(f35280,t35280,c35280.box),(f35314,t35314,c35314.box),(f35316,t35316,c35316.box),(f2421,t2421,c2421.box),(f2439,t2439,c2439.box),(f2455,t2455,c2455.box),(f2472,t2472,c2472.box),(f2494,t2494,c2494.box),(f2553,t2553,c2553.box),(f2562,t2562,c2562.box),(f2563,t2563,c2563.box),(f2566,t2566,c2566.box),(f2578,t2578,c2578.box),(f2599,t2599,c2599.box),(f2600,t2600,c2600.box),(f2618,t2618,c2618.box),(f2622,t2622,c2622.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check35275 : FifthStrict.CornerKernel.rawCheck f35275 t35275 c35275.box = true := check_of_batch batchCheckOK 0 rfl
theorem area35275 : StrictCut c35275 := physical c35275 f35275 t35275 check35275
theorem check35280 : FifthStrict.CornerKernel.rawCheck f35280 t35280 c35280.box = true := check_of_batch batchCheckOK 1 rfl
theorem area35280 : StrictCut c35280 := physical c35280 f35280 t35280 check35280
theorem check35314 : FifthStrict.CornerKernel.rawCheck f35314 t35314 c35314.box = true := check_of_batch batchCheckOK 2 rfl
theorem area35314 : StrictCut c35314 := physical c35314 f35314 t35314 check35314
theorem check35316 : FifthStrict.CornerKernel.rawCheck f35316 t35316 c35316.box = true := check_of_batch batchCheckOK 3 rfl
theorem area35316 : StrictCut c35316 := physical c35316 f35316 t35316 check35316
theorem check2421 : FifthStrict.CornerKernel.rawCheck f2421 t2421 c2421.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2421 : StrictCut c2421 := physical c2421 f2421 t2421 check2421
theorem check2439 : FifthStrict.CornerKernel.rawCheck f2439 t2439 c2439.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2439 : StrictCut c2439 := physical c2439 f2439 t2439 check2439
theorem check2455 : FifthStrict.CornerKernel.rawCheck f2455 t2455 c2455.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2455 : StrictCut c2455 := physical c2455 f2455 t2455 check2455
theorem check2472 : FifthStrict.CornerKernel.rawCheck f2472 t2472 c2472.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2472 : StrictCut c2472 := physical c2472 f2472 t2472 check2472
theorem check2494 : FifthStrict.CornerKernel.rawCheck f2494 t2494 c2494.box = true := check_of_batch batchCheckOK 8 rfl
theorem area2494 : StrictCut c2494 := physical c2494 f2494 t2494 check2494
theorem check2553 : FifthStrict.CornerKernel.rawCheck f2553 t2553 c2553.box = true := check_of_batch batchCheckOK 9 rfl
theorem area2553 : StrictCut c2553 := physical c2553 f2553 t2553 check2553
theorem check2562 : FifthStrict.CornerKernel.rawCheck f2562 t2562 c2562.box = true := check_of_batch batchCheckOK 10 rfl
theorem area2562 : StrictCut c2562 := physical c2562 f2562 t2562 check2562
theorem check2563 : FifthStrict.CornerKernel.rawCheck f2563 t2563 c2563.box = true := check_of_batch batchCheckOK 11 rfl
theorem area2563 : StrictCut c2563 := physical c2563 f2563 t2563 check2563
theorem check2566 : FifthStrict.CornerKernel.rawCheck f2566 t2566 c2566.box = true := check_of_batch batchCheckOK 12 rfl
theorem area2566 : StrictCut c2566 := physical c2566 f2566 t2566 check2566
theorem check2578 : FifthStrict.CornerKernel.rawCheck f2578 t2578 c2578.box = true := check_of_batch batchCheckOK 13 rfl
theorem area2578 : StrictCut c2578 := physical c2578 f2578 t2578 check2578
theorem check2599 : FifthStrict.CornerKernel.rawCheck f2599 t2599 c2599.box = true := check_of_batch batchCheckOK 14 rfl
theorem area2599 : StrictCut c2599 := physical c2599 f2599 t2599 check2599
theorem check2600 : FifthStrict.CornerKernel.rawCheck f2600 t2600 c2600.box = true := check_of_batch batchCheckOK 15 rfl
theorem area2600 : StrictCut c2600 := physical c2600 f2600 t2600 check2600
theorem check2618 : FifthStrict.CornerKernel.rawCheck f2618 t2618 c2618.box = true := check_of_batch batchCheckOK 16 rfl
theorem area2618 : StrictCut c2618 := physical c2618 f2618 t2618 check2618
theorem check2622 : FifthStrict.CornerKernel.rawCheck f2622 t2622 c2622.box = true := check_of_batch batchCheckOK 17 rfl
theorem area2622 : StrictCut c2622 := physical c2622 f2622 t2622 check2622
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area35275
  · exact area35280
  · exact area35314
  · exact area35316
  · exact area2421
  · exact area2439
  · exact area2455
  · exact area2472
  · exact area2494
  · exact area2553
  · exact area2562
  · exact area2563
  · exact area2566
  · exact area2578
  · exact area2599
  · exact area2600
  · exact area2618
  · exact area2622
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0595

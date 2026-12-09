import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0688
def c30893 : Cut := ⟨30893,[(56593902016227524,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]⟩
def f30893 : AnnotatedLeaf := [⟨⟨12033911466707788,[0, 7, 2, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨600118484805055,[0, 9, 7, 2, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨12841418264187669,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨44966138480989277,[0, 9, 2, 10, 1, 11, 5, 6, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨1616007341238145,[2, 8, 1, 4, 12, 0, 9, 7]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩]
def t30893 : CornerProof.Search := .done
def c30894 : Cut := ⟨30894,[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f30894 : AnnotatedLeaf := [⟨⟨14591254658467776,[0, 2, 10, 3, 6]⟩,.terminal⟩,⟨⟨5482216189900198,[0, 7, 8, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9114425638413041,[0, 2, 10, 1, 6]⟩,.terminal⟩,⟨⟨34585981760704637,[0, 7, 8, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8283715790442282,[0, 8, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t30894 : CornerProof.Search := .done
def c30898 : Cut := ⟨30898,[(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(3537118876014220,5305678314021330),(13598483966856391,19037877553598947),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f30898 : AnnotatedLeaf := [⟨⟨8099392120804076,[0, 8, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨7238349266612995,[2, 10, 1, 6, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3082948930915160,[0, 9, 8, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨49206122821767396,[0, 9, 8, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4430780897828307,[0, 8, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t30898 : CornerProof.Search := .done
def c30901 : Cut := ⟨30901,[(58951981266903670,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-8322085738691539,-6458161865649292),(7479166181771014,8159090380113834),(-9687242798473938,-9149062643003164),(4079545190056917,4759469388399736),(-2690900777353873,-2152720621883098)]⟩
def f30901 : AnnotatedLeaf := [⟨⟨728131466616400,[8, 10, 3, 6, 0, 9, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨326891580869177,[0, 2, 10, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4992138004279711,[0, 7, 8, 10, 11, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨25458408756455403,[0, 7, 8, 10, 1, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨40552024229707242,[0, 7, 8, 10, 11, 6]⟩,(.rotate 3 .terminal)⟩]
def t30901 : CornerProof.Search := .done
def c30902 : Cut := ⟨30902,[(58951981266903670,61310060517579817),(212227132560853208,219301370312881648),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,0)]⟩
def f30902 : AnnotatedLeaf := [⟨⟨21337812344504690,[0, 9, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8479589515970017,[0, 9, 2, 3, 5, 4, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3315365434114233,[0, 9, 2, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19925282244501154,[0, 2, 3, 11, 4, 6, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨18999544498837839,[0, 2, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t30902 : CornerProof.Search := .done
def c30908 : Cut := ⟨30908,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7297867743947716,-5381801554707744),(6119317785085375,6799241983428195),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]⟩
def f30908 : AnnotatedLeaf := [⟨⟨2729123365094196,[0, 9, 2, 10, 1, 3, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10115769444216912,[2, 10, 1, 6, 12, 0]⟩,.terminal⟩,⟨⟨1045233230711781,[0, 2, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨37862803405789992,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨20304664592115052,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t30908 : CornerProof.Search := .done
def c30925 : Cut := ⟨30925,[(66026219018932111,70742377520284405),(212227132560853208,215764251436867428),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,0)]⟩
def f30925 : AnnotatedLeaf := [⟨⟨18333405746577799,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5272355791866969,[0, 9, 2, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8251087527150068,[0, 9, 7, 2, 10, 1, 3, 5, 6, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19075734432702919,[0, 7, 2, 1, 6, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21125010539630178,[2, 8, 1, 5, 6, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩]
def t30925 : CornerProof.Search := .done
def c30951 : Cut := ⟨30951,[(9432317002704587,11790396253380733),(123799160660497704,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(9687242798473936,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]⟩
def f30951 : AnnotatedLeaf := [⟨⟨18454267030642299,[0, 9, 8, 5, 1, 3, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13273520070416024,[0, 9, 8, 1, 3, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨27458252228458823,[0, 2, 10, 1, 3, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨461921819873217,[0, 2, 5, 1, 3, 6, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12409632888537570,[0, 8, 10, 1, 3, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t30951 : CornerProof.Search := .done
def c30958 : Cut := ⟨30958,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f30958 : AnnotatedLeaf := [⟨⟨17846747149465519,[9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2283959622307533,[5, 9, 2, 1, 11, 8]⟩,(.rotate 2 .terminal)⟩,⟨⟨4274880032867640,[2, 10, 1, 5, 12, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16404884997002529,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31247122236284713,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t30958 : CornerProof.Search := .done
def c30971 : Cut := ⟨30971,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-3229080932824647,-2152720621883098),(-4079545190056918,-3399620991714099),(-1076360310941549,-538180155470775)]⟩
def f30971 : AnnotatedLeaf := [⟨⟨17449253897919058,[4, 0, 9, 2, 7, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨1134991557597577,[4, 0, 9, 2, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨2878803491829131,[4, 0, 9, 6, 2, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨26190147020070319,[2, 1, 4, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨24404398070511849,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩]
def t30971 : CornerProof.Search := .done
def c30972 : Cut := ⟨30972,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-4079545190056918,-3399620991714099),(-1076360310941549,0)]⟩
def f30972 : AnnotatedLeaf := [⟨⟨5258918718434833,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19047459359156006,[0, 9, 2, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨18420362077570371,[0, 9, 6, 2, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨18081574003432634,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11249279879334090,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t30972 : CornerProof.Search := .done
def c30974 : Cut := ⟨30974,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(4421398595017775,5305678314021330),(-8839014578456656,-8159090380113836),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-3229080932824647,-1532368147899290),(-4079545190056918,-3399620991714099),(-538180155470775,0)]⟩
def f30974 : AnnotatedLeaf := [⟨⟨21322478899516504,[9, 2, 7, 1, 11, 8, 4, 0]⟩,.terminal⟩,⟨⟨12234638054820469,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13043516900947054,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13896196387911357,[0, 9, 6, 2, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11560763794732549,[5, 12, 0, 9, 6, 2, 1]⟩,(.rotate 6 .terminal)⟩]
def t30974 : CornerProof.Search := .done
def c30977 : Cut := ⟨30977,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]⟩
def f30977 : AnnotatedLeaf := [⟨⟨404721781149969,[9, 6, 2, 1, 5, 12, 0]⟩,(.rotate 3 .terminal)⟩,⟨⟨28583427380020614,[9, 6, 2, 7, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9383926732664820,[9, 6, 2, 7, 1, 4, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨29428810748210880,[4, 0, 9, 6, 2, 1, 3, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4256707395881650,[4, 0, 9, 6, 2, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t30977 : CornerProof.Search := .done
def c31001 : Cut := ⟨31001,[(58951981266903670,60131020892241743),(330720614907329582,339563412097365133),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f31001 : AnnotatedLeaf := [⟨⟨13617993776614942,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21455423236283921,[2, 7, 1, 11, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7520783531596380,[0, 9, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15110075604551538,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14353317888881152,[0, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t31001 : CornerProof.Search := .done
def c31004 : Cut := ⟨31004,[(58951981266903670,61310060517579817),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-3229080932824647,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f31004 : AnnotatedLeaf := [⟨⟨1421429861385565,[0, 6, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨26004053095320599,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25708108953727127,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11476912906127168,[4, 0, 6, 2, 10, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7447089221367474,[0, 9, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t31004 : CornerProof.Search := .done
def c31006 : Cut := ⟨31006,[(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-8159090380113836,-7479166181771017),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-3229080932824647,-1342688060809491),(-3399620991714099,-2719696793371279),(-538180155470775,0)]⟩
def f31006 : AnnotatedLeaf := [⟨⟨5294092047732552,[5, 0, 9, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2282107456192490,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨38787985952284441,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5562971429331851,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20130437152386600,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31006 : CornerProof.Search := .done
def c31009 : Cut := ⟨31009,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-3229080932824647,-1076360310941549),(-4079545190056918,-3399620991714099),(-538180155470775,0)]⟩
def f31009 : AnnotatedLeaf := [⟨⟨8186573570638891,[4, 12, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17722799134855823,[0, 9, 2, 7, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6454998819046403,[2, 1, 5, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨21759809912065443,[4, 12, 0, 9, 6, 2, 1, 8]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17933412601321374,[2, 7, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t31009 : CornerProof.Search := .done
def c31012 : Cut := ⟨31012,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]⟩
def f31012 : AnnotatedLeaf := [⟨⟨23592372828732719,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨9817218917505264,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨14504756650527053,[2, 10, 1, 3, 5, 12, 0, 9, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨105912845790331,[2, 7, 1, 3, 5, 12, 0, 9, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨24037332795372566,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 9 .terminal)⟩]
def t31012 : CornerProof.Search := .done
def cuts : List Cut := [c30893,c30894,c30898,c30901,c30902,c30908,c30925,c30951,c30958,c30971,c30972,c30974,c30977,c31001,c31004,c31006,c31009,c31012]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30893,t30893,c30893.box),(f30894,t30894,c30894.box),(f30898,t30898,c30898.box),(f30901,t30901,c30901.box),(f30902,t30902,c30902.box),(f30908,t30908,c30908.box),(f30925,t30925,c30925.box),(f30951,t30951,c30951.box),(f30958,t30958,c30958.box),(f30971,t30971,c30971.box),(f30972,t30972,c30972.box),(f30974,t30974,c30974.box),(f30977,t30977,c30977.box),(f31001,t31001,c31001.box),(f31004,t31004,c31004.box),(f31006,t31006,c31006.box),(f31009,t31009,c31009.box),(f31012,t31012,c31012.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30893 : FifthStrict.CornerKernel.rawCheck f30893 t30893 c30893.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30893 : StrictCut c30893 := physical c30893 f30893 t30893 check30893
theorem check30894 : FifthStrict.CornerKernel.rawCheck f30894 t30894 c30894.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30894 : StrictCut c30894 := physical c30894 f30894 t30894 check30894
theorem check30898 : FifthStrict.CornerKernel.rawCheck f30898 t30898 c30898.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30898 : StrictCut c30898 := physical c30898 f30898 t30898 check30898
theorem check30901 : FifthStrict.CornerKernel.rawCheck f30901 t30901 c30901.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30901 : StrictCut c30901 := physical c30901 f30901 t30901 check30901
theorem check30902 : FifthStrict.CornerKernel.rawCheck f30902 t30902 c30902.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30902 : StrictCut c30902 := physical c30902 f30902 t30902 check30902
theorem check30908 : FifthStrict.CornerKernel.rawCheck f30908 t30908 c30908.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30908 : StrictCut c30908 := physical c30908 f30908 t30908 check30908
theorem check30925 : FifthStrict.CornerKernel.rawCheck f30925 t30925 c30925.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30925 : StrictCut c30925 := physical c30925 f30925 t30925 check30925
theorem check30951 : FifthStrict.CornerKernel.rawCheck f30951 t30951 c30951.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30951 : StrictCut c30951 := physical c30951 f30951 t30951 check30951
theorem check30958 : FifthStrict.CornerKernel.rawCheck f30958 t30958 c30958.box = true := check_of_batch batchCheckOK 8 rfl
theorem area30958 : StrictCut c30958 := physical c30958 f30958 t30958 check30958
theorem check30971 : FifthStrict.CornerKernel.rawCheck f30971 t30971 c30971.box = true := check_of_batch batchCheckOK 9 rfl
theorem area30971 : StrictCut c30971 := physical c30971 f30971 t30971 check30971
theorem check30972 : FifthStrict.CornerKernel.rawCheck f30972 t30972 c30972.box = true := check_of_batch batchCheckOK 10 rfl
theorem area30972 : StrictCut c30972 := physical c30972 f30972 t30972 check30972
theorem check30974 : FifthStrict.CornerKernel.rawCheck f30974 t30974 c30974.box = true := check_of_batch batchCheckOK 11 rfl
theorem area30974 : StrictCut c30974 := physical c30974 f30974 t30974 check30974
theorem check30977 : FifthStrict.CornerKernel.rawCheck f30977 t30977 c30977.box = true := check_of_batch batchCheckOK 12 rfl
theorem area30977 : StrictCut c30977 := physical c30977 f30977 t30977 check30977
theorem check31001 : FifthStrict.CornerKernel.rawCheck f31001 t31001 c31001.box = true := check_of_batch batchCheckOK 13 rfl
theorem area31001 : StrictCut c31001 := physical c31001 f31001 t31001 check31001
theorem check31004 : FifthStrict.CornerKernel.rawCheck f31004 t31004 c31004.box = true := check_of_batch batchCheckOK 14 rfl
theorem area31004 : StrictCut c31004 := physical c31004 f31004 t31004 check31004
theorem check31006 : FifthStrict.CornerKernel.rawCheck f31006 t31006 c31006.box = true := check_of_batch batchCheckOK 15 rfl
theorem area31006 : StrictCut c31006 := physical c31006 f31006 t31006 check31006
theorem check31009 : FifthStrict.CornerKernel.rawCheck f31009 t31009 c31009.box = true := check_of_batch batchCheckOK 16 rfl
theorem area31009 : StrictCut c31009 := physical c31009 f31009 t31009 check31009
theorem check31012 : FifthStrict.CornerKernel.rawCheck f31012 t31012 c31012.box = true := check_of_batch batchCheckOK 17 rfl
theorem area31012 : StrictCut c31012 := physical c31012 f31012 t31012 check31012
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30893
  · exact area30894
  · exact area30898
  · exact area30901
  · exact area30902
  · exact area30908
  · exact area30925
  · exact area30951
  · exact area30958
  · exact area30971
  · exact area30972
  · exact area30974
  · exact area30977
  · exact area31001
  · exact area31004
  · exact area31006
  · exact area31009
  · exact area31012
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0688

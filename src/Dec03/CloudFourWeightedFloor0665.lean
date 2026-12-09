import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0665
def c26492 : Cut := ⟨26492,[(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,11558711371827932),(13992684042240130,14530864197710904),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]⟩
def f26492 : AnnotatedLeaf := [⟨⟨17865188255181706,[0, 9, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20774888094869561,[0, 9, 8, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4872291093419735,[0, 8, 5, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨20270238067791542,[0, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8274988526665390,[0, 1, 11, 6, 4, 12]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩]
def t26492 : CornerProof.Search := .done
def c26493 : Cut := ⟨26493,[(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(13992684042240130,15069044353181679),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]⟩
def f26493 : AnnotatedLeaf := [⟨⟨17865188255181706,[0, 9, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20774888094869561,[0, 9, 8, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4872291093419735,[0, 8, 5, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨20270238067791542,[0, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨8274988526665390,[0, 1, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t26493 : CornerProof.Search := .done
def c26494 : Cut := ⟨26494,[(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(13992684042240130,15069044353181679),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]⟩
def f26494 : AnnotatedLeaf := [⟨⟨17865188255181706,[0, 9, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20774888094869561,[0, 9, 8, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4872291093419735,[0, 8, 5, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨20270238067791542,[0, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨8274988526665390,[0, 1, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t26494 : CornerProof.Search := .done
def c26510 : Cut := ⟨26510,[(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f26510 : AnnotatedLeaf := [⟨⟨14103001494626626,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4690061699058217,[0, 9, 8, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨7297385685940987,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6469719405799536,[8, 10, 1, 6, 0, 9, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨39497425752502568,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t26510 : CornerProof.Search := .done
def c26511 : Cut := ⟨26511,[(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-2421810699618486,-2152720621883098)]⟩
def f26511 : AnnotatedLeaf := [⟨⟨14103001494626626,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4690061699058217,[0, 9, 8, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨7297385685940987,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6469719405799536,[8, 10, 1, 6, 0, 9, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨39497425752502568,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t26511 : CornerProof.Search := .done
def c26553 : Cut := ⟨26553,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-2152720621883098,-1076360310941549),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f26553 : AnnotatedLeaf := [⟨⟨8654856274157523,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨16289655808589377,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18271041628382593,[0, 6, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨13286284483452807,[9, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15555755843345633,[0, 6, 2, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩]
def t26553 : CornerProof.Search := .done
def c26560 : Cut := ⟨26560,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-6458161865649292,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f26560 : AnnotatedLeaf := [⟨⟨20833839874478759,[0, 6, 2, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9682904066621725,[2, 10, 1, 5, 12, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨672931603316589,[9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10201511650169541,[9, 2, 7, 10, 1, 8, 4, 12]⟩,.terminal⟩,⟨⟨30666406843341320,[0, 6, 2, 7, 1, 4]⟩,(.rotate 5 .terminal)⟩]
def t26560 : CornerProof.Search := .done
def c26562 : Cut := ⟨26562,[(58362461454234633,58951981266903670),(321877817717294032,325414936593308252),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1614540466412324,-1076360310941549),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f26562 : AnnotatedLeaf := [⟨⟨8654856274157523,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨16289655808589377,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18271041628382593,[0, 6, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨13286284483452807,[9, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15555755843345633,[0, 6, 2, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t26562 : CornerProof.Search := .done
def c26567 : Cut := ⟨26567,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f26567 : AnnotatedLeaf := [⟨⟨35662398601195107,[4, 0, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14106299614554035,[4, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨18338971403078129,[5, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨2872521003505225,[2, 7, 1, 11, 5, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1077403415595438,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t26567 : CornerProof.Search := .done
def c26569 : Cut := ⟨26569,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-9518938776799475,-6799241983428197),(-4305441243766195,-2152720621883098),(-3399620991714099,-3059658892542689),(-538180155470775,0)]⟩
def f26569 : AnnotatedLeaf := [⟨⟨11071148235418687,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨21391432345783351,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11626048635010022,[12, 0, 9, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨21470433769870744,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6498531051845129,[12, 0, 9, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩]
def t26569 : CornerProof.Search := .done
def c26580 : Cut := ⟨26580,[(56593902016227524,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(-6799241983428197,-6119317785085377),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f26580 : AnnotatedLeaf := [⟨⟨26499131784744804,[0, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6295745994242840,[0, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12523986128547941,[9, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22793380067526476,[0, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨3945350062865872,[2, 7, 1, 3, 4, 12, 9]⟩,(.rotate 5 .terminal)⟩]
def t26580 : CornerProof.Search := .done
def c26583 : Cut := ⟨26583,[(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(0,7074237752028440),(-6799241983428197,-6119317785085377),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f26583 : AnnotatedLeaf := [⟨⟨2600861280180511,[4, 0, 2, 1, 11, 8]⟩,(.rotate 2 .terminal)⟩,⟨⟨11747624556211160,[9, 2, 1, 8, 4, 12]⟩,.terminal⟩,⟨⟨21377605552973778,[0, 2, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨12209734734173082,[4, 0, 6, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24121767914389403,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t26583 : CornerProof.Search := .done
def c26591 : Cut := ⟨26591,[(58951981266903670,60131020892241743),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-3229080932824647,-2152720621883098),(-9518938776799475,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f26591 : AnnotatedLeaf := [⟨⟨11804483113939403,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨26541285955118865,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12073291878558857,[2, 10, 1, 5, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨6367613926325646,[2, 7, 1, 11, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15270919163985162,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t26591 : CornerProof.Search := .done
def c26602 : Cut := ⟨26602,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-7479166181771017),(-2690900777353873,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]⟩
def f26602 : AnnotatedLeaf := [⟨⟨11214737114827690,[4, 0, 9, 6, 2, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18345749158712308,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨12296009808127586,[4, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨11716802004166655,[0, 9, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨18484295952093695,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t26602 : CornerProof.Search := .done
def c26604 : Cut := ⟨26604,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-10878787173485114,-6799241983428197),(-6458161865649292,-2457454348797315),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]⟩
def f26604 : AnnotatedLeaf := [⟨⟨11159034072620580,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨24163528412732694,[0, 9, 6, 2, 7, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨20910248306044697,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14122471802720643,[0, 9, 6, 2, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1702311443809319,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t26604 : CornerProof.Search := .done
def c26622 : Cut := ⟨26622,[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3094979016512442,3537118876014220),(-4079545190056918,-2719696793371279),(-2152720621883098,-1883630544147711),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f26622 : AnnotatedLeaf := [⟨⟨19297691964781900,[2, 10, 1, 3, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20495813830232575,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13266009953001025,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6292543472825962,[2, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12705534817086471,[2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t26622 : CornerProof.Search := .done
def c26624 : Cut := ⟨26624,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-4079545190056918,-2719696793371279),(-2152720621883098,-1614540466412324),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f26624 : AnnotatedLeaf := [⟨⟨19297691964781900,[2, 10, 1, 3, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20495813830232575,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13266009953001025,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6292543472825962,[2, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12705534817086471,[2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t26624 : CornerProof.Search := .done
def c26635 : Cut := ⟨26635,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,4421398595017775),(-4759469388399738,-4419507289228328),(-2421810699618486,-2152720621883098),(-8159090380113836,-6119317785085377),(-4305441243766195,-2239403745782903),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f26635 : AnnotatedLeaf := [⟨⟨23179319555566621,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨10761615699675941,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1344381703844140,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20138425889615198,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16633851189226034,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26635 : CornerProof.Search := .done
def cuts : List Cut := [c26492,c26493,c26494,c26510,c26511,c26553,c26560,c26562,c26567,c26569,c26580,c26583,c26591,c26602,c26604,c26622,c26624,c26635]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26492,t26492,c26492.box),(f26493,t26493,c26493.box),(f26494,t26494,c26494.box),(f26510,t26510,c26510.box),(f26511,t26511,c26511.box),(f26553,t26553,c26553.box),(f26560,t26560,c26560.box),(f26562,t26562,c26562.box),(f26567,t26567,c26567.box),(f26569,t26569,c26569.box),(f26580,t26580,c26580.box),(f26583,t26583,c26583.box),(f26591,t26591,c26591.box),(f26602,t26602,c26602.box),(f26604,t26604,c26604.box),(f26622,t26622,c26622.box),(f26624,t26624,c26624.box),(f26635,t26635,c26635.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26492 : FifthStrict.CornerKernel.rawCheck f26492 t26492 c26492.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26492 : StrictCut c26492 := physical c26492 f26492 t26492 check26492
theorem check26493 : FifthStrict.CornerKernel.rawCheck f26493 t26493 c26493.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26493 : StrictCut c26493 := physical c26493 f26493 t26493 check26493
theorem check26494 : FifthStrict.CornerKernel.rawCheck f26494 t26494 c26494.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26494 : StrictCut c26494 := physical c26494 f26494 t26494 check26494
theorem check26510 : FifthStrict.CornerKernel.rawCheck f26510 t26510 c26510.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26510 : StrictCut c26510 := physical c26510 f26510 t26510 check26510
theorem check26511 : FifthStrict.CornerKernel.rawCheck f26511 t26511 c26511.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26511 : StrictCut c26511 := physical c26511 f26511 t26511 check26511
theorem check26553 : FifthStrict.CornerKernel.rawCheck f26553 t26553 c26553.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26553 : StrictCut c26553 := physical c26553 f26553 t26553 check26553
theorem check26560 : FifthStrict.CornerKernel.rawCheck f26560 t26560 c26560.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26560 : StrictCut c26560 := physical c26560 f26560 t26560 check26560
theorem check26562 : FifthStrict.CornerKernel.rawCheck f26562 t26562 c26562.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26562 : StrictCut c26562 := physical c26562 f26562 t26562 check26562
theorem check26567 : FifthStrict.CornerKernel.rawCheck f26567 t26567 c26567.box = true := check_of_batch batchCheckOK 8 rfl
theorem area26567 : StrictCut c26567 := physical c26567 f26567 t26567 check26567
theorem check26569 : FifthStrict.CornerKernel.rawCheck f26569 t26569 c26569.box = true := check_of_batch batchCheckOK 9 rfl
theorem area26569 : StrictCut c26569 := physical c26569 f26569 t26569 check26569
theorem check26580 : FifthStrict.CornerKernel.rawCheck f26580 t26580 c26580.box = true := check_of_batch batchCheckOK 10 rfl
theorem area26580 : StrictCut c26580 := physical c26580 f26580 t26580 check26580
theorem check26583 : FifthStrict.CornerKernel.rawCheck f26583 t26583 c26583.box = true := check_of_batch batchCheckOK 11 rfl
theorem area26583 : StrictCut c26583 := physical c26583 f26583 t26583 check26583
theorem check26591 : FifthStrict.CornerKernel.rawCheck f26591 t26591 c26591.box = true := check_of_batch batchCheckOK 12 rfl
theorem area26591 : StrictCut c26591 := physical c26591 f26591 t26591 check26591
theorem check26602 : FifthStrict.CornerKernel.rawCheck f26602 t26602 c26602.box = true := check_of_batch batchCheckOK 13 rfl
theorem area26602 : StrictCut c26602 := physical c26602 f26602 t26602 check26602
theorem check26604 : FifthStrict.CornerKernel.rawCheck f26604 t26604 c26604.box = true := check_of_batch batchCheckOK 14 rfl
theorem area26604 : StrictCut c26604 := physical c26604 f26604 t26604 check26604
theorem check26622 : FifthStrict.CornerKernel.rawCheck f26622 t26622 c26622.box = true := check_of_batch batchCheckOK 15 rfl
theorem area26622 : StrictCut c26622 := physical c26622 f26622 t26622 check26622
theorem check26624 : FifthStrict.CornerKernel.rawCheck f26624 t26624 c26624.box = true := check_of_batch batchCheckOK 16 rfl
theorem area26624 : StrictCut c26624 := physical c26624 f26624 t26624 check26624
theorem check26635 : FifthStrict.CornerKernel.rawCheck f26635 t26635 c26635.box = true := check_of_batch batchCheckOK 17 rfl
theorem area26635 : StrictCut c26635 := physical c26635 f26635 t26635 check26635
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26492
  · exact area26493
  · exact area26494
  · exact area26510
  · exact area26511
  · exact area26553
  · exact area26560
  · exact area26562
  · exact area26567
  · exact area26569
  · exact area26580
  · exact area26583
  · exact area26591
  · exact area26602
  · exact area26604
  · exact area26622
  · exact area26624
  · exact area26635
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0665

import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0654
def c20271 : Cut := ⟨20271,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(6119317785085375,6799241983428195),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f20271 : AnnotatedLeaf := [⟨⟨2883772223226016,[0, 9, 7, 2, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10011498801110474,[0, 9, 2, 3, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11099777221933114,[0, 9, 8, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29086206288058900,[0, 9, 7, 2, 10, 3, 4, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18976339503599429,[0, 9, 7, 2, 10, 3, 11, 4, 6, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t20271 : CornerProof.Search := .done
def c20272 : Cut := ⟨20272,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]⟩
def f20272 : AnnotatedLeaf := [⟨⟨16963873999573296,[0, 9, 2, 3, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨2733104475103217,[0, 2, 3, 6, 12]⟩,.terminal⟩,⟨⟨8360050786959844,[0, 9, 2, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11561278430068654,[0, 9, 7, 8, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨32439286346222923,[0, 9, 7, 8, 3, 6, 12]⟩,(.rotate 4 .terminal)⟩]
def t20272 : CornerProof.Search := .done
def c20273 : Cut := ⟨20273,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]⟩
def f20273 : AnnotatedLeaf := [⟨⟨16963873999573296,[0, 9, 2, 3, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨2733104475103217,[0, 2, 3, 6, 12]⟩,.terminal⟩,⟨⟨8360050786959844,[0, 9, 2, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11561278430068654,[0, 9, 7, 8, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨32439286346222923,[0, 9, 7, 8, 3, 6, 12]⟩,(.rotate 4 .terminal)⟩]
def t20273 : CornerProof.Search := .done
def c20290 : Cut := ⟨20290,[(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(0,5439393586742556),(0,4305441243766194)]⟩
def f20290 : AnnotatedLeaf := [⟨⟨12875409514336850,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13141734382167357,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨7931060312659388,[0, 9, 8, 5, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19707758041918947,[0, 8, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨18401631786845392,[0, 9, 8, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t20290 : CornerProof.Search := .done
def c20312 : Cut := ⟨20312,[(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]⟩
def f20312 : AnnotatedLeaf := [⟨⟨10483596810586510,[0, 9, 2, 5, 3, 6, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14600849775632272,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6572618868595076,[0, 2, 10, 11, 4, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨25480163185726644,[0, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14920365397387431,[0, 2, 5, 3, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t20312 : CornerProof.Search := .done
def c20315 : Cut := ⟨20315,[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]⟩
def f20315 : AnnotatedLeaf := [⟨⟨23863290022685822,[0, 9, 8, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26155820321635945,[2, 3, 1, 6, 4, 7, 0]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4889841018440181,[0, 8, 10, 11, 4]⟩,.terminal⟩,⟨⟨13000018063312901,[0, 9, 8, 5, 3, 1, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4148624611853085,[0, 8, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t20315 : CornerProof.Search := .done
def c20321 : Cut := ⟨20321,[(11790396253380733,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]⟩
def f20321 : AnnotatedLeaf := [⟨⟨3758273268775201,[0, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4258977854353214,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25340620531055033,[2, 10, 1, 11, 4, 7, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16971000639731708,[0, 8, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 0 4 true (.side 8 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨21728721744012778,[0, 9, 8, 5, 10, 1, 11, 6, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t20321 : CornerProof.Search := .done
def c20337 : Cut := ⟨20337,[(58951981266903670,60131020892241743),(330720614907329582,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098),(-9518938776799475,-5439393586742557),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]⟩
def f20337 : AnnotatedLeaf := [⟨⟨20853253075856958,[0, 2, 7, 10, 1, 11, 8, 4]⟩,.terminal⟩,⟨⟨9873850431685403,[2, 7, 10, 1, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19670147148327676,[2, 7, 10, 1, 11, 4, 0, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17095221336620667,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4565122045437230,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t20337 : CornerProof.Search := .done
def c20347 : Cut := ⟨20347,[(60131020892241743,61310060517579817),(332489174345336692,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-3767261088295421,-3229080932824647),(-9518938776799475,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]⟩
def f20347 : AnnotatedLeaf := [⟨⟨1752567221890105,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6886177135649326,[0, 9, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨18115713018024498,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12097316192812087,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨33205820469551918,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20347 : CornerProof.Search := .done
def c20367 : Cut := ⟨20367,[(60131020892241743,61310060517579817),(328952055469322472,330720614907329582),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-2690900777353873,-2421810699618486),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-1359848396685640,-1189867347099935),(-1076360310941549,0)]⟩
def f20367 : AnnotatedLeaf := [⟨⟨38981504940966219,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14468711208203866,[0, 6, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨2612891946624350,[0, 2, 7, 10, 1, 5]⟩,.terminal⟩,⟨⟨765667060712423,[2, 7, 10, 1, 3, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15228818881421075,[0, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t20367 : CornerProof.Search := .done
def c20368 : Cut := ⟨20368,[(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,0)]⟩
def f20368 : AnnotatedLeaf := [⟨⟨38981504940966219,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14468711208203866,[0, 6, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨2612891946624350,[0, 2, 7, 10, 1, 5]⟩,.terminal⟩,⟨⟨765667060712423,[2, 7, 10, 1, 3, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15228818881421075,[0, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t20368 : CornerProof.Search := .done
def c20372 : Cut := ⟨20372,[(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-2690900777353873,-2421810699618486),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-1359848396685640,-1189867347099935),(-1076360310941549,0)]⟩
def f20372 : AnnotatedLeaf := [⟨⟨38981504940966219,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14468711208203866,[0, 6, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨2612891946624350,[0, 2, 7, 10, 1, 5]⟩,.terminal⟩,⟨⟨765667060712423,[2, 7, 10, 1, 3, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15228818881421075,[0, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t20372 : CornerProof.Search := .done
def c20388 : Cut := ⟨20388,[(0,2358079250676146),(311266461089251372,313035020527258482),(0,10611356628042660),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(10846824586497709,12916323731298582),(-5439393586742557,-2719696793371279),(0,6458161865649291)]⟩
def f20388 : AnnotatedLeaf := [⟨⟨652761458419036,[4, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10699887201393651,[2, 7, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12441120340191008,[2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨30024274415123072,[5, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18239550622801166,[9, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t20388 : CornerProof.Search := .done
def c20399 : Cut := ⟨20399,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-679924198342820,0),(0,2152720621883097)]⟩
def f20399 : AnnotatedLeaf := [⟨⟨21872419668290281,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2285479605196169,[4, 0, 2, 1, 11, 8]⟩,(.rotate 2 .terminal)⟩,⟨⟨19662345597066230,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11105162446223539,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17132186721151714,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t20399 : CornerProof.Search := .done
def c20401 : Cut := ⟨20401,[(61310060517579817,62489100142917890),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-5099431487571148,-4759469388399738),(-2152720621883098,-1614540466412324),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-1076360310941549,0)]⟩
def f20401 : AnnotatedLeaf := [⟨⟨10641433998352603,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7843762745724160,[4, 0, 6, 2, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1596213121771934,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22171397650765532,[0, 9, 6, 2, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨29804786521313705,[0, 9, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩]
def t20401 : CornerProof.Search := .done
def c20405 : Cut := ⟨20405,[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-1076360310941549,0)]⟩
def f20405 : AnnotatedLeaf := [⟨⟨10006003534867950,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨6012741733201176,[2, 7, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16816023345970364,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨12588948414884788,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26633877009003655,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20405 : CornerProof.Search := .done
def c20406 : Cut := ⟨20406,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,7074237752028440),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(-5439393586742557,-1359848396685640),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f20406 : AnnotatedLeaf := [⟨⟨9930545831273207,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7344926533656326,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9534658311548174,[0, 9, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12636365482248465,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨32611097879201762,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t20406 : CornerProof.Search := .done
def c20440 : Cut := ⟨20440,[(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(0,679924198342819),(-3229080932824647,-2959990855089260),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1699810495857050,-1529829446271345),(-1076360310941549,-538180155470775)]⟩
def f20440 : AnnotatedLeaf := [⟨⟨8355103897374003,[0, 9, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨15520283706796368,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14932644731987434,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22069961094774431,[0, 9, 6, 2, 7, 1, 11, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨11179600606995698,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t20440 : CornerProof.Search := .done
def cuts : List Cut := [c20271,c20272,c20273,c20290,c20312,c20315,c20321,c20337,c20347,c20367,c20368,c20372,c20388,c20399,c20401,c20405,c20406,c20440]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20271,t20271,c20271.box),(f20272,t20272,c20272.box),(f20273,t20273,c20273.box),(f20290,t20290,c20290.box),(f20312,t20312,c20312.box),(f20315,t20315,c20315.box),(f20321,t20321,c20321.box),(f20337,t20337,c20337.box),(f20347,t20347,c20347.box),(f20367,t20367,c20367.box),(f20368,t20368,c20368.box),(f20372,t20372,c20372.box),(f20388,t20388,c20388.box),(f20399,t20399,c20399.box),(f20401,t20401,c20401.box),(f20405,t20405,c20405.box),(f20406,t20406,c20406.box),(f20440,t20440,c20440.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20271 : FifthStrict.CornerKernel.rawCheck f20271 t20271 c20271.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20271 : StrictCut c20271 := physical c20271 f20271 t20271 check20271
theorem check20272 : FifthStrict.CornerKernel.rawCheck f20272 t20272 c20272.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20272 : StrictCut c20272 := physical c20272 f20272 t20272 check20272
theorem check20273 : FifthStrict.CornerKernel.rawCheck f20273 t20273 c20273.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20273 : StrictCut c20273 := physical c20273 f20273 t20273 check20273
theorem check20290 : FifthStrict.CornerKernel.rawCheck f20290 t20290 c20290.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20290 : StrictCut c20290 := physical c20290 f20290 t20290 check20290
theorem check20312 : FifthStrict.CornerKernel.rawCheck f20312 t20312 c20312.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20312 : StrictCut c20312 := physical c20312 f20312 t20312 check20312
theorem check20315 : FifthStrict.CornerKernel.rawCheck f20315 t20315 c20315.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20315 : StrictCut c20315 := physical c20315 f20315 t20315 check20315
theorem check20321 : FifthStrict.CornerKernel.rawCheck f20321 t20321 c20321.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20321 : StrictCut c20321 := physical c20321 f20321 t20321 check20321
theorem check20337 : FifthStrict.CornerKernel.rawCheck f20337 t20337 c20337.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20337 : StrictCut c20337 := physical c20337 f20337 t20337 check20337
theorem check20347 : FifthStrict.CornerKernel.rawCheck f20347 t20347 c20347.box = true := check_of_batch batchCheckOK 8 rfl
theorem area20347 : StrictCut c20347 := physical c20347 f20347 t20347 check20347
theorem check20367 : FifthStrict.CornerKernel.rawCheck f20367 t20367 c20367.box = true := check_of_batch batchCheckOK 9 rfl
theorem area20367 : StrictCut c20367 := physical c20367 f20367 t20367 check20367
theorem check20368 : FifthStrict.CornerKernel.rawCheck f20368 t20368 c20368.box = true := check_of_batch batchCheckOK 10 rfl
theorem area20368 : StrictCut c20368 := physical c20368 f20368 t20368 check20368
theorem check20372 : FifthStrict.CornerKernel.rawCheck f20372 t20372 c20372.box = true := check_of_batch batchCheckOK 11 rfl
theorem area20372 : StrictCut c20372 := physical c20372 f20372 t20372 check20372
theorem check20388 : FifthStrict.CornerKernel.rawCheck f20388 t20388 c20388.box = true := check_of_batch batchCheckOK 12 rfl
theorem area20388 : StrictCut c20388 := physical c20388 f20388 t20388 check20388
theorem check20399 : FifthStrict.CornerKernel.rawCheck f20399 t20399 c20399.box = true := check_of_batch batchCheckOK 13 rfl
theorem area20399 : StrictCut c20399 := physical c20399 f20399 t20399 check20399
theorem check20401 : FifthStrict.CornerKernel.rawCheck f20401 t20401 c20401.box = true := check_of_batch batchCheckOK 14 rfl
theorem area20401 : StrictCut c20401 := physical c20401 f20401 t20401 check20401
theorem check20405 : FifthStrict.CornerKernel.rawCheck f20405 t20405 c20405.box = true := check_of_batch batchCheckOK 15 rfl
theorem area20405 : StrictCut c20405 := physical c20405 f20405 t20405 check20405
theorem check20406 : FifthStrict.CornerKernel.rawCheck f20406 t20406 c20406.box = true := check_of_batch batchCheckOK 16 rfl
theorem area20406 : StrictCut c20406 := physical c20406 f20406 t20406 check20406
theorem check20440 : FifthStrict.CornerKernel.rawCheck f20440 t20440 c20440.box = true := check_of_batch batchCheckOK 17 rfl
theorem area20440 : StrictCut c20440 := physical c20440 f20440 t20440 check20440
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20271
  · exact area20272
  · exact area20273
  · exact area20290
  · exact area20312
  · exact area20315
  · exact area20321
  · exact area20337
  · exact area20347
  · exact area20367
  · exact area20368
  · exact area20372
  · exact area20388
  · exact area20399
  · exact area20401
  · exact area20405
  · exact area20406
  · exact area20440
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0654

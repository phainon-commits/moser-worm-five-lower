import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0673
def c28083 : Cut := ⟨28083,[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(5305678314021330,7074237752028440),(-5439393586742557,-2719696793371279),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-4305441243766195,-9751554201152),(-5439393586742557,0),(0,1076360310941548)]⟩
def f28083 : AnnotatedLeaf := [⟨⟨31771722953757981,[2, 1, 11, 5, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2684551425139770,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨8483294005362801,[0, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨1511218957330001,[0, 6, 2, 1, 11, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27606806696337380,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t28083 : CornerProof.Search := .done
def c28086 : Cut := ⟨28086,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-3229080932824647,0),(-4079545190056918,-2719696793371279),(1076360310941548,1614540466412322)]⟩
def f28086 : AnnotatedLeaf := [⟨⟨15966542295395966,[0, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8417234188738920,[0, 2, 7, 1, 4, 12]⟩,.terminal⟩,⟨⟨9208969741419227,[0, 6, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨25774910018337582,[2, 7, 1, 11, 3, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12689937794036238,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.rotate 7 .terminal)⟩]
def t28086 : CornerProof.Search := .done
def c28120 : Cut := ⟨28120,[(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-5381801554707744,-4843621399236970),(-2039772595028460,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f28120 : AnnotatedLeaf := [⟨⟨7308459417637756,[2, 7, 1, 4, 12, 0, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨11951264300683957,[2, 7, 1, 11, 4, 12, 0, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨9566209963611438,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19976024913992287,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨23255635442002495,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩]
def t28120 : CornerProof.Search := .done
def c28127 : Cut := ⟨28127,[(61310060517579817,62489100142917890),(334257733783343802,337794852659358022),(5305678314021330,7074237752028440),(0,679924198342819),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-538180155470775,0)]⟩
def f28127 : AnnotatedLeaf := [⟨⟨11900712727932213,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19104887080828955,[0, 2, 1, 11, 8, 5]⟩,.terminal⟩,⟨⟨19866360893971529,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1171598184463131,[0, 9, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20014035150732106,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t28127 : CornerProof.Search := .done
def c28131 : Cut := ⟨28131,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-8159090380113836,-2719696793371279),(-6458161865649292,-2844598184284890),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f28131 : AnnotatedLeaf := [⟨⟨10631399175117887,[2, 10, 1, 5, 0, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨13439834172162499,[0, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨17071269430253563,[2, 7, 10, 1, 8, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨26125499442589781,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4789591817804203,[2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t28131 : CornerProof.Search := .done
def c28154 : Cut := ⟨28154,[(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(1768559438007110,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f28154 : AnnotatedLeaf := [⟨⟨2076587952652954,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12587195541853974,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7581990325254116,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5394071588484043,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨44417748629682847,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t28154 : CornerProof.Search := .done
def c28158 : Cut := ⟨28158,[(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,10611356628042660),(2719696793371278,3399620991714097),(-6458161865649292,-5919981710178518),(-2039772595028460,-1359848396685640),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]⟩
def f28158 : AnnotatedLeaf := [⟨⟨11907959560164608,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7221560553301400,[0, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10861374455885847,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12969431979544386,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨29097267489031692,[2, 7, 10, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t28158 : CornerProof.Search := .done
def c28161 : Cut := ⟨28161,[(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-5919981710178518,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]⟩
def f28161 : AnnotatedLeaf := [⟨⟨10645616570752917,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4865890217347747,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨34161882865722451,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18697863329081986,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3686341055022832,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t28161 : CornerProof.Search := .done
def c28163 : Cut := ⟨28163,[(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,-679924198342820),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f28163 : AnnotatedLeaf := [⟨⟨1634544879496350,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13035176463653463,[0, 9, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨12657135808135887,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨29742218552122602,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨14988518334519632,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t28163 : CornerProof.Search := .done
def c28164 : Cut := ⟨28164,[(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-4843621399236970,-4305441243766195),(-1359848396685640,-679924198342820),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f28164 : AnnotatedLeaf := [⟨⟨1634544879496350,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13035176463653463,[0, 9, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨12657135808135887,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨29742218552122602,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨14988518334519632,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t28164 : CornerProof.Search := .done
def c28168 : Cut := ⟨28168,[(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,10611356628042660),(5439393586742556,6119317785085375),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f28168 : AnnotatedLeaf := [⟨⟨15162175175433824,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6711741755729054,[0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7607352652775065,[0, 9, 6, 2, 7, 1, 11, 3, 4, 5]⟩,(.cut 2 8 true (.side 2 true) (.cut 1 5 true (.side 7 true) .terminal .terminal) .terminal)⟩,⟨⟨14474653639394332,[2, 1, 3, 5, 12, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨28101670814595657,[0, 6, 2, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t28168 : CornerProof.Search := .done
def c28183 : Cut := ⟨28183,[(56593902016227524,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10225422953944712,-9687242798473938),(0,5439393586742556),(-2152720621883098,0)]⟩
def f28183 : AnnotatedLeaf := [⟨⟨7847866505610080,[0, 9, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨9912657625454088,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨30064383977847702,[0, 9, 2, 10, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨9852714858469032,[0, 9, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14379971070547030,[0, 2, 1, 4, 12]⟩,.terminal⟩]
def t28183 : CornerProof.Search := .done
def c28184 : Cut := ⟨28184,[(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]⟩
def f28184 : AnnotatedLeaf := [⟨⟨1577862500950808,[0, 6, 7, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨22846260662986454,[0, 6, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨749584237319137,[0, 6, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5922128660270748,[0, 2, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨40961757976400786,[0, 9, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t28184 : CornerProof.Search := .done
def c28196 : Cut := ⟨28196,[(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,8159090380113834),(-9687242798473938,-9149062643003164),(0,5439393586742556),(-2152720621883098,0)]⟩
def f28196 : AnnotatedLeaf := [⟨⟨16630028644713630,[2, 10, 11, 5, 12, 0, 7]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨10403737674553546,[2, 7, 1, 5, 12, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨19722017407715743,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14324212875576298,[2, 7, 10, 11, 5, 12, 0, 9]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨10977597435368717,[2, 1, 4, 12, 0, 9, 7]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩]
def t28196 : CornerProof.Search := .done
def c28197 : Cut := ⟨28197,[(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-4843621399236970,-4305441243766195),(0,5439393586742556),(-8610882487532389,-8072702332061615),(0,5439393586742556),(-2152720621883098,0)]⟩
def f28197 : AnnotatedLeaf := [⟨⟨17969145547792630,[2, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3480038077308358,[0, 2, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6666219017119365,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13049631433190253,[0, 9, 7, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨30892559962517327,[0, 9, 2, 10, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩]
def t28197 : CornerProof.Search := .done
def c28198 : Cut := ⟨28198,[(58951981266903670,61310060517579817),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(8159090380113834,8499052479285243),(-4305441243766195,-3229080932824647),(-339962099171410,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]⟩
def f28198 : AnnotatedLeaf := [⟨⟨17995507476278944,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2892248144732163,[0, 9, 6, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28472507280493093,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20726242703154033,[0, 6, 7, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨1971088433269700,[0, 6, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t28198 : CornerProof.Search := .done
def c28199 : Cut := ⟨28199,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(6119317785085375,6799241983428195),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f28199 : AnnotatedLeaf := [⟨⟨10911057806687029,[0, 9, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨26558067330620456,[0, 9, 2, 7, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 7 true) .terminal .terminal) .terminal)⟩,⟨⟨1229856893357984,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9374212504297379,[0, 2, 1, 11, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨23984399502965086,[0, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t28199 : CornerProof.Search := .done
def c28200 : Cut := ⟨28200,[(60131020892241743,61310060517579817),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10225422953944712,-9687242798473938),(0,5439393586742556),(-2152720621883098,0)]⟩
def f28200 : AnnotatedLeaf := [⟨⟨7847866505610080,[0, 9, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨9912657625454088,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨30064383977847702,[0, 9, 2, 10, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨9852714858469032,[0, 9, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14379971070547030,[0, 2, 1, 4, 12]⟩,.terminal⟩]
def t28200 : CornerProof.Search := .done
def cuts : List Cut := [c28083,c28086,c28120,c28127,c28131,c28154,c28158,c28161,c28163,c28164,c28168,c28183,c28184,c28196,c28197,c28198,c28199,c28200]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28083,t28083,c28083.box),(f28086,t28086,c28086.box),(f28120,t28120,c28120.box),(f28127,t28127,c28127.box),(f28131,t28131,c28131.box),(f28154,t28154,c28154.box),(f28158,t28158,c28158.box),(f28161,t28161,c28161.box),(f28163,t28163,c28163.box),(f28164,t28164,c28164.box),(f28168,t28168,c28168.box),(f28183,t28183,c28183.box),(f28184,t28184,c28184.box),(f28196,t28196,c28196.box),(f28197,t28197,c28197.box),(f28198,t28198,c28198.box),(f28199,t28199,c28199.box),(f28200,t28200,c28200.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28083 : FifthStrict.CornerKernel.rawCheck f28083 t28083 c28083.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28083 : StrictCut c28083 := physical c28083 f28083 t28083 check28083
theorem check28086 : FifthStrict.CornerKernel.rawCheck f28086 t28086 c28086.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28086 : StrictCut c28086 := physical c28086 f28086 t28086 check28086
theorem check28120 : FifthStrict.CornerKernel.rawCheck f28120 t28120 c28120.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28120 : StrictCut c28120 := physical c28120 f28120 t28120 check28120
theorem check28127 : FifthStrict.CornerKernel.rawCheck f28127 t28127 c28127.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28127 : StrictCut c28127 := physical c28127 f28127 t28127 check28127
theorem check28131 : FifthStrict.CornerKernel.rawCheck f28131 t28131 c28131.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28131 : StrictCut c28131 := physical c28131 f28131 t28131 check28131
theorem check28154 : FifthStrict.CornerKernel.rawCheck f28154 t28154 c28154.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28154 : StrictCut c28154 := physical c28154 f28154 t28154 check28154
theorem check28158 : FifthStrict.CornerKernel.rawCheck f28158 t28158 c28158.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28158 : StrictCut c28158 := physical c28158 f28158 t28158 check28158
theorem check28161 : FifthStrict.CornerKernel.rawCheck f28161 t28161 c28161.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28161 : StrictCut c28161 := physical c28161 f28161 t28161 check28161
theorem check28163 : FifthStrict.CornerKernel.rawCheck f28163 t28163 c28163.box = true := check_of_batch batchCheckOK 8 rfl
theorem area28163 : StrictCut c28163 := physical c28163 f28163 t28163 check28163
theorem check28164 : FifthStrict.CornerKernel.rawCheck f28164 t28164 c28164.box = true := check_of_batch batchCheckOK 9 rfl
theorem area28164 : StrictCut c28164 := physical c28164 f28164 t28164 check28164
theorem check28168 : FifthStrict.CornerKernel.rawCheck f28168 t28168 c28168.box = true := check_of_batch batchCheckOK 10 rfl
theorem area28168 : StrictCut c28168 := physical c28168 f28168 t28168 check28168
theorem check28183 : FifthStrict.CornerKernel.rawCheck f28183 t28183 c28183.box = true := check_of_batch batchCheckOK 11 rfl
theorem area28183 : StrictCut c28183 := physical c28183 f28183 t28183 check28183
theorem check28184 : FifthStrict.CornerKernel.rawCheck f28184 t28184 c28184.box = true := check_of_batch batchCheckOK 12 rfl
theorem area28184 : StrictCut c28184 := physical c28184 f28184 t28184 check28184
theorem check28196 : FifthStrict.CornerKernel.rawCheck f28196 t28196 c28196.box = true := check_of_batch batchCheckOK 13 rfl
theorem area28196 : StrictCut c28196 := physical c28196 f28196 t28196 check28196
theorem check28197 : FifthStrict.CornerKernel.rawCheck f28197 t28197 c28197.box = true := check_of_batch batchCheckOK 14 rfl
theorem area28197 : StrictCut c28197 := physical c28197 f28197 t28197 check28197
theorem check28198 : FifthStrict.CornerKernel.rawCheck f28198 t28198 c28198.box = true := check_of_batch batchCheckOK 15 rfl
theorem area28198 : StrictCut c28198 := physical c28198 f28198 t28198 check28198
theorem check28199 : FifthStrict.CornerKernel.rawCheck f28199 t28199 c28199.box = true := check_of_batch batchCheckOK 16 rfl
theorem area28199 : StrictCut c28199 := physical c28199 f28199 t28199 check28199
theorem check28200 : FifthStrict.CornerKernel.rawCheck f28200 t28200 c28200.box = true := check_of_batch batchCheckOK 17 rfl
theorem area28200 : StrictCut c28200 := physical c28200 f28200 t28200 check28200
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28083
  · exact area28086
  · exact area28120
  · exact area28127
  · exact area28131
  · exact area28154
  · exact area28158
  · exact area28161
  · exact area28163
  · exact area28164
  · exact area28168
  · exact area28183
  · exact area28184
  · exact area28196
  · exact area28197
  · exact area28198
  · exact area28199
  · exact area28200
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0673

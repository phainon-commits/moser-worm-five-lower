import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0650
def c19232 : Cut := ⟨19232,[(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(4305441243766194,8610882487532388),(0,10878787173485113),(4305441243766194,12916323731298582),(0,1359848396685639),(0,4305441243766194)]⟩
def f19232 : AnnotatedLeaf := [⟨⟨10081043818901894,[0, 9, 2, 1, 11, 6, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8513508610750739,[0, 9, 2, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5434109603371755,[0, 8, 5, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨652732058267907,[0, 9, 2, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨47376199946635639,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t19232 : CornerProof.Search := .done
def c19237 : Cut := ⟨19237,[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(0,7074237752028440),(-8159090380113836,-6799241983428197),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,-237187658839005),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f19237 : AnnotatedLeaf := [⟨⟨14531333292648092,[9, 2, 10, 1, 5, 12]⟩,.terminal⟩,⟨⟨134235659587691,[9, 2, 1, 3, 5, 12]⟩,.terminal⟩,⟨⟨10271925178141899,[2, 10, 1, 3, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16447235334688846,[2, 7, 1, 3, 4, 12, 9]⟩,(.rotate 5 .terminal)⟩,⟨⟨30672864572861405,[2, 7, 10, 1, 11, 5, 0, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t19237 : CornerProof.Search := .done
def c19260 : Cut := ⟨19260,[(58951981266903670,60131020892241743),(332489174345336692,337794852659358022),(3537118876014220,4421398595017775),(-6459279884256787,-6119317785085377),(-2690900777353873,-2152720621883098),(-9518938776799475,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f19260 : AnnotatedLeaf := [⟨⟨13964556418500463,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨23919472848628867,[2, 7, 10, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9927848859646252,[2, 10, 1, 8, 5, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8543298724792194,[2, 7, 10, 1, 8, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15702417186360157,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩]
def t19260 : CornerProof.Search := .done
def c19261 : Cut := ⟨19261,[(58951981266903670,60131020892241743),(332489174345336692,337794852659358022),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-9518938776799475,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f19261 : AnnotatedLeaf := [⟨⟨13964556418500463,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨23919472848628867,[2, 7, 10, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9927848859646252,[2, 10, 1, 8, 5, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8543298724792194,[2, 7, 10, 1, 8, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15702417186360157,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩]
def t19261 : CornerProof.Search := .done
def c19270 : Cut := ⟨19270,[(60131020892241743,61310060517579817),(334257733783343802,337794852659358022),(4421398595017775,5305678314021330),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-9518938776799475,-7479166181771017),(-4305441243766195,-2258046486512395),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f19270 : AnnotatedLeaf := [⟨⟨13964556418500463,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨23919472848628867,[2, 7, 10, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9927848859646252,[2, 10, 1, 8, 5, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8543298724792194,[2, 7, 10, 1, 8, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15702417186360157,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩]
def t19270 : CornerProof.Search := .done
def c19286 : Cut := ⟨19286,[(60131020892241743,61310060517579817),(332047034485834914,332489174345336692),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-1883630544147711,-1614540466412324),(-8159090380113836,-7139204082599607),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f19286 : AnnotatedLeaf := [⟨⟨18363569938466610,[2, 7, 10, 1, 11, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5453579421165615,[2, 1, 11, 5, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13170359608545159,[2, 7, 10, 1, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨29977771296210481,[2, 7, 10, 1, 11, 3, 5, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5092313773540069,[2, 7, 1, 11, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t19286 : CornerProof.Search := .done
def c19290 : Cut := ⟨19290,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4843621399236970,-4305441243766195),(-2719696793371279,-679924198342820),(-1076360310941549,0)]⟩
def f19290 : AnnotatedLeaf := [⟨⟨11360261832860784,[2, 7, 1, 11, 3, 4, 12, 0, 6]⟩,(.rotate 8 .terminal)⟩,⟨⟨4654291012305326,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,.terminal⟩,⟨⟨15355849157248794,[2, 7, 10, 1, 11, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12253423205843842,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨28433768829669189,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t19290 : CornerProof.Search := .done
def c19293 : Cut := ⟨19293,[(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f19293 : AnnotatedLeaf := [⟨⟨12647586591658793,[0, 6, 2, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6913588702226305,[0, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨44690882768128579,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6567661306125266,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1237874669788990,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t19293 : CornerProof.Search := .done
def c19311 : Cut := ⟨19311,[(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,12916323731298582),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f19311 : AnnotatedLeaf := [⟨⟨47698804053287648,[9, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5695537575264769,[9, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3619860790887514,[4, 0, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13224180925517382,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1819210692970621,[9, 7, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t19311 : CornerProof.Search := .done
def c19367 : Cut := ⟨19367,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f19367 : AnnotatedLeaf := [⟨⟨11257233020111197,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16972362994547953,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3124760635044906,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨17190269338477008,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23512968049746870,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t19367 : CornerProof.Search := .done
def c19371 : Cut := ⟨19371,[(0,4716158501352293),(311266461089251372,312150740808254927),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,9956332876209323),(-8159090380113836,-7819128280942427),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f19371 : AnnotatedLeaf := [⟨⟨3706796339865892,[4, 12, 0, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19975924629797311,[4, 12, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨511907236620512,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22821412079695711,[5, 0, 7, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨25041553751948507,[9, 7, 10, 1, 11, 8, 5, 12]⟩,(.rotate 7 .terminal)⟩]
def t19371 : CornerProof.Search := .done
def c19372 : Cut := ⟨19372,[(0,4716158501352293),(311266461089251372,312150740808254927),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,9956332876209323),(-7819128280942427,-7479166181771017),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f19372 : AnnotatedLeaf := [⟨⟨3706796339865892,[4, 12, 0, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19975924629797311,[4, 12, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨511907236620512,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22821412079695711,[5, 0, 7, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨25041553751948507,[9, 7, 10, 1, 11, 8, 5, 12]⟩,(.rotate 7 .terminal)⟩]
def t19372 : CornerProof.Search := .done
def c19373 : Cut := ⟨19373,[(0,4716158501352293),(311266461089251372,312150740808254927),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9956332876209323,10225422953944710),(-8159090380113836,-7819128280942427),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f19373 : AnnotatedLeaf := [⟨⟨3706796339865892,[4, 12, 0, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19975924629797311,[4, 12, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨511907236620512,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22821412079695711,[5, 0, 7, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨25041553751948507,[9, 7, 10, 1, 11, 8, 5, 12]⟩,(.rotate 7 .terminal)⟩]
def t19373 : CornerProof.Search := .done
def c19410 : Cut := ⟨19410,[(63668139768255964,64847179393594037),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-538180155470775)]⟩
def f19410 : AnnotatedLeaf := [⟨⟨63484181499295,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12791836095089935,[2, 10, 1, 8, 5, 12, 0, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨35084344547034715,[0, 9, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal)))⟩,⟨⟨6776649009364746,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17341280204939242,[0, 9, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t19410 : CornerProof.Search := .done
def c19416 : Cut := ⟨19416,[(66026219018932111,75458536021636699),(309497901651244261,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f19416 : AnnotatedLeaf := [⟨⟨22019932033656988,[0, 9, 6, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25540831093761392,[0, 6, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14410166877416414,[0, 9, 2, 10, 11, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨8246625881540141,[0, 9, 6, 7, 10, 11, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨1840038151552998,[0, 9, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t19416 : CornerProof.Search := .done
def c19417 : Cut := ⟨19417,[(66026219018932111,75458536021636699),(309497901651244261,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f19417 : AnnotatedLeaf := [⟨⟨19723344171582531,[0, 6, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9106702802821135,[0, 2, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13195751420843184,[0, 9, 7, 10, 11, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨4007663528642496,[0, 9, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨26024132114038588,[0, 9, 6, 7, 10, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t19417 : CornerProof.Search := .done
def c19428 : Cut := ⟨19428,[(56593902016227524,58951981266903670),(311266461089251372,314803579965265592),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f19428 : AnnotatedLeaf := [⟨⟨7547404929030721,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3406007765924461,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6458041607982883,[0, 6, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16303029586520314,[0, 2, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨38343110148469554,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t19428 : CornerProof.Search := .done
def c19431 : Cut := ⟨19431,[(56593902016227524,58951981266903670),(311266461089251372,314803579965265592),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f19431 : AnnotatedLeaf := [⟨⟨7547404929030721,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3406007765924461,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6458041607982883,[0, 6, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16303029586520314,[0, 2, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨38343110148469554,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t19431 : CornerProof.Search := .done
def cuts : List Cut := [c19232,c19237,c19260,c19261,c19270,c19286,c19290,c19293,c19311,c19367,c19371,c19372,c19373,c19410,c19416,c19417,c19428,c19431]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19232,t19232,c19232.box),(f19237,t19237,c19237.box),(f19260,t19260,c19260.box),(f19261,t19261,c19261.box),(f19270,t19270,c19270.box),(f19286,t19286,c19286.box),(f19290,t19290,c19290.box),(f19293,t19293,c19293.box),(f19311,t19311,c19311.box),(f19367,t19367,c19367.box),(f19371,t19371,c19371.box),(f19372,t19372,c19372.box),(f19373,t19373,c19373.box),(f19410,t19410,c19410.box),(f19416,t19416,c19416.box),(f19417,t19417,c19417.box),(f19428,t19428,c19428.box),(f19431,t19431,c19431.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19232 : FifthStrict.CornerKernel.rawCheck f19232 t19232 c19232.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19232 : StrictCut c19232 := physical c19232 f19232 t19232 check19232
theorem check19237 : FifthStrict.CornerKernel.rawCheck f19237 t19237 c19237.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19237 : StrictCut c19237 := physical c19237 f19237 t19237 check19237
theorem check19260 : FifthStrict.CornerKernel.rawCheck f19260 t19260 c19260.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19260 : StrictCut c19260 := physical c19260 f19260 t19260 check19260
theorem check19261 : FifthStrict.CornerKernel.rawCheck f19261 t19261 c19261.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19261 : StrictCut c19261 := physical c19261 f19261 t19261 check19261
theorem check19270 : FifthStrict.CornerKernel.rawCheck f19270 t19270 c19270.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19270 : StrictCut c19270 := physical c19270 f19270 t19270 check19270
theorem check19286 : FifthStrict.CornerKernel.rawCheck f19286 t19286 c19286.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19286 : StrictCut c19286 := physical c19286 f19286 t19286 check19286
theorem check19290 : FifthStrict.CornerKernel.rawCheck f19290 t19290 c19290.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19290 : StrictCut c19290 := physical c19290 f19290 t19290 check19290
theorem check19293 : FifthStrict.CornerKernel.rawCheck f19293 t19293 c19293.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19293 : StrictCut c19293 := physical c19293 f19293 t19293 check19293
theorem check19311 : FifthStrict.CornerKernel.rawCheck f19311 t19311 c19311.box = true := check_of_batch batchCheckOK 8 rfl
theorem area19311 : StrictCut c19311 := physical c19311 f19311 t19311 check19311
theorem check19367 : FifthStrict.CornerKernel.rawCheck f19367 t19367 c19367.box = true := check_of_batch batchCheckOK 9 rfl
theorem area19367 : StrictCut c19367 := physical c19367 f19367 t19367 check19367
theorem check19371 : FifthStrict.CornerKernel.rawCheck f19371 t19371 c19371.box = true := check_of_batch batchCheckOK 10 rfl
theorem area19371 : StrictCut c19371 := physical c19371 f19371 t19371 check19371
theorem check19372 : FifthStrict.CornerKernel.rawCheck f19372 t19372 c19372.box = true := check_of_batch batchCheckOK 11 rfl
theorem area19372 : StrictCut c19372 := physical c19372 f19372 t19372 check19372
theorem check19373 : FifthStrict.CornerKernel.rawCheck f19373 t19373 c19373.box = true := check_of_batch batchCheckOK 12 rfl
theorem area19373 : StrictCut c19373 := physical c19373 f19373 t19373 check19373
theorem check19410 : FifthStrict.CornerKernel.rawCheck f19410 t19410 c19410.box = true := check_of_batch batchCheckOK 13 rfl
theorem area19410 : StrictCut c19410 := physical c19410 f19410 t19410 check19410
theorem check19416 : FifthStrict.CornerKernel.rawCheck f19416 t19416 c19416.box = true := check_of_batch batchCheckOK 14 rfl
theorem area19416 : StrictCut c19416 := physical c19416 f19416 t19416 check19416
theorem check19417 : FifthStrict.CornerKernel.rawCheck f19417 t19417 c19417.box = true := check_of_batch batchCheckOK 15 rfl
theorem area19417 : StrictCut c19417 := physical c19417 f19417 t19417 check19417
theorem check19428 : FifthStrict.CornerKernel.rawCheck f19428 t19428 c19428.box = true := check_of_batch batchCheckOK 16 rfl
theorem area19428 : StrictCut c19428 := physical c19428 f19428 t19428 check19428
theorem check19431 : FifthStrict.CornerKernel.rawCheck f19431 t19431 c19431.box = true := check_of_batch batchCheckOK 17 rfl
theorem area19431 : StrictCut c19431 := physical c19431 f19431 t19431 check19431
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19232
  · exact area19237
  · exact area19260
  · exact area19261
  · exact area19270
  · exact area19286
  · exact area19290
  · exact area19293
  · exact area19311
  · exact area19367
  · exact area19371
  · exact area19372
  · exact area19373
  · exact area19410
  · exact area19416
  · exact area19417
  · exact area19428
  · exact area19431
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0650

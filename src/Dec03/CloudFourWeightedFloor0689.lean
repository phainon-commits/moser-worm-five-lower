import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0689
def c31024 : Cut := ⟨31024,[(60131020892241743,61310060517579817),(332489174345336692,337794852659358022),(2652839157010665,3537118876014220),(-2039772595028460,-1699810495857050),(-3229080932824647,-2690900777353873),(-6119317785085377,-5439393586742557),(-4305441243766195,-3229080932824647),(-2039772595028460,-1699810495857050),(-538180155470775,0)]⟩
def f31024 : AnnotatedLeaf := [⟨⟨18104804651197752,[12, 0, 6, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨16659094765882614,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨441102652014505,[2, 10, 1, 8, 4, 12, 0, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨12418510828887118,[2, 7, 1, 3, 5, 12, 0, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨24434081139945944,[2, 10, 1, 5, 12, 0, 6]⟩,(.rotate 3 .terminal)⟩]
def t31024 : CornerProof.Search := .done
def c31027 : Cut := ⟨31027,[(60131020892241743,61310060517579817),(334257733783343802,339563412097365133),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195),(-2039772595028460,-1359848396685640),(-538180155470775,0)]⟩
def f31027 : AnnotatedLeaf := [⟨⟨6247605402777617,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11238442417179948,[2, 7, 1, 4, 12, 0, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8659935415103267,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16909419172883404,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29002191629983698,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31027 : CornerProof.Search := .done
def c31040 : Cut := ⟨31040,[(62489100142917890,63668139768255964),(334257733783343802,337794852659358022),(5305678314021330,7074237752028440),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-10878787173485114,-8159090380113836),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]⟩
def f31040 : AnnotatedLeaf := [⟨⟨12415378689028561,[5, 0, 9, 6, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12488978603809276,[5, 0, 9, 6, 2, 1]⟩,.terminal⟩,⟨⟨6867003972083943,[0, 9, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨24560590399578838,[2, 7, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15725642373427315,[2, 7, 1, 11, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t31040 : CornerProof.Search := .done
def c31042 : Cut := ⟨31042,[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-7479166181771017),(-3229080932824647,-2959990855089260),(-10198862975142295,-9518938776799475),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]⟩
def f31042 : AnnotatedLeaf := [⟨⟨5443636908896625,[0, 9, 6, 2, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18733365096822655,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨17065499994877497,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6056620484470753,[2, 7, 1, 11, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨24758471552860404,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t31042 : CornerProof.Search := .done
def c31056 : Cut := ⟨31056,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-4759469388399738,-4079545190056918),(-2152720621883098,-1614540466412324),(-8159090380113836,-5439393586742557),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]⟩
def f31056 : AnnotatedLeaf := [⟨⟨7862944541451706,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1405839190703304,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨32993141117513319,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11410658386956832,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18385010801302773,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t31056 : CornerProof.Search := .done
def c31062 : Cut := ⟨31062,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-5439393586742557,-4759469388399738),(-2152720621883098,-1614540466412324),(-9518938776799475,-5439393586742557),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]⟩
def f31062 : AnnotatedLeaf := [⟨⟨7862944541451706,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1405839190703304,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨32993141117513319,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11410658386956832,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨18385010801302773,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t31062 : CornerProof.Search := .done
def c31064 : Cut := ⟨31064,[(60131020892241743,61310060517579817),(330720614907329582,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-8159090380113836,-5439393586742557),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-538180155470775,0)]⟩
def f31064 : AnnotatedLeaf := [⟨⟨2269087223128481,[0, 2, 7, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨3252778802006275,[2, 7, 10, 1, 11, 4, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨39886225792291680,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19942239990451664,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6707262230049834,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩]
def t31064 : CornerProof.Search := .done
def c31069 : Cut := ⟨31069,[(61310060517579817,62489100142917890),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-9518938776799475,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f31069 : AnnotatedLeaf := [⟨⟨8829685596831024,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13221969720575290,[2, 7, 10, 1, 11, 3, 5, 0, 9]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨11440402055244492,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨28930934595744275,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9634602069532853,[0, 9, 6, 2, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩]
def t31069 : CornerProof.Search := .done
def c31082 : Cut := ⟨31082,[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-679924198342820,0),(-1076360310941549,0)]⟩
def f31082 : AnnotatedLeaf := [⟨⟨19841503382087543,[0, 2, 7, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨10452623924200593,[0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6268745142796955,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18704618224113128,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16790103364729713,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩]
def t31082 : CornerProof.Search := .done
def c31086 : Cut := ⟨31086,[(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421),(-6799241983428197,-5439393586742557),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f31086 : AnnotatedLeaf := [⟨⟨3867981319744190,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6617539644775914,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨8862713978862157,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨6866997919246044,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨45842361175299628,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31086 : CornerProof.Search := .done
def c31126 : Cut := ⟨31126,[(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,14148475504056880),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f31126 : AnnotatedLeaf := [⟨⟨1081295103211642,[0, 2, 7, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13609256865395437,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11824131934601336,[0, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨22044195172643913,[5, 0, 6, 2, 1]⟩,.terminal⟩,⟨⟨23498714962075606,[9, 2, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t31126 : CornerProof.Search := .done
def c31140 : Cut := ⟨31140,[(58951981266903670,61310060517579817),(328952055469322472,336026293221350912),(0,3537118876014220),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-19037877553598949,-13598483966856393),(-2152720621883098,0),(-6799241983428197,-5439393586742557),(0,1076360310941548)]⟩
def f31140 : AnnotatedLeaf := [⟨⟨10802002889508673,[2, 7, 10, 1, 3, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9904848806133135,[4, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨2155184487196035,[4, 9, 6, 2, 1, 3]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22572087809529080,[4, 9, 6, 2, 1, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26623470045561011,[9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t31140 : CornerProof.Search := .done
def c31150 : Cut := ⟨31150,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-4079545190056918,-2719696793371279),(0,1076360310941548)]⟩
def f31150 : AnnotatedLeaf := [⟨⟨23171123796870146,[0, 2, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1554998413322652,[0, 2, 1, 11, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨24280336102791520,[0, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12662246433597679,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10388889291345935,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t31150 : CornerProof.Search := .done
def c31154 : Cut := ⟨31154,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3316048946263331,3537118876014220),(-6799241983428197,-6119317785085377),(-1076360310941549,0),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-3399620991714099,-2719696793371279),(0,538180155470774)]⟩
def f31154 : AnnotatedLeaf := [⟨⟨43460035399680508,[4, 12, 0, 2, 1, 3]⟩,(.rotate 3 .terminal)⟩,⟨⟨11299792662551169,[4, 12, 0, 9, 6, 2, 10, 1, 3]⟩,(.rotate 8 .terminal)⟩,⟨⟨9759898316667293,[4, 12, 0, 2, 7, 10, 1, 3]⟩,(.rotate 7 .terminal)⟩,⟨⟨5080500142089832,[5, 12, 0, 2, 1, 11, 8]⟩,(.rotate 3 .terminal)⟩,⟨⟨2457367516939132,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t31154 : CornerProof.Search := .done
def c31159 : Cut := ⟨31159,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(0,1076360310941548)]⟩
def f31159 : AnnotatedLeaf := [⟨⟨19043880436541585,[2, 7, 1, 11, 8, 4, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨2769968491657810,[4, 0, 6, 2, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨23532328797355654,[0, 6, 2, 10, 1, 11, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨9304711216160829,[0, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨17406705096212055,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31159 : CornerProof.Search := .done
def c31167 : Cut := ⟨31167,[(68384298269608258,70742377520284405),(337794852659358022,339563412097365133),(1768559438007110,7074237752028440),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-1076360310941549,0)]⟩
def f31167 : AnnotatedLeaf := [⟨⟨13856387391347766,[0, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18300534747835765,[0, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨703372261860318,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11390875490327535,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨27806424146556549,[0, 9, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def t31167 : CornerProof.Search := .done
def c31174 : Cut := ⟨31174,[(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]⟩
def f31174 : AnnotatedLeaf := [⟨⟨2773910765397594,[0, 2, 10, 1, 5, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4299905491161824,[9, 2, 1, 5, 6]⟩,.terminal⟩,⟨⟨25817444895522231,[0, 2, 3, 1, 5, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35960613457354301,[0, 2, 3, 1, 5]⟩,.terminal⟩,⟨⟨3205719428491985,[0, 2, 8, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t31174 : CornerProof.Search := .done
def c31176 : Cut := ⟨31176,[(14148475504056880,18864634005409174),(261746796825052290,265283915701066510),(7074237752028440,14148475504056880),(0,5439393586742556),(4305441243766194,4843621399236968),(-2039772595028460,-1359848396685640),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f31176 : AnnotatedLeaf := [⟨⟨226416201225423,[0, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35941442570576661,[0, 2, 7, 3, 1, 5, 4, 6]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨425041806070841,[9, 7, 3, 1, 4, 6]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨35448390213247449,[0, 7, 1, 5, 4]⟩,.terminal⟩,⟨⟨16303246807560,[0, 7, 10, 1, 5, 4, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t31176 : CornerProof.Search := .done
def cuts : List Cut := [c31024,c31027,c31040,c31042,c31056,c31062,c31064,c31069,c31082,c31086,c31126,c31140,c31150,c31154,c31159,c31167,c31174,c31176]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31024,t31024,c31024.box),(f31027,t31027,c31027.box),(f31040,t31040,c31040.box),(f31042,t31042,c31042.box),(f31056,t31056,c31056.box),(f31062,t31062,c31062.box),(f31064,t31064,c31064.box),(f31069,t31069,c31069.box),(f31082,t31082,c31082.box),(f31086,t31086,c31086.box),(f31126,t31126,c31126.box),(f31140,t31140,c31140.box),(f31150,t31150,c31150.box),(f31154,t31154,c31154.box),(f31159,t31159,c31159.box),(f31167,t31167,c31167.box),(f31174,t31174,c31174.box),(f31176,t31176,c31176.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31024 : FifthStrict.CornerKernel.rawCheck f31024 t31024 c31024.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31024 : StrictCut c31024 := physical c31024 f31024 t31024 check31024
theorem check31027 : FifthStrict.CornerKernel.rawCheck f31027 t31027 c31027.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31027 : StrictCut c31027 := physical c31027 f31027 t31027 check31027
theorem check31040 : FifthStrict.CornerKernel.rawCheck f31040 t31040 c31040.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31040 : StrictCut c31040 := physical c31040 f31040 t31040 check31040
theorem check31042 : FifthStrict.CornerKernel.rawCheck f31042 t31042 c31042.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31042 : StrictCut c31042 := physical c31042 f31042 t31042 check31042
theorem check31056 : FifthStrict.CornerKernel.rawCheck f31056 t31056 c31056.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31056 : StrictCut c31056 := physical c31056 f31056 t31056 check31056
theorem check31062 : FifthStrict.CornerKernel.rawCheck f31062 t31062 c31062.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31062 : StrictCut c31062 := physical c31062 f31062 t31062 check31062
theorem check31064 : FifthStrict.CornerKernel.rawCheck f31064 t31064 c31064.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31064 : StrictCut c31064 := physical c31064 f31064 t31064 check31064
theorem check31069 : FifthStrict.CornerKernel.rawCheck f31069 t31069 c31069.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31069 : StrictCut c31069 := physical c31069 f31069 t31069 check31069
theorem check31082 : FifthStrict.CornerKernel.rawCheck f31082 t31082 c31082.box = true := check_of_batch batchCheckOK 8 rfl
theorem area31082 : StrictCut c31082 := physical c31082 f31082 t31082 check31082
theorem check31086 : FifthStrict.CornerKernel.rawCheck f31086 t31086 c31086.box = true := check_of_batch batchCheckOK 9 rfl
theorem area31086 : StrictCut c31086 := physical c31086 f31086 t31086 check31086
theorem check31126 : FifthStrict.CornerKernel.rawCheck f31126 t31126 c31126.box = true := check_of_batch batchCheckOK 10 rfl
theorem area31126 : StrictCut c31126 := physical c31126 f31126 t31126 check31126
theorem check31140 : FifthStrict.CornerKernel.rawCheck f31140 t31140 c31140.box = true := check_of_batch batchCheckOK 11 rfl
theorem area31140 : StrictCut c31140 := physical c31140 f31140 t31140 check31140
theorem check31150 : FifthStrict.CornerKernel.rawCheck f31150 t31150 c31150.box = true := check_of_batch batchCheckOK 12 rfl
theorem area31150 : StrictCut c31150 := physical c31150 f31150 t31150 check31150
theorem check31154 : FifthStrict.CornerKernel.rawCheck f31154 t31154 c31154.box = true := check_of_batch batchCheckOK 13 rfl
theorem area31154 : StrictCut c31154 := physical c31154 f31154 t31154 check31154
theorem check31159 : FifthStrict.CornerKernel.rawCheck f31159 t31159 c31159.box = true := check_of_batch batchCheckOK 14 rfl
theorem area31159 : StrictCut c31159 := physical c31159 f31159 t31159 check31159
theorem check31167 : FifthStrict.CornerKernel.rawCheck f31167 t31167 c31167.box = true := check_of_batch batchCheckOK 15 rfl
theorem area31167 : StrictCut c31167 := physical c31167 f31167 t31167 check31167
theorem check31174 : FifthStrict.CornerKernel.rawCheck f31174 t31174 c31174.box = true := check_of_batch batchCheckOK 16 rfl
theorem area31174 : StrictCut c31174 := physical c31174 f31174 t31174 check31174
theorem check31176 : FifthStrict.CornerKernel.rawCheck f31176 t31176 c31176.box = true := check_of_batch batchCheckOK 17 rfl
theorem area31176 : StrictCut c31176 := physical c31176 f31176 t31176 check31176
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31024
  · exact area31027
  · exact area31040
  · exact area31042
  · exact area31056
  · exact area31062
  · exact area31064
  · exact area31069
  · exact area31082
  · exact area31086
  · exact area31126
  · exact area31140
  · exact area31150
  · exact area31154
  · exact area31159
  · exact area31167
  · exact area31174
  · exact area31176
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0689

import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0593
def c34939 : Cut := ⟨34939,[(73100456770960552,73689976583629588),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-12918559768513574,-12578597669342164),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-10225422953944712,-9687242798473938),(-2889677842956984,-2719696793371279),(-2152720621883098,-1614540466412324)]⟩
def f34939 : AnnotatedLeaf := [⟨⟨3293615425814637,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨44680534577048792,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4, 12]⟩,(.cut 0 6 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4851981737470030,[0, 9, 6, 2, 1, 11, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19231462297594474,[0, 9, 6, 2, 10, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t34939 : CornerProof.Search := .done
def c34958 : Cut := ⟨34958,[(0,1179039625338073),(433297062311741966,434181342030745521),(5305678314021330,7074237752028440),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(13992684042240130,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]⟩
def f34958 : AnnotatedLeaf := [⟨⟨14613868291645785,[8, 0, 2, 6, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨10868609265368647,[0, 2, 6, 10, 1, 11, 4, 8]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14264458279617889,[8, 12, 0, 2, 6, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨32310658201295614,[0, 2, 6, 10, 1, 7, 8, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t34958 : CornerProof.Search := .done
def c34959 : Cut := ⟨34959,[(0,9432317002704587),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def f34959 : AnnotatedLeaf := [⟨⟨9646030898715824,[8, 12, 2, 3, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨14020795871402147,[8, 0, 2, 6, 3, 10, 1, 11, 4]⟩,(.cut 1 7 true (.side 2 true) (.cut 4 6 true (.side 1 true) .terminal (.cut 1 5 true (.side 2 true) .terminal .terminal)) .terminal)⟩,⟨⟨9163735298531541,[2, 6, 10, 1, 8, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨39227031969278421,[8, 0, 2, 6, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t34959 : CornerProof.Search := .done
def c34960 : Cut := ⟨34960,[(2358079250676146,3537118876014219),(435949901468752631,436834181187756186),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8341792409797000,8610882487532388),(-16318180760227671,-13598483966856393),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f34960 : AnnotatedLeaf := [⟨⟨14613868291645785,[8, 0, 2, 6, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨10868609265368647,[0, 2, 6, 10, 1, 11, 4, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14264458279617889,[8, 12, 0, 2, 6, 10, 1, 11, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨32310658201295614,[0, 2, 6, 10, 1, 7, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t34960 : CornerProof.Search := .done
def c34964 : Cut := ⟨34964,[(4716158501352293,5895198126690366),(431528502873734856,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(10225422953944710,10763603109415485),(-17678029156913310,-16318180760227671),(15069044353181679,15338134430917066),(-5439393586742557,-2719696793371279),(2152720621883097,4054236941734932)]⟩
def f34964 : AnnotatedLeaf := [⟨⟨14613868291645785,[8, 0, 2, 6, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨10868609265368647,[0, 2, 6, 10, 1, 11, 4, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14264458279617889,[8, 12, 0, 2, 6, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨32310658201295614,[0, 2, 6, 10, 1, 7, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t34964 : CornerProof.Search := .done
def c34989 : Cut := ⟨34989,[(58951981266903670,61310060517579817),(339563412097365133,346637649849393573),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-7534522176590841,-6458161865649292),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(0,1076360310941548)]⟩
def f34989 : AnnotatedLeaf := [⟨⟨9287809468265598,[9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15134524674151013,[9, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22431199000226272,[12, 9, 6, 2, 1, 8]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25204060895285050,[4, 9, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t34989 : CornerProof.Search := .done
def c35012 : Cut := ⟨35012,[(66026219018932111,67205258644270184),(339563412097365133,340447691816368688),(5305678314021330,7074237752028440),(679924198342819,764914723135671),(-6458161865649292,-5398536930923051),(-3484611516506952,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f35012 : AnnotatedLeaf := [⟨⟨1008347165541781,[6, 2, 7, 1, 11, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨25989215788189843,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16789890163099058,[2, 10, 1, 11, 5, 12, 0, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨28270140921097251,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t35012 : CornerProof.Search := .done
def c35013 : Cut := ⟨35013,[(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(-2719696793371279,-2039772595028460),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f35013 : AnnotatedLeaf := [⟨⟨17936571065653228,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨27779177396590135,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨18228899573642987,[0, 9, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8112946002041584,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t35013 : CornerProof.Search := .done
def c35032 : Cut := ⟨35032,[(68089538363273739,68384298269608258),(341331971535372243,343100530973379353),(5305678314021330,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-7399977137723148),(-2719696793371279,-1359848396685640),(-8745427526400083,-8610882487532389),(-679924198342820,0),(-3229080932824647,-2152720621883098)]⟩
def f35032 : AnnotatedLeaf := [⟨⟨10345398343614702,[0, 9, 6, 2, 1, 11, 4, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨9776232197728520,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨28892900839297865,[0, 9, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨23043062657286846,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t35032 : CornerProof.Search := .done
def c35034 : Cut := ⟨35034,[(68384298269608258,69563337894946331),(342658391113877575,343100530973379353),(5305678314021330,6189958033024885),(2039772595028458,2719696793371278),(-7803612254326228,-7534522176590841),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(-339962099171410,0),(-2152720621883098,-1614540466412324)]⟩
def f35034 : AnnotatedLeaf := [⟨⟨10345398343614702,[0, 9, 6, 2, 1, 11, 4, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨9776232197728520,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨28892900839297865,[0, 9, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨23043062657286846,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 8 .terminal)⟩]
def t35034 : CornerProof.Search := .done
def c35036 : Cut := ⟨35036,[(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(2719696793371278,4079545190056917),(-8366891150664323,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f35036 : AnnotatedLeaf := [⟨⟨9868925429374248,[0, 9, 6, 2, 1, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨1199403985023269,[0, 9, 6, 2, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17166897224487754,[0, 9, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨43822367399042663,[0, 9, 6, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t35036 : CornerProof.Search := .done
def c35038 : Cut := ⟨35038,[(68384298269608258,70742377520284405),(342216251254375798,343100530973379353),(2652839157010665,3537118876014220),(-6799241983428197,-5439393586742557),(-6996342021120067,-6458161865649292),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f35038 : AnnotatedLeaf := [⟨⟨2030038316635476,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨22546123729014958,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨29730408600690162,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17751023391587338,[2, 7, 1, 3, 5, 12, 0, 6]⟩,(.rotate 7 .terminal)⟩]
def t35038 : CornerProof.Search := .done
def c35053 : Cut := ⟨35053,[(68973818082277294,69563337894946331),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-4759469388399738,-4079545190056918),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-8879972565267777,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f35053 : AnnotatedLeaf := [⟨⟨5900165085084717,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22531916083672821,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17523200571365485,[0, 9, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨26102312297804911,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 0 4 true (.side 5 true) .terminal .terminal)))⟩]
def t35053 : CornerProof.Search := .done
def c35087 : Cut := ⟨35087,[(70742377520284405,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,8842797190035550),(-10878787173485114,-9518938776799475),(-10763603109415486,-9687242798473938),(-6799241983428197,-5439393586742557),(-12916323731298583,-10763603109415486),(0,339962099171409),(-4305441243766195,-2152720621883098)]⟩
def f35087 : AnnotatedLeaf := [⟨⟨15687157869290697,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3615553123093746,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨35798845995977849,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16956037049565642,[0, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t35087 : CornerProof.Search := .done
def c35091 : Cut := ⟨35091,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-7534522176590841,-7265432098855454),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(-339962099171410,0),(-2152720621883098,-1076360310941549)]⟩
def f35091 : AnnotatedLeaf := [⟨⟨17358658334893369,[0, 6, 2, 1, 11, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14456841160737998,[0, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14814124329256256,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨25427970213040310,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t35091 : CornerProof.Search := .done
def c35102 : Cut := ⟨35102,[(73100456770960552,74279496396298625),(346195509989891795,346637649849393573),(5305678314021330,7074237752028440),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11032693187150874,-10763603109415486),(0,339962099171409),(-2690900777353873,-2152720621883098)]⟩
def f35102 : AnnotatedLeaf := [⟨⟨22110468631550822,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10389897366697637,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21699236302664337,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17857991737015138,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t35102 : CornerProof.Search := .done
def c35106 : Cut := ⟨35106,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(5305678314021330,7074237752028440),(-11558711371827934,-10878787173485114),(-9687242798473938,-8610882487532389),(-5439393586742557,-4759469388399738),(-10763603109415486,-9687242798473938),(0,679924198342819),(-2152720621883098,-1076360310941549)]⟩
def f35106 : AnnotatedLeaf := [⟨⟨9008363336164311,[0, 2, 7, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨34751915304984916,[0, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11468544197744653,[0, 6, 2, 7, 1, 11, 3, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨16828771199034054,[0, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t35106 : CornerProof.Search := .done
def c35114 : Cut := ⟨35114,[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(5305678314021330,7074237752028440),(-5439393586742557,-4759469388399738),(-9149062643003164,-9014517604135471),(-8159090380113836,-6799241983428197),(-10898148148283180,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f35114 : AnnotatedLeaf := [⟨⟨15687157869290697,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3615553123093746,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨35798845995977849,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16956037049565642,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩]
def t35114 : CornerProof.Search := .done
def cuts : List Cut := [c34939,c34958,c34959,c34960,c34964,c34989,c35012,c35013,c35032,c35034,c35036,c35038,c35053,c35087,c35091,c35102,c35106,c35114]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f34939,t34939,c34939.box),(f34958,t34958,c34958.box),(f34959,t34959,c34959.box),(f34960,t34960,c34960.box),(f34964,t34964,c34964.box),(f34989,t34989,c34989.box),(f35012,t35012,c35012.box),(f35013,t35013,c35013.box),(f35032,t35032,c35032.box),(f35034,t35034,c35034.box),(f35036,t35036,c35036.box),(f35038,t35038,c35038.box),(f35053,t35053,c35053.box),(f35087,t35087,c35087.box),(f35091,t35091,c35091.box),(f35102,t35102,c35102.box),(f35106,t35106,c35106.box),(f35114,t35114,c35114.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check34939 : FifthStrict.CornerKernel.rawCheck f34939 t34939 c34939.box = true := check_of_batch batchCheckOK 0 rfl
theorem area34939 : StrictCut c34939 := physical c34939 f34939 t34939 check34939
theorem check34958 : FifthStrict.CornerKernel.rawCheck f34958 t34958 c34958.box = true := check_of_batch batchCheckOK 1 rfl
theorem area34958 : StrictCut c34958 := physical c34958 f34958 t34958 check34958
theorem check34959 : FifthStrict.CornerKernel.rawCheck f34959 t34959 c34959.box = true := check_of_batch batchCheckOK 2 rfl
theorem area34959 : StrictCut c34959 := physical c34959 f34959 t34959 check34959
theorem check34960 : FifthStrict.CornerKernel.rawCheck f34960 t34960 c34960.box = true := check_of_batch batchCheckOK 3 rfl
theorem area34960 : StrictCut c34960 := physical c34960 f34960 t34960 check34960
theorem check34964 : FifthStrict.CornerKernel.rawCheck f34964 t34964 c34964.box = true := check_of_batch batchCheckOK 4 rfl
theorem area34964 : StrictCut c34964 := physical c34964 f34964 t34964 check34964
theorem check34989 : FifthStrict.CornerKernel.rawCheck f34989 t34989 c34989.box = true := check_of_batch batchCheckOK 5 rfl
theorem area34989 : StrictCut c34989 := physical c34989 f34989 t34989 check34989
theorem check35012 : FifthStrict.CornerKernel.rawCheck f35012 t35012 c35012.box = true := check_of_batch batchCheckOK 6 rfl
theorem area35012 : StrictCut c35012 := physical c35012 f35012 t35012 check35012
theorem check35013 : FifthStrict.CornerKernel.rawCheck f35013 t35013 c35013.box = true := check_of_batch batchCheckOK 7 rfl
theorem area35013 : StrictCut c35013 := physical c35013 f35013 t35013 check35013
theorem check35032 : FifthStrict.CornerKernel.rawCheck f35032 t35032 c35032.box = true := check_of_batch batchCheckOK 8 rfl
theorem area35032 : StrictCut c35032 := physical c35032 f35032 t35032 check35032
theorem check35034 : FifthStrict.CornerKernel.rawCheck f35034 t35034 c35034.box = true := check_of_batch batchCheckOK 9 rfl
theorem area35034 : StrictCut c35034 := physical c35034 f35034 t35034 check35034
theorem check35036 : FifthStrict.CornerKernel.rawCheck f35036 t35036 c35036.box = true := check_of_batch batchCheckOK 10 rfl
theorem area35036 : StrictCut c35036 := physical c35036 f35036 t35036 check35036
theorem check35038 : FifthStrict.CornerKernel.rawCheck f35038 t35038 c35038.box = true := check_of_batch batchCheckOK 11 rfl
theorem area35038 : StrictCut c35038 := physical c35038 f35038 t35038 check35038
theorem check35053 : FifthStrict.CornerKernel.rawCheck f35053 t35053 c35053.box = true := check_of_batch batchCheckOK 12 rfl
theorem area35053 : StrictCut c35053 := physical c35053 f35053 t35053 check35053
theorem check35087 : FifthStrict.CornerKernel.rawCheck f35087 t35087 c35087.box = true := check_of_batch batchCheckOK 13 rfl
theorem area35087 : StrictCut c35087 := physical c35087 f35087 t35087 check35087
theorem check35091 : FifthStrict.CornerKernel.rawCheck f35091 t35091 c35091.box = true := check_of_batch batchCheckOK 14 rfl
theorem area35091 : StrictCut c35091 := physical c35091 f35091 t35091 check35091
theorem check35102 : FifthStrict.CornerKernel.rawCheck f35102 t35102 c35102.box = true := check_of_batch batchCheckOK 15 rfl
theorem area35102 : StrictCut c35102 := physical c35102 f35102 t35102 check35102
theorem check35106 : FifthStrict.CornerKernel.rawCheck f35106 t35106 c35106.box = true := check_of_batch batchCheckOK 16 rfl
theorem area35106 : StrictCut c35106 := physical c35106 f35106 t35106 check35106
theorem check35114 : FifthStrict.CornerKernel.rawCheck f35114 t35114 c35114.box = true := check_of_batch batchCheckOK 17 rfl
theorem area35114 : StrictCut c35114 := physical c35114 f35114 t35114 check35114
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area34939
  · exact area34958
  · exact area34959
  · exact area34960
  · exact area34964
  · exact area34989
  · exact area35012
  · exact area35013
  · exact area35032
  · exact area35034
  · exact area35036
  · exact area35038
  · exact area35053
  · exact area35087
  · exact area35091
  · exact area35102
  · exact area35106
  · exact area35114
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0593

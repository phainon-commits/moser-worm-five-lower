import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0639
def c16244 : Cut := ⟨16244,[(70742377520284405,75458536021636699),(342658391113877575,343100530973379353),(3537118876014220,7074237752028440),(-4759469388399738,-4079545190056918),(-7803612254326228,-7534522176590841),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f16244 : AnnotatedLeaf := [⟨⟨6194435040832582,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨1228141347387270,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨18116219438795903,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22390425521260712,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24128372689651466,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16244 : CornerProof.Search := .done
def c16245 : Cut := ⟨16245,[(70742377520284405,75458536021636699),(342658391113877575,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-3399620991714099),(-7803612254326228,-7534522176590841),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f16245 : AnnotatedLeaf := [⟨⟨6194435040832582,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨1228141347387270,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨18116219438795903,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22390425521260712,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨24128372689651466,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16245 : CornerProof.Search := .done
def c16246 : Cut := ⟨16246,[(70742377520284405,75458536021636699),(342658391113877575,343100530973379353),(3537118876014220,7074237752028440),(-3399620991714099,-2719696793371279),(-7803612254326228,-7534522176590841),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f16246 : AnnotatedLeaf := [⟨⟨6194435040832582,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨1228141347387270,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨18116219438795903,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22390425521260712,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨24128372689651466,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16246 : CornerProof.Search := .done
def c16254 : Cut := ⟨16254,[(66026219018932111,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(-5439393586742557,-4079545190056918),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-1076360310941549,0)]⟩
def f16254 : AnnotatedLeaf := [⟨⟨9792338501355540,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨12996768600112974,[0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨2256909199248786,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨19209828282811451,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨27801749454399183,[0, 6, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t16254 : CornerProof.Search := .done
def c16256 : Cut := ⟨16256,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(-5439393586742557,-4079545190056918),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]⟩
def f16256 : AnnotatedLeaf := [⟨⟨9792338501355540,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12996768600112974,[0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2256909199248786,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨19209828282811451,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨27801749454399183,[0, 6, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.rotate 1 .terminal)⟩]
def t16256 : CornerProof.Search := .done
def c16260 : Cut := ⟨16260,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(-5439393586742557,-4079545190056918),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]⟩
def f16260 : AnnotatedLeaf := [⟨⟨9792338501355540,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩,⟨⟨12996768600112974,[0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2256909199248786,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19209828282811451,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨27801749454399183,[0, 6, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t16260 : CornerProof.Search := .done
def c16408 : Cut := ⟨16408,[(4716158501352293,5305678314021329),(123799160660497704,127336279536511924),(0,3537118876014220),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f16408 : AnnotatedLeaf := [⟨⟨11473171387614342,[7, 0, 2, 10, 1, 11, 6, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨21900140368831860,[9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨5052295219596819,[9, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨7177564564282445,[0, 8, 5, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨26454422497602467,[9, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t16408 : CornerProof.Search := .done
def c16409 : Cut := ⟨16409,[(4716158501352293,5305678314021329),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f16409 : AnnotatedLeaf := [⟨⟨11473171387614342,[7, 0, 2, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21900140368831860,[9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨5052295219596819,[9, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨7177564564282445,[0, 8, 5, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨26454422497602467,[9, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t16409 : CornerProof.Search := .done
def c16410 : Cut := ⟨16410,[(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f16410 : AnnotatedLeaf := [⟨⟨11473171387614342,[7, 0, 2, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨21900140368831860,[9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨5052295219596819,[9, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨7177564564282445,[0, 8, 5, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨26454422497602467,[9, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t16410 : CornerProof.Search := .done
def c16416 : Cut := ⟨16416,[(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f16416 : AnnotatedLeaf := [⟨⟨11473171387614342,[7, 0, 2, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨21900140368831860,[9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5052295219596819,[9, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨7177564564282445,[0, 8, 5, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨26454422497602467,[9, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t16416 : CornerProof.Search := .done
def c16417 : Cut := ⟨16417,[(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f16417 : AnnotatedLeaf := [⟨⟨6720914844997927,[9, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨32266796239357707,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22090517419061712,[9, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨1463954507855815,[9, 8, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨9515411026654773,[9, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t16417 : CornerProof.Search := .done
def c16418 : Cut := ⟨16418,[(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f16418 : AnnotatedLeaf := [⟨⟨11473171387614342,[7, 0, 2, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨21900140368831860,[9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨5052295219596819,[9, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨7177564564282445,[0, 8, 5, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨26454422497602467,[9, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t16418 : CornerProof.Search := .done
def c16426 : Cut := ⟨16426,[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(16318180760227669,16658142859399078),(-5919981710178518,-5650891632443131),(4759469388399736,5439393586742556),(-8610882487532389,-8341792409797002),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f16426 : AnnotatedLeaf := [⟨⟨25892734777055918,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1823825118996833,[0, 9, 5, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11195566840452246,[0, 2, 10, 1, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14872634086808737,[0, 8, 5, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨18272833214614200,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t16426 : CornerProof.Search := .done
def c16497 : Cut := ⟨16497,[(56593902016227524,58951981266903670),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f16497 : AnnotatedLeaf := [⟨⟨15453342129877538,[0, 9, 2, 8, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨612319565458051,[0, 9, 2, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨26282509795589788,[0, 2, 8, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨408541338037138,[0, 9, 7, 2, 8, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨29300881208965418,[0, 9, 2, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16497 : CornerProof.Search := .done
def c16498 : Cut := ⟨16498,[(56593902016227524,58951981266903670),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f16498 : AnnotatedLeaf := [⟨⟨27677264916791565,[0, 7, 2, 1, 11, 4, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8207670881230594,[0, 7, 2, 10, 1, 4, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1723010562434456,[0, 7, 2, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28519984314887530,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5929663362583789,[0, 9, 2, 10, 1, 11, 4, 6]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t16498 : CornerProof.Search := .done
def c16513 : Cut := ⟨16513,[(58362461454234633,58951981266903670),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f16513 : AnnotatedLeaf := [⟨⟨19243692993318502,[0, 9, 7, 8, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨8089441094983842,[0, 9, 7, 2, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25092792512933038,[0, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨330799120405558,[0, 9, 2, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨19300868316286994,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t16513 : CornerProof.Search := .done
def c16514 : Cut := ⟨16514,[(58362461454234633,58951981266903670),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f16514 : AnnotatedLeaf := [⟨⟨19243692993318502,[0, 9, 7, 8, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨8089441094983842,[0, 9, 7, 2, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25092792512933038,[0, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨330799120405558,[0, 9, 2, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨19300868316286994,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t16514 : CornerProof.Search := .done
def c16517 : Cut := ⟨16517,[(58951981266903670,61310060517579817),(208690013684838987,212227132560853208),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]⟩
def f16517 : AnnotatedLeaf := [⟨⟨426047730934700,[0, 7, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17770890336552832,[0, 2, 10, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18297216297754753,[0, 9, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4999376848110682,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨30564062824574968,[0, 9, 2, 10, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t16517 : CornerProof.Search := .done
def cuts : List Cut := [c16244,c16245,c16246,c16254,c16256,c16260,c16408,c16409,c16410,c16416,c16417,c16418,c16426,c16497,c16498,c16513,c16514,c16517]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16244,t16244,c16244.box),(f16245,t16245,c16245.box),(f16246,t16246,c16246.box),(f16254,t16254,c16254.box),(f16256,t16256,c16256.box),(f16260,t16260,c16260.box),(f16408,t16408,c16408.box),(f16409,t16409,c16409.box),(f16410,t16410,c16410.box),(f16416,t16416,c16416.box),(f16417,t16417,c16417.box),(f16418,t16418,c16418.box),(f16426,t16426,c16426.box),(f16497,t16497,c16497.box),(f16498,t16498,c16498.box),(f16513,t16513,c16513.box),(f16514,t16514,c16514.box),(f16517,t16517,c16517.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16244 : FifthStrict.CornerKernel.rawCheck f16244 t16244 c16244.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16244 : StrictCut c16244 := physical c16244 f16244 t16244 check16244
theorem check16245 : FifthStrict.CornerKernel.rawCheck f16245 t16245 c16245.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16245 : StrictCut c16245 := physical c16245 f16245 t16245 check16245
theorem check16246 : FifthStrict.CornerKernel.rawCheck f16246 t16246 c16246.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16246 : StrictCut c16246 := physical c16246 f16246 t16246 check16246
theorem check16254 : FifthStrict.CornerKernel.rawCheck f16254 t16254 c16254.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16254 : StrictCut c16254 := physical c16254 f16254 t16254 check16254
theorem check16256 : FifthStrict.CornerKernel.rawCheck f16256 t16256 c16256.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16256 : StrictCut c16256 := physical c16256 f16256 t16256 check16256
theorem check16260 : FifthStrict.CornerKernel.rawCheck f16260 t16260 c16260.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16260 : StrictCut c16260 := physical c16260 f16260 t16260 check16260
theorem check16408 : FifthStrict.CornerKernel.rawCheck f16408 t16408 c16408.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16408 : StrictCut c16408 := physical c16408 f16408 t16408 check16408
theorem check16409 : FifthStrict.CornerKernel.rawCheck f16409 t16409 c16409.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16409 : StrictCut c16409 := physical c16409 f16409 t16409 check16409
theorem check16410 : FifthStrict.CornerKernel.rawCheck f16410 t16410 c16410.box = true := check_of_batch batchCheckOK 8 rfl
theorem area16410 : StrictCut c16410 := physical c16410 f16410 t16410 check16410
theorem check16416 : FifthStrict.CornerKernel.rawCheck f16416 t16416 c16416.box = true := check_of_batch batchCheckOK 9 rfl
theorem area16416 : StrictCut c16416 := physical c16416 f16416 t16416 check16416
theorem check16417 : FifthStrict.CornerKernel.rawCheck f16417 t16417 c16417.box = true := check_of_batch batchCheckOK 10 rfl
theorem area16417 : StrictCut c16417 := physical c16417 f16417 t16417 check16417
theorem check16418 : FifthStrict.CornerKernel.rawCheck f16418 t16418 c16418.box = true := check_of_batch batchCheckOK 11 rfl
theorem area16418 : StrictCut c16418 := physical c16418 f16418 t16418 check16418
theorem check16426 : FifthStrict.CornerKernel.rawCheck f16426 t16426 c16426.box = true := check_of_batch batchCheckOK 12 rfl
theorem area16426 : StrictCut c16426 := physical c16426 f16426 t16426 check16426
theorem check16497 : FifthStrict.CornerKernel.rawCheck f16497 t16497 c16497.box = true := check_of_batch batchCheckOK 13 rfl
theorem area16497 : StrictCut c16497 := physical c16497 f16497 t16497 check16497
theorem check16498 : FifthStrict.CornerKernel.rawCheck f16498 t16498 c16498.box = true := check_of_batch batchCheckOK 14 rfl
theorem area16498 : StrictCut c16498 := physical c16498 f16498 t16498 check16498
theorem check16513 : FifthStrict.CornerKernel.rawCheck f16513 t16513 c16513.box = true := check_of_batch batchCheckOK 15 rfl
theorem area16513 : StrictCut c16513 := physical c16513 f16513 t16513 check16513
theorem check16514 : FifthStrict.CornerKernel.rawCheck f16514 t16514 c16514.box = true := check_of_batch batchCheckOK 16 rfl
theorem area16514 : StrictCut c16514 := physical c16514 f16514 t16514 check16514
theorem check16517 : FifthStrict.CornerKernel.rawCheck f16517 t16517 c16517.box = true := check_of_batch batchCheckOK 17 rfl
theorem area16517 : StrictCut c16517 := physical c16517 f16517 t16517 check16517
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16244
  · exact area16245
  · exact area16246
  · exact area16254
  · exact area16256
  · exact area16260
  · exact area16408
  · exact area16409
  · exact area16410
  · exact area16416
  · exact area16417
  · exact area16418
  · exact area16426
  · exact area16497
  · exact area16498
  · exact area16513
  · exact area16514
  · exact area16517
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0639

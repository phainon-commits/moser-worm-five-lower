import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0438
def c6884 : Cut := ⟨6884,[(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f6884 : AnnotatedLeaf := [⟨⟨18123399869744569,[4, 7, 0, 8, 5, 10, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨13447891075859011,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩,⟨⟨28422998396289167,[4, 7, 12, 9, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12063304696035188,[9, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t6884 : CornerProof.Search := .done
def c6900 : Cut := ⟨6900,[(63668139768255964,66026219018932111),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f6900 : AnnotatedLeaf := [⟨⟨22558751511580977,[0, 9, 8, 5, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨22617915984373722,[0, 9, 8, 5, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨544470638770626,[0, 9, 5, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨26336455903202609,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t6900 : CornerProof.Search := .done
def c6901 : Cut := ⟨6901,[(63668139768255964,66026219018932111),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f6901 : AnnotatedLeaf := [⟨⟨9944131209751562,[0, 8, 2, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14668380913117139,[0, 9, 2, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12513294282288893,[0, 9, 5, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨34931787632770341,[0, 9, 8, 5, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6901 : CornerProof.Search := .done
def c6904 : Cut := ⟨6904,[(63668139768255964,66026219018932111),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f6904 : AnnotatedLeaf := [⟨⟨22558751511580977,[0, 9, 8, 5, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨22617915984373722,[0, 9, 8, 5, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨544470638770626,[0, 9, 5, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨26336455903202609,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t6904 : CornerProof.Search := .done
def c6905 : Cut := ⟨6905,[(63668139768255964,66026219018932111),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f6905 : AnnotatedLeaf := [⟨⟨22558751511580977,[0, 9, 8, 5, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨22617915984373722,[0, 9, 8, 5, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨544470638770626,[0, 9, 5, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨26336455903202609,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t6905 : CornerProof.Search := .done
def c6908 : Cut := ⟨6908,[(63668139768255964,66026219018932111),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1614540466412324)]⟩
def f6908 : AnnotatedLeaf := [⟨⟨22558751511580977,[0, 9, 8, 5, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨22617915984373722,[0, 9, 8, 5, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨544470638770626,[0, 9, 5, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨26336455903202609,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t6908 : CornerProof.Search := .done
def c6945 : Cut := ⟨6945,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-4305441243766195,0),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f6945 : AnnotatedLeaf := [⟨⟨18134899991646046,[0, 9, 7, 1, 3, 5, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6690738342873027,[0, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨25748509845264342,[0, 7, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨21483445858144519,[0, 2, 10, 1, 3, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t6945 : CornerProof.Search := .done
def c6951 : Cut := ⟨6951,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f6951 : AnnotatedLeaf := [⟨⟨4810795278853409,[0, 9, 2, 7, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨3671072058203608,[0, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1142710800559195,[0, 2, 7, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨62433015900311722,[0, 2, 7, 1, 3, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t6951 : CornerProof.Search := .done
def c6955 : Cut := ⟨6955,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8261040706750428,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f6955 : AnnotatedLeaf := [⟨⟨4810795278853409,[0, 9, 2, 7, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨3671072058203608,[0, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1142710800559195,[0, 2, 7, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨62433015900311722,[0, 2, 7, 1, 3, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t6955 : CornerProof.Search := .done
def c6988 : Cut := ⟨6988,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-6458161865649292),(-18527934404841835,-18357953355256130),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f6988 : AnnotatedLeaf := [⟨⟨4895112454004666,[4, 9, 6, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨24106017853730719,[4, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨39502492187054645,[4, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨3553971543137904,[2, 10, 1, 11, 3, 4, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t6988 : CornerProof.Search := .done
def c7016 : Cut := ⟨7016,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-19037877553598949,-18357953355256130),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f7016 : AnnotatedLeaf := [⟨⟨15379639965370883,[4, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8724545415791875,[4, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7834913136427580,[4, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨40118495520337596,[4, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t7016 : CornerProof.Search := .done
def c7026 : Cut := ⟨7026,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-19037877553598949,-18357953355256130),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7026 : AnnotatedLeaf := [⟨⟨8810451767638404,[6, 2, 10, 1, 11, 3, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14589622568552439,[0, 6, 2, 10, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨29211253913042070,[6, 2, 10, 1, 11, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19446265788695021,[6, 2, 10, 1, 8, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t7026 : CornerProof.Search := .done
def c7033 : Cut := ⟨7033,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-8478813167451853,-6458161865649292),(-19037877553598949,-18357953355256130),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f7033 : AnnotatedLeaf := [⟨⟨16161219504574702,[4, 0, 9, 6, 2, 1, 11]⟩,(.rotate 5 .terminal)⟩,⟨⟨13101987039866331,[6, 2, 1, 11, 5, 0, 9]⟩,(.rotate 2 .terminal)⟩,⟨⟨7733458133692404,[4, 9, 6, 2, 1, 11]⟩,(.rotate 4 .terminal)⟩,⟨⟨35060929359794497,[6, 2, 10, 1, 11, 3, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t7033 : CornerProof.Search := .done
def c7036 : Cut := ⟨7036,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-19037877553598949,-18357953355256130),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]⟩
def f7036 : AnnotatedLeaf := [⟨⟨13739894112852063,[6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11572494566429906,[4, 6, 2, 10, 1, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨37510059399155769,[4, 0, 6, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9235145959490197,[4, 6, 2, 10, 1, 8]⟩,(.rotate 1 .terminal)⟩]
def t7036 : CornerProof.Search := .done
def c7037 : Cut := ⟨7037,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-19037877553598949,-18357953355256130),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f7037 : AnnotatedLeaf := [⟨⟨13739894112852063,[6, 2, 7, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11572494566429906,[4, 6, 2, 10, 1, 5]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨37510059399155769,[4, 0, 6, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9235145959490197,[4, 6, 2, 10, 1, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t7037 : CornerProof.Search := .done
def c7038 : Cut := ⟨7038,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-19037877553598949,-18357953355256130),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f7038 : AnnotatedLeaf := [⟨⟨11511989173810544,[6, 2, 1, 11, 3, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38302099971631638,[6, 2, 10, 1, 11, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18675546174157580,[6, 2, 10, 1, 8, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3567958718328171,[4, 9, 6, 2, 7, 1, 3]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t7038 : CornerProof.Search := .done
def c7039 : Cut := ⟨7039,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-19037877553598949,-18357953355256130),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f7039 : AnnotatedLeaf := [⟨⟨11511989173810544,[6, 2, 1, 11, 3, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38302099971631638,[6, 2, 10, 1, 11, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18675546174157580,[6, 2, 10, 1, 8, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3567958718328171,[4, 9, 6, 2, 7, 1, 3]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t7039 : CornerProof.Search := .done
def c7042 : Cut := ⟨7042,[(73100456770960552,73689976583629588),(346195509989891795,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-9418152720738551,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-9753842029763491),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f7042 : AnnotatedLeaf := [⟨⟨11981526112279284,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6681702392638265,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15358308395519865,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨38036057137490521,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 5 true (.side 1 true) .terminal .terminal))⟩]
def t7042 : CornerProof.Search := .done
def cuts : List Cut := [c6884,c6900,c6901,c6904,c6905,c6908,c6945,c6951,c6955,c6988,c7016,c7026,c7033,c7036,c7037,c7038,c7039,c7042]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6884,t6884,c6884.box),(f6900,t6900,c6900.box),(f6901,t6901,c6901.box),(f6904,t6904,c6904.box),(f6905,t6905,c6905.box),(f6908,t6908,c6908.box),(f6945,t6945,c6945.box),(f6951,t6951,c6951.box),(f6955,t6955,c6955.box),(f6988,t6988,c6988.box),(f7016,t7016,c7016.box),(f7026,t7026,c7026.box),(f7033,t7033,c7033.box),(f7036,t7036,c7036.box),(f7037,t7037,c7037.box),(f7038,t7038,c7038.box),(f7039,t7039,c7039.box),(f7042,t7042,c7042.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6884 : FifthStrict.CornerKernel.rawCheck f6884 t6884 c6884.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6884 : StrictCut c6884 := physical c6884 f6884 t6884 check6884
theorem check6900 : FifthStrict.CornerKernel.rawCheck f6900 t6900 c6900.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6900 : StrictCut c6900 := physical c6900 f6900 t6900 check6900
theorem check6901 : FifthStrict.CornerKernel.rawCheck f6901 t6901 c6901.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6901 : StrictCut c6901 := physical c6901 f6901 t6901 check6901
theorem check6904 : FifthStrict.CornerKernel.rawCheck f6904 t6904 c6904.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6904 : StrictCut c6904 := physical c6904 f6904 t6904 check6904
theorem check6905 : FifthStrict.CornerKernel.rawCheck f6905 t6905 c6905.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6905 : StrictCut c6905 := physical c6905 f6905 t6905 check6905
theorem check6908 : FifthStrict.CornerKernel.rawCheck f6908 t6908 c6908.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6908 : StrictCut c6908 := physical c6908 f6908 t6908 check6908
theorem check6945 : FifthStrict.CornerKernel.rawCheck f6945 t6945 c6945.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6945 : StrictCut c6945 := physical c6945 f6945 t6945 check6945
theorem check6951 : FifthStrict.CornerKernel.rawCheck f6951 t6951 c6951.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6951 : StrictCut c6951 := physical c6951 f6951 t6951 check6951
theorem check6955 : FifthStrict.CornerKernel.rawCheck f6955 t6955 c6955.box = true := check_of_batch batchCheckOK 8 rfl
theorem area6955 : StrictCut c6955 := physical c6955 f6955 t6955 check6955
theorem check6988 : FifthStrict.CornerKernel.rawCheck f6988 t6988 c6988.box = true := check_of_batch batchCheckOK 9 rfl
theorem area6988 : StrictCut c6988 := physical c6988 f6988 t6988 check6988
theorem check7016 : FifthStrict.CornerKernel.rawCheck f7016 t7016 c7016.box = true := check_of_batch batchCheckOK 10 rfl
theorem area7016 : StrictCut c7016 := physical c7016 f7016 t7016 check7016
theorem check7026 : FifthStrict.CornerKernel.rawCheck f7026 t7026 c7026.box = true := check_of_batch batchCheckOK 11 rfl
theorem area7026 : StrictCut c7026 := physical c7026 f7026 t7026 check7026
theorem check7033 : FifthStrict.CornerKernel.rawCheck f7033 t7033 c7033.box = true := check_of_batch batchCheckOK 12 rfl
theorem area7033 : StrictCut c7033 := physical c7033 f7033 t7033 check7033
theorem check7036 : FifthStrict.CornerKernel.rawCheck f7036 t7036 c7036.box = true := check_of_batch batchCheckOK 13 rfl
theorem area7036 : StrictCut c7036 := physical c7036 f7036 t7036 check7036
theorem check7037 : FifthStrict.CornerKernel.rawCheck f7037 t7037 c7037.box = true := check_of_batch batchCheckOK 14 rfl
theorem area7037 : StrictCut c7037 := physical c7037 f7037 t7037 check7037
theorem check7038 : FifthStrict.CornerKernel.rawCheck f7038 t7038 c7038.box = true := check_of_batch batchCheckOK 15 rfl
theorem area7038 : StrictCut c7038 := physical c7038 f7038 t7038 check7038
theorem check7039 : FifthStrict.CornerKernel.rawCheck f7039 t7039 c7039.box = true := check_of_batch batchCheckOK 16 rfl
theorem area7039 : StrictCut c7039 := physical c7039 f7039 t7039 check7039
theorem check7042 : FifthStrict.CornerKernel.rawCheck f7042 t7042 c7042.box = true := check_of_batch batchCheckOK 17 rfl
theorem area7042 : StrictCut c7042 := physical c7042 f7042 t7042 check7042
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6884
  · exact area6900
  · exact area6901
  · exact area6904
  · exact area6905
  · exact area6908
  · exact area6945
  · exact area6951
  · exact area6955
  · exact area6988
  · exact area7016
  · exact area7026
  · exact area7033
  · exact area7036
  · exact area7037
  · exact area7038
  · exact area7039
  · exact area7042
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0438

import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0618
def c8081 : Cut := ⟨8081,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f8081 : AnnotatedLeaf := [⟨⟨1215556271187623,[0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨16130946019649141,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨32491023947354224,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20030352088498836,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2189715711238109,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t8081 : CornerProof.Search := .done
def c8083 : Cut := ⟨8083,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f8083 : AnnotatedLeaf := [⟨⟨10977387758747664,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨2188562933848690,[0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨11438330460033094,[0, 6, 2, 7, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨43940800251797085,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3512512633501401,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t8083 : CornerProof.Search := .done
def c8145 : Cut := ⟨8145,[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,10743702243094091),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f8145 : AnnotatedLeaf := [⟨⟨5385788434714055,[0, 8, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5788548520326696,[4, 7, 0, 8, 10, 1, 11]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9979678898138945,[9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11772383857272976,[4, 7, 0, 2, 10, 1, 11, 6]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨39131194327475261,[9, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t8145 : CornerProof.Search := .done
def c8203 : Cut := ⟨8203,[(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(8072702332061613,8610882487532388),(6799241983428195,8159090380113834),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f8203 : AnnotatedLeaf := [⟨⟨7502347156313865,[7, 0, 9, 8, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨4016080568178322,[7, 0, 9, 8, 5, 3, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨12689757565303792,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22825255874345403,[0, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨25024152873786552,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t8203 : CornerProof.Search := .done
def c8210 : Cut := ⟨8210,[(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(8072702332061613,8610882487532388),(5439393586742556,6799241983428195),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f8210 : AnnotatedLeaf := [⟨⟨7502347156313865,[7, 0, 9, 8, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨4016080568178322,[7, 0, 9, 8, 5, 3, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨12689757565303792,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22825255874345403,[0, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨25024152873786552,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t8210 : CornerProof.Search := .done
def c8238 : Cut := ⟨8238,[(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(1359848396685639,2719696793371278),(0,2152720621883097)]⟩
def f8238 : AnnotatedLeaf := [⟨⟨1509625906529792,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨14354152748165676,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨11784005510439812,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨4904857023514310,[0, 9, 2, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨39504952849278344,[0, 9, 8, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 9 true) (.cut 2 6 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t8238 : CornerProof.Search := .done
def c8239 : Cut := ⟨8239,[(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f8239 : AnnotatedLeaf := [⟨⟨1509625906529792,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨14354152748165676,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨11784005510439812,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨4904857023514310,[0, 9, 2, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 3 8 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨39504952849278344,[0, 9, 8, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 7 true (.side 8 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t8239 : CornerProof.Search := .done
def c8240 : Cut := ⟨8240,[(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(0,2152720621883097)]⟩
def f8240 : AnnotatedLeaf := [⟨⟨1509625906529792,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨14354152748165676,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨11784005510439812,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨4904857023514310,[0, 9, 2, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨39504952849278344,[0, 9, 8, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 9 true) (.cut 2 6 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t8240 : CornerProof.Search := .done
def c8241 : Cut := ⟨8241,[(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]⟩
def f8241 : AnnotatedLeaf := [⟨⟨1509625906529792,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.rotate 6 .terminal)⟩,⟨⟨14354152748165676,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.rotate 6 .terminal)⟩,⟨⟨11784005510439812,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4904857023514310,[0, 9, 2, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 3 8 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨39504952849278344,[0, 9, 8, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 7 true (.side 8 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t8241 : CornerProof.Search := .done
def c8269 : Cut := ⟨8269,[(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(14278408165199210,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(2039772595028458,2719696793371278),(-1883630544147711,-1614540466412324)]⟩
def f8269 : AnnotatedLeaf := [⟨⟨5442057339821356,[0, 9, 2, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5601566624057099,[0, 9, 8, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨625905808641121,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20282709095861924,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨40105355169546434,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t8269 : CornerProof.Search := .done
def c8271 : Cut := ⟨8271,[(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,15638256561884849),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(2039772595028458,2719696793371278),(-1883630544147711,-1614540466412324)]⟩
def f8271 : AnnotatedLeaf := [⟨⟨6168809991272783,[0, 2, 10, 1, 6, 12]⟩,.terminal⟩,⟨⟨1010692497123220,[0, 7, 8, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18942661892758990,[0, 2, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7182580716758788,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨38752848940014153,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t8271 : CornerProof.Search := .done
def c8273 : Cut := ⟨8273,[(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,15638256561884849),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2039772595028458,2719696793371278),(-1883630544147711,-1614540466412324)]⟩
def f8273 : AnnotatedLeaf := [⟨⟨6168809991272783,[0, 2, 10, 1, 6, 12]⟩,.terminal⟩,⟨⟨1010692497123220,[0, 7, 8, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18942661892758990,[0, 2, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7182580716758788,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨38752848940014153,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t8273 : CornerProof.Search := .done
def c8280 : Cut := ⟨8280,[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(1768559438007110,3537118876014220),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f8280 : AnnotatedLeaf := [⟨⟨12490322622053272,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨24636049256170544,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6470977957267283,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21140969876682709,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7319274325754126,[2, 7, 10, 1, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t8280 : CornerProof.Search := .done
def c8292 : Cut := ⟨8292,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f8292 : AnnotatedLeaf := [⟨⟨23833532950673441,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1139853931985662,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨19569042037599001,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22098329809259193,[2, 7, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5416835308410636,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t8292 : CornerProof.Search := .done
def c8293 : Cut := ⟨8293,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f8293 : AnnotatedLeaf := [⟨⟨23833532950673441,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1139853931985662,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨19569042037599001,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22098329809259193,[2, 7, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5416835308410636,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t8293 : CornerProof.Search := .done
def c8300 : Cut := ⟨8300,[(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3094979016512442,3537118876014220),(0,1359848396685639),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f8300 : AnnotatedLeaf := [⟨⟨8181003102641771,[0, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4431743726970023,[0, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5654975718412987,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨16073473691351498,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨37716397798551654,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t8300 : CornerProof.Search := .done
def c8301 : Cut := ⟨8301,[(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3094979016512442,3537118876014220),(0,1359848396685639),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f8301 : AnnotatedLeaf := [⟨⟨8181003102641771,[0, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4431743726970023,[0, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5654975718412987,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨16073473691351498,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨37716397798551654,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t8301 : CornerProof.Search := .done
def c8304 : Cut := ⟨8304,[(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(2039772595028458,2719696793371278),(-1883630544147711,-1614540466412324)]⟩
def f8304 : AnnotatedLeaf := [⟨⟨9489322060814772,[0, 9, 7, 8, 10, 1, 3, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨14372193952100140,[0, 9, 8, 1, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨3947041326655536,[0, 2, 10, 1, 3, 6, 12]⟩,.terminal⟩,⟨⟨23998889492492579,[0, 9, 2, 10, 1, 3, 6, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨20250147205864907,[0, 2, 10, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t8304 : CornerProof.Search := .done
def cuts : List Cut := [c8081,c8083,c8145,c8203,c8210,c8238,c8239,c8240,c8241,c8269,c8271,c8273,c8280,c8292,c8293,c8300,c8301,c8304]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f8081,t8081,c8081.box),(f8083,t8083,c8083.box),(f8145,t8145,c8145.box),(f8203,t8203,c8203.box),(f8210,t8210,c8210.box),(f8238,t8238,c8238.box),(f8239,t8239,c8239.box),(f8240,t8240,c8240.box),(f8241,t8241,c8241.box),(f8269,t8269,c8269.box),(f8271,t8271,c8271.box),(f8273,t8273,c8273.box),(f8280,t8280,c8280.box),(f8292,t8292,c8292.box),(f8293,t8293,c8293.box),(f8300,t8300,c8300.box),(f8301,t8301,c8301.box),(f8304,t8304,c8304.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check8081 : FifthStrict.CornerKernel.rawCheck f8081 t8081 c8081.box = true := check_of_batch batchCheckOK 0 rfl
theorem area8081 : StrictCut c8081 := physical c8081 f8081 t8081 check8081
theorem check8083 : FifthStrict.CornerKernel.rawCheck f8083 t8083 c8083.box = true := check_of_batch batchCheckOK 1 rfl
theorem area8083 : StrictCut c8083 := physical c8083 f8083 t8083 check8083
theorem check8145 : FifthStrict.CornerKernel.rawCheck f8145 t8145 c8145.box = true := check_of_batch batchCheckOK 2 rfl
theorem area8145 : StrictCut c8145 := physical c8145 f8145 t8145 check8145
theorem check8203 : FifthStrict.CornerKernel.rawCheck f8203 t8203 c8203.box = true := check_of_batch batchCheckOK 3 rfl
theorem area8203 : StrictCut c8203 := physical c8203 f8203 t8203 check8203
theorem check8210 : FifthStrict.CornerKernel.rawCheck f8210 t8210 c8210.box = true := check_of_batch batchCheckOK 4 rfl
theorem area8210 : StrictCut c8210 := physical c8210 f8210 t8210 check8210
theorem check8238 : FifthStrict.CornerKernel.rawCheck f8238 t8238 c8238.box = true := check_of_batch batchCheckOK 5 rfl
theorem area8238 : StrictCut c8238 := physical c8238 f8238 t8238 check8238
theorem check8239 : FifthStrict.CornerKernel.rawCheck f8239 t8239 c8239.box = true := check_of_batch batchCheckOK 6 rfl
theorem area8239 : StrictCut c8239 := physical c8239 f8239 t8239 check8239
theorem check8240 : FifthStrict.CornerKernel.rawCheck f8240 t8240 c8240.box = true := check_of_batch batchCheckOK 7 rfl
theorem area8240 : StrictCut c8240 := physical c8240 f8240 t8240 check8240
theorem check8241 : FifthStrict.CornerKernel.rawCheck f8241 t8241 c8241.box = true := check_of_batch batchCheckOK 8 rfl
theorem area8241 : StrictCut c8241 := physical c8241 f8241 t8241 check8241
theorem check8269 : FifthStrict.CornerKernel.rawCheck f8269 t8269 c8269.box = true := check_of_batch batchCheckOK 9 rfl
theorem area8269 : StrictCut c8269 := physical c8269 f8269 t8269 check8269
theorem check8271 : FifthStrict.CornerKernel.rawCheck f8271 t8271 c8271.box = true := check_of_batch batchCheckOK 10 rfl
theorem area8271 : StrictCut c8271 := physical c8271 f8271 t8271 check8271
theorem check8273 : FifthStrict.CornerKernel.rawCheck f8273 t8273 c8273.box = true := check_of_batch batchCheckOK 11 rfl
theorem area8273 : StrictCut c8273 := physical c8273 f8273 t8273 check8273
theorem check8280 : FifthStrict.CornerKernel.rawCheck f8280 t8280 c8280.box = true := check_of_batch batchCheckOK 12 rfl
theorem area8280 : StrictCut c8280 := physical c8280 f8280 t8280 check8280
theorem check8292 : FifthStrict.CornerKernel.rawCheck f8292 t8292 c8292.box = true := check_of_batch batchCheckOK 13 rfl
theorem area8292 : StrictCut c8292 := physical c8292 f8292 t8292 check8292
theorem check8293 : FifthStrict.CornerKernel.rawCheck f8293 t8293 c8293.box = true := check_of_batch batchCheckOK 14 rfl
theorem area8293 : StrictCut c8293 := physical c8293 f8293 t8293 check8293
theorem check8300 : FifthStrict.CornerKernel.rawCheck f8300 t8300 c8300.box = true := check_of_batch batchCheckOK 15 rfl
theorem area8300 : StrictCut c8300 := physical c8300 f8300 t8300 check8300
theorem check8301 : FifthStrict.CornerKernel.rawCheck f8301 t8301 c8301.box = true := check_of_batch batchCheckOK 16 rfl
theorem area8301 : StrictCut c8301 := physical c8301 f8301 t8301 check8301
theorem check8304 : FifthStrict.CornerKernel.rawCheck f8304 t8304 c8304.box = true := check_of_batch batchCheckOK 17 rfl
theorem area8304 : StrictCut c8304 := physical c8304 f8304 t8304 check8304
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area8081
  · exact area8083
  · exact area8145
  · exact area8203
  · exact area8210
  · exact area8238
  · exact area8239
  · exact area8240
  · exact area8241
  · exact area8269
  · exact area8271
  · exact area8273
  · exact area8280
  · exact area8292
  · exact area8293
  · exact area8300
  · exact area8301
  · exact area8304
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0618

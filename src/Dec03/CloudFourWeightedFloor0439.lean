import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0439
def c7058 : Cut := ⟨7058,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-8772042899477916),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f7058 : AnnotatedLeaf := [⟨⟨30928050448179284,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9676251647158801,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18620595071564852,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12832696871024997,[0, 6, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t7058 : CornerProof.Search := .done
def c7060 : Cut := ⟨7060,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-8701225416633380),(-2719696793371279,-1359848396685640),(-2152720621883098,-87495212984613)]⟩
def f7060 : AnnotatedLeaf := [⟨⟨186246975079456,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩,⟨⟨23619583505623697,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨563615549417440,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨47688148007807341,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t7060 : CornerProof.Search := .done
def c7068 : Cut := ⟨7068,[(73689976583629588,74279496396298625),(346195509989891795,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-9418152720738551,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-9823056951716623),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f7068 : AnnotatedLeaf := [⟨⟨11981526112279284,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6681702392638265,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15358308395519865,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨38036057137490521,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 5 true (.side 1 true) .terminal .terminal))⟩]
def t7068 : CornerProof.Search := .done
def c7083 : Cut := ⟨7083,[(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f7083 : AnnotatedLeaf := [⟨⟨4795026190163354,[9, 2, 1, 11, 8, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20720872734347302,[8, 9, 2, 6, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨31740353801343350,[9, 2, 6, 10, 1, 8, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14801341312073928,[9, 2, 6, 1, 4, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t7083 : CornerProof.Search := .done
def c7089 : Cut := ⟨7089,[(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f7089 : AnnotatedLeaf := [⟨⟨17924467533646106,[9, 2, 1, 11, 8, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16703773916291549,[9, 2, 6, 1, 11, 4, 8, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28282136060546369,[9, 2, 6, 10, 1, 4, 8, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9147216527443910,[8, 9, 2, 10, 1, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t7089 : CornerProof.Search := .done
def c7107 : Cut := ⟨7107,[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-16133392663197106,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f7107 : AnnotatedLeaf := [⟨⟨5412677806820108,[8, 5, 1, 11, 4, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨19465743893131674,[0, 8, 5, 10, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨21765144955737778,[4, 9, 2, 1, 6]⟩,.terminal⟩,⟨⟨25414027382238375,[8, 5, 10, 1, 6, 4, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩]
def t7107 : CornerProof.Search := .done
def c7112 : Cut := ⟨7112,[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7112 : AnnotatedLeaf := [⟨⟨29671593318938960,[0, 8, 5, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14941140250266912,[0, 2, 10, 1, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19186008799620913,[0, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8258851669101148,[0, 7, 2, 10, 1, 6, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t7112 : CornerProof.Search := .done
def c7132 : Cut := ⟨7132,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7132 : AnnotatedLeaf := [⟨⟨19643618064192173,[0, 8, 5, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨7434898525043036,[0, 2, 10, 1, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24615747990414828,[0, 8, 10, 1, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20363329458277896,[0, 9, 2, 1, 11, 6, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t7132 : CornerProof.Search := .done
def c7149 : Cut := ⟨7149,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-4305441243766195,0)]⟩
def f7149 : AnnotatedLeaf := [⟨⟨152925958329249,[0, 2, 11, 7, 12]⟩,.terminal⟩,⟨⟨18845775971061504,[0, 5, 11, 7, 12]⟩,.terminal⟩,⟨⟨39273021647809218,[5, 10, 1, 7, 0]⟩,.terminal⟩,⟨⟨13785870460727963,[0, 9, 5, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t7149 : CornerProof.Search := .done
def c7155 : Cut := ⟨7155,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-4305441243766195,0)]⟩
def f7155 : AnnotatedLeaf := [⟨⟨152925958329249,[0, 2, 11, 7, 12]⟩,.terminal⟩,⟨⟨18845775971061504,[0, 5, 11, 7, 12]⟩,.terminal⟩,⟨⟨39273021647809218,[5, 10, 1, 7, 0]⟩,.terminal⟩,⟨⟨13785870460727963,[0, 9, 5, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t7155 : CornerProof.Search := .done
def c7178 : Cut := ⟨7178,[(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(-12238635570170754,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291)]⟩
def f7178 : AnnotatedLeaf := [⟨⟨38598226779225996,[7, 0, 2, 5, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨17003951657707531,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨13694228909667219,[7, 0, 2, 10, 1, 6, 4]⟩,.terminal⟩,⟨⟨2761186691327188,[7, 0, 2, 3, 10, 1, 11, 6, 4]⟩,.terminal⟩]
def t7178 : CornerProof.Search := .done
def c7183 : Cut := ⟨7183,[(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f7183 : AnnotatedLeaf := [⟨⟨11251706396312331,[0, 8, 5, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩,⟨⟨11541392119401141,[0, 8, 3, 10, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩,⟨⟨12327982254677391,[7, 0, 8, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨36936513267537072,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩]
def t7183 : CornerProof.Search := .done
def c7189 : Cut := ⟨7189,[(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f7189 : AnnotatedLeaf := [⟨⟨13707509844824349,[7, 0, 8, 3, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨18030892853045235,[9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨9901137479752211,[0, 2, 5, 3, 10, 1, 11, 4, 7]⟩,(.cut 1 6 true (.side 5 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨30418053860306138,[9, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t7189 : CornerProof.Search := .done
def c7190 : Cut := ⟨7190,[(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]⟩
def f7190 : AnnotatedLeaf := [⟨⟨11251706396312331,[0, 8, 5, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩,⟨⟨11541392119401141,[0, 8, 3, 10, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩,⟨⟨12327982254677391,[7, 0, 8, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨36936513267537072,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩]
def t7190 : CornerProof.Search := .done
def c7191 : Cut := ⟨7191,[(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f7191 : AnnotatedLeaf := [⟨⟨11251706396312331,[0, 8, 5, 10, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨11541392119401141,[0, 8, 3, 10, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩,⟨⟨12327982254677391,[7, 0, 8, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨36936513267537072,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩]
def t7191 : CornerProof.Search := .done
def c7197 : Cut := ⟨7197,[(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]⟩
def f7197 : AnnotatedLeaf := [⟨⟨11251706396312331,[0, 8, 5, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩,⟨⟨11541392119401141,[0, 8, 3, 10, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩,⟨⟨12327982254677391,[7, 0, 8, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨36936513267537072,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩]
def t7197 : CornerProof.Search := .done
def c7200 : Cut := ⟨7200,[(58951981266903670,60131020892241743),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-538180155470775,0)]⟩
def f7200 : AnnotatedLeaf := [⟨⟨7549821452506794,[2, 7, 10, 1, 11, 3, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2604702459551454,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16535970459230041,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨45367099666639645,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t7200 : CornerProof.Search := .done
def c7202 : Cut := ⟨7202,[(58951981266903670,60131020892241743),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-538180155470775,0)]⟩
def f7202 : AnnotatedLeaf := [⟨⟨7549821452506794,[2, 7, 10, 1, 11, 3, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2604702459551454,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16535970459230041,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨45367099666639645,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t7202 : CornerProof.Search := .done
def cuts : List Cut := [c7058,c7060,c7068,c7083,c7089,c7107,c7112,c7132,c7149,c7155,c7178,c7183,c7189,c7190,c7191,c7197,c7200,c7202]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f7058,t7058,c7058.box),(f7060,t7060,c7060.box),(f7068,t7068,c7068.box),(f7083,t7083,c7083.box),(f7089,t7089,c7089.box),(f7107,t7107,c7107.box),(f7112,t7112,c7112.box),(f7132,t7132,c7132.box),(f7149,t7149,c7149.box),(f7155,t7155,c7155.box),(f7178,t7178,c7178.box),(f7183,t7183,c7183.box),(f7189,t7189,c7189.box),(f7190,t7190,c7190.box),(f7191,t7191,c7191.box),(f7197,t7197,c7197.box),(f7200,t7200,c7200.box),(f7202,t7202,c7202.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check7058 : FifthStrict.CornerKernel.rawCheck f7058 t7058 c7058.box = true := check_of_batch batchCheckOK 0 rfl
theorem area7058 : StrictCut c7058 := physical c7058 f7058 t7058 check7058
theorem check7060 : FifthStrict.CornerKernel.rawCheck f7060 t7060 c7060.box = true := check_of_batch batchCheckOK 1 rfl
theorem area7060 : StrictCut c7060 := physical c7060 f7060 t7060 check7060
theorem check7068 : FifthStrict.CornerKernel.rawCheck f7068 t7068 c7068.box = true := check_of_batch batchCheckOK 2 rfl
theorem area7068 : StrictCut c7068 := physical c7068 f7068 t7068 check7068
theorem check7083 : FifthStrict.CornerKernel.rawCheck f7083 t7083 c7083.box = true := check_of_batch batchCheckOK 3 rfl
theorem area7083 : StrictCut c7083 := physical c7083 f7083 t7083 check7083
theorem check7089 : FifthStrict.CornerKernel.rawCheck f7089 t7089 c7089.box = true := check_of_batch batchCheckOK 4 rfl
theorem area7089 : StrictCut c7089 := physical c7089 f7089 t7089 check7089
theorem check7107 : FifthStrict.CornerKernel.rawCheck f7107 t7107 c7107.box = true := check_of_batch batchCheckOK 5 rfl
theorem area7107 : StrictCut c7107 := physical c7107 f7107 t7107 check7107
theorem check7112 : FifthStrict.CornerKernel.rawCheck f7112 t7112 c7112.box = true := check_of_batch batchCheckOK 6 rfl
theorem area7112 : StrictCut c7112 := physical c7112 f7112 t7112 check7112
theorem check7132 : FifthStrict.CornerKernel.rawCheck f7132 t7132 c7132.box = true := check_of_batch batchCheckOK 7 rfl
theorem area7132 : StrictCut c7132 := physical c7132 f7132 t7132 check7132
theorem check7149 : FifthStrict.CornerKernel.rawCheck f7149 t7149 c7149.box = true := check_of_batch batchCheckOK 8 rfl
theorem area7149 : StrictCut c7149 := physical c7149 f7149 t7149 check7149
theorem check7155 : FifthStrict.CornerKernel.rawCheck f7155 t7155 c7155.box = true := check_of_batch batchCheckOK 9 rfl
theorem area7155 : StrictCut c7155 := physical c7155 f7155 t7155 check7155
theorem check7178 : FifthStrict.CornerKernel.rawCheck f7178 t7178 c7178.box = true := check_of_batch batchCheckOK 10 rfl
theorem area7178 : StrictCut c7178 := physical c7178 f7178 t7178 check7178
theorem check7183 : FifthStrict.CornerKernel.rawCheck f7183 t7183 c7183.box = true := check_of_batch batchCheckOK 11 rfl
theorem area7183 : StrictCut c7183 := physical c7183 f7183 t7183 check7183
theorem check7189 : FifthStrict.CornerKernel.rawCheck f7189 t7189 c7189.box = true := check_of_batch batchCheckOK 12 rfl
theorem area7189 : StrictCut c7189 := physical c7189 f7189 t7189 check7189
theorem check7190 : FifthStrict.CornerKernel.rawCheck f7190 t7190 c7190.box = true := check_of_batch batchCheckOK 13 rfl
theorem area7190 : StrictCut c7190 := physical c7190 f7190 t7190 check7190
theorem check7191 : FifthStrict.CornerKernel.rawCheck f7191 t7191 c7191.box = true := check_of_batch batchCheckOK 14 rfl
theorem area7191 : StrictCut c7191 := physical c7191 f7191 t7191 check7191
theorem check7197 : FifthStrict.CornerKernel.rawCheck f7197 t7197 c7197.box = true := check_of_batch batchCheckOK 15 rfl
theorem area7197 : StrictCut c7197 := physical c7197 f7197 t7197 check7197
theorem check7200 : FifthStrict.CornerKernel.rawCheck f7200 t7200 c7200.box = true := check_of_batch batchCheckOK 16 rfl
theorem area7200 : StrictCut c7200 := physical c7200 f7200 t7200 check7200
theorem check7202 : FifthStrict.CornerKernel.rawCheck f7202 t7202 c7202.box = true := check_of_batch batchCheckOK 17 rfl
theorem area7202 : StrictCut c7202 := physical c7202 f7202 t7202 check7202
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area7058
  · exact area7060
  · exact area7068
  · exact area7083
  · exact area7089
  · exact area7107
  · exact area7112
  · exact area7132
  · exact area7149
  · exact area7155
  · exact area7178
  · exact area7183
  · exact area7189
  · exact area7190
  · exact area7191
  · exact area7197
  · exact area7200
  · exact area7202
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0439

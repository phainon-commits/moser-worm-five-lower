import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0523
def c26289 : Cut := ⟨26289,[(61310060517579817,66026219018932111),(141484755040568805,162707468296654125),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-10878787173485114),(-16240602113334556,-8783594452378136),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f26289 : AnnotatedLeaf := [⟨⟨22805333773859022,[4, 9, 2, 5, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23001913663808329,[4, 7, 2, 10, 1, 11]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24356779746240607,[4, 9, 2, 10, 1, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1893566854019975,[4, 9, 8, 10, 1]⟩,.terminal⟩]
def t26289 : CornerProof.Search := .done
def c26299 : Cut := ⟨26299,[(62489100142917890,63668139768255964),(84890853024341283,88427971900355503),(6189958033024885,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6996342021120067),(6119317785085375,7479166181771014),(-10763603109415486,-9687242798473938),(4079545190056917,4759469388399736),(-2152720621883098,-1614540466412324)]⟩
def f26299 : AnnotatedLeaf := [⟨⟨22305925215666672,[0, 8, 5, 3, 11, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨215813070604346,[0, 5, 10, 3, 11, 7]⟩,.terminal⟩,⟨⟨43542851812429086,[0, 9, 2, 10, 3, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5993003939227830,[0, 9, 5, 10, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t26299 : CornerProof.Search := .done
def c26301 : Cut := ⟨26301,[(63668139768255964,64847179393594037),(86659412462348393,90196531338362613),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-5919981710178518,-5381801554707744),(5099431487571146,5439393586742556),(-9149062643003164,-8610882487532389),(2719696793371278,4759469388399736),(-2152720621883098,-1076360310941549)]⟩
def f26301 : AnnotatedLeaf := [⟨⟨31007800993136038,[0, 9, 8, 5, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18984114066666443,[0, 9, 2, 1, 3, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨4732073572803203,[0, 9, 2, 10, 1, 3, 7]⟩,(.rotate 6 .terminal)⟩,⟨⟨17333605405322251,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t26301 : CornerProof.Search := .done
def c26311 : Cut := ⟨26311,[(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(9149062643003162,9687242798473936),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f26311 : AnnotatedLeaf := [⟨⟨25789037197879094,[4, 7, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨17266793837636671,[4, 7, 12, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨18518516463790277,[9, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨10483246538621892,[4, 7, 12, 9, 5, 1, 11, 6]⟩,(.rotate 4 .terminal)⟩]
def t26311 : CornerProof.Search := .done
def c26318 : Cut := ⟨26318,[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(8341792409797000,8610882487532388),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-4759469388399738),(0,2152720621883097)]⟩
def f26318 : AnnotatedLeaf := [⟨⟨6266417616720681,[9, 2, 3, 1, 11, 6, 4, 7, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5324986952055004,[9, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14132097472305012,[9, 2, 5, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 2 7 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨46334091996847238,[4, 7, 0, 9, 8, 5, 10, 1, 6]⟩,(.rotate 8 .terminal)⟩]
def t26318 : CornerProof.Search := .done
def c26319 : Cut := ⟨26319,[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f26319 : AnnotatedLeaf := [⟨⟨30195126441189706,[4, 7, 0, 9, 8, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1962933959648781,[4, 7, 0, 9, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨17827908970713087,[0, 2, 5, 10, 1, 6, 4, 7]⟩,(.rotate 7 .terminal)⟩,⟨⟨22071624666376360,[9, 2, 8, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩]
def t26319 : CornerProof.Search := .done
def c26326 : Cut := ⟨26326,[(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]⟩
def f26326 : AnnotatedLeaf := [⟨⟨6205988316920624,[4, 0, 2, 3, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨6635150088413220,[0, 2, 3, 1, 11, 6, 4, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨13815003994515844,[4, 0, 2, 3, 10, 1, 6]⟩,.terminal⟩,⟨⟨45401451638078247,[0, 2, 8, 3, 5, 1, 6, 4]⟩,(.rotate 6 .terminal)⟩]
def t26326 : CornerProof.Search := .done
def c26337 : Cut := ⟨26337,[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,14148475504056880),(-18357953355256130,-17678029156913310),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-1359848396685640),(2152720621883097,4305441243766194)]⟩
def f26337 : AnnotatedLeaf := [⟨⟨242494340351928,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨36933466565282474,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨11010834299826685,[4, 7, 9, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨23870798832466848,[0, 2, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t26337 : CornerProof.Search := .done
def c26363 : Cut := ⟨26363,[(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-1359848396685640,0),(8341792409797000,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(273335350888131,2152720621883097)]⟩
def f26363 : AnnotatedLeaf := [⟨⟨19822387963382665,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12608154442415823,[0, 2, 8, 10, 1, 6, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨27651680031014535,[0, 2, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 6 true) .terminal .terminal))⟩,⟨⟨11975371601114910,[0, 9, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.rotate 6 .terminal)⟩]
def t26363 : CornerProof.Search := .done
def c26364 : Cut := ⟨26364,[(0,1179039625338073),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-4079545190056918,0),(2152720621883097,4305441243766194)]⟩
def f26364 : AnnotatedLeaf := [⟨⟨1662465395746196,[4, 0, 2, 3, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨25732046846754497,[4, 0, 2, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨29039906257470582,[0, 2, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨15623175537956659,[9, 10, 1, 6, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩]
def t26364 : CornerProof.Search := .done
def c26365 : Cut := ⟨26365,[(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,7074237752028440),(-2719696793371279,0),(9687242798473936,10763603109415485),(0,2719696793371278),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f26365 : AnnotatedLeaf := [⟨⟨264873627620257,[4, 12, 0, 2, 10, 1, 6]⟩,.terminal⟩,⟨⟨3811698790365827,[4, 12, 0, 10, 1, 6]⟩,.terminal⟩,⟨⟨9039431985648443,[9, 5, 10, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨58941589634293406,[0, 5, 1, 6, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩]
def t26365 : CornerProof.Search := .done
def c26366 : Cut := ⟨26366,[(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f26366 : AnnotatedLeaf := [⟨⟨19822387963382665,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12608154442415823,[0, 2, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨27651680031014535,[0, 2, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 2 true) (.cut 3 6 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨11975371601114910,[0, 9, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t26366 : CornerProof.Search := .done
def c26368 : Cut := ⟨26368,[(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f26368 : AnnotatedLeaf := [⟨⟨19213791200676780,[9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨3052653393252579,[0, 2, 5, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨846354705404252,[9, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨48944794738594323,[9, 8, 5, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩]
def t26368 : CornerProof.Search := .done
def c26369 : Cut := ⟨26369,[(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]⟩
def f26369 : AnnotatedLeaf := [⟨⟨9416782761760700,[0, 9, 2, 5, 10, 1, 6, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨1910702293997383,[0, 9, 2, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨34416261050702592,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨26313847931467259,[0, 9, 2, 8, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 6 true (.side 3 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t26369 : CornerProof.Search := .done
def c26381 : Cut := ⟨26381,[(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(6458161865649291,8610882487532388),(-12238635570170754,-10878787173485114),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f26381 : AnnotatedLeaf := [⟨⟨9508827186829710,[7, 0, 2, 3, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨14415367836028717,[9, 2, 3, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨17075839123765935,[9, 8, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨31057559891303572,[7, 0, 2, 5, 10, 1, 11, 4]⟩,.terminal⟩]
def t26381 : CornerProof.Search := .done
def c26383 : Cut := ⟨26383,[(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(6458161865649291,8610882487532388),(-12238635570170754,-10878787173485114),(6458161865649291,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f26383 : AnnotatedLeaf := [⟨⟨9508827186829710,[7, 0, 2, 3, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨14415367836028717,[9, 2, 3, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨17075839123765935,[9, 8, 10, 1, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨31057559891303572,[7, 0, 2, 5, 10, 1, 11, 4]⟩,.terminal⟩]
def t26383 : CornerProof.Search := .done
def c26386 : Cut := ⟨26386,[(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(6458161865649291,7534522176590839),(-11558711371827934,-10878787173485114),(7534522176590839,8610882487532388),(-5439393586742557,-4079545190056918),(0,2152720621883097)]⟩
def f26386 : AnnotatedLeaf := [⟨⟨9508827186829710,[7, 0, 2, 3, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14415367836028717,[9, 2, 3, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨17075839123765935,[9, 8, 10, 1, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨31057559891303572,[7, 0, 2, 5, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t26386 : CornerProof.Search := .done
def c26391 : Cut := ⟨26391,[(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(-1359848396685640,0),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]⟩
def f26391 : AnnotatedLeaf := [⟨⟨28949196165978770,[4, 7, 0, 9, 8, 10, 1, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨14649143048737725,[4, 7, 0, 9, 8, 3, 1, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨10032205837761760,[0, 9, 2, 8, 5, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18427048985449680,[4, 7, 0, 9, 2, 8, 5, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t26391 : CornerProof.Search := .done
def cuts : List Cut := [c26289,c26299,c26301,c26311,c26318,c26319,c26326,c26337,c26363,c26364,c26365,c26366,c26368,c26369,c26381,c26383,c26386,c26391]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26289,t26289,c26289.box),(f26299,t26299,c26299.box),(f26301,t26301,c26301.box),(f26311,t26311,c26311.box),(f26318,t26318,c26318.box),(f26319,t26319,c26319.box),(f26326,t26326,c26326.box),(f26337,t26337,c26337.box),(f26363,t26363,c26363.box),(f26364,t26364,c26364.box),(f26365,t26365,c26365.box),(f26366,t26366,c26366.box),(f26368,t26368,c26368.box),(f26369,t26369,c26369.box),(f26381,t26381,c26381.box),(f26383,t26383,c26383.box),(f26386,t26386,c26386.box),(f26391,t26391,c26391.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26289 : FifthStrict.CornerKernel.rawCheck f26289 t26289 c26289.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26289 : StrictCut c26289 := physical c26289 f26289 t26289 check26289
theorem check26299 : FifthStrict.CornerKernel.rawCheck f26299 t26299 c26299.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26299 : StrictCut c26299 := physical c26299 f26299 t26299 check26299
theorem check26301 : FifthStrict.CornerKernel.rawCheck f26301 t26301 c26301.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26301 : StrictCut c26301 := physical c26301 f26301 t26301 check26301
theorem check26311 : FifthStrict.CornerKernel.rawCheck f26311 t26311 c26311.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26311 : StrictCut c26311 := physical c26311 f26311 t26311 check26311
theorem check26318 : FifthStrict.CornerKernel.rawCheck f26318 t26318 c26318.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26318 : StrictCut c26318 := physical c26318 f26318 t26318 check26318
theorem check26319 : FifthStrict.CornerKernel.rawCheck f26319 t26319 c26319.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26319 : StrictCut c26319 := physical c26319 f26319 t26319 check26319
theorem check26326 : FifthStrict.CornerKernel.rawCheck f26326 t26326 c26326.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26326 : StrictCut c26326 := physical c26326 f26326 t26326 check26326
theorem check26337 : FifthStrict.CornerKernel.rawCheck f26337 t26337 c26337.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26337 : StrictCut c26337 := physical c26337 f26337 t26337 check26337
theorem check26363 : FifthStrict.CornerKernel.rawCheck f26363 t26363 c26363.box = true := check_of_batch batchCheckOK 8 rfl
theorem area26363 : StrictCut c26363 := physical c26363 f26363 t26363 check26363
theorem check26364 : FifthStrict.CornerKernel.rawCheck f26364 t26364 c26364.box = true := check_of_batch batchCheckOK 9 rfl
theorem area26364 : StrictCut c26364 := physical c26364 f26364 t26364 check26364
theorem check26365 : FifthStrict.CornerKernel.rawCheck f26365 t26365 c26365.box = true := check_of_batch batchCheckOK 10 rfl
theorem area26365 : StrictCut c26365 := physical c26365 f26365 t26365 check26365
theorem check26366 : FifthStrict.CornerKernel.rawCheck f26366 t26366 c26366.box = true := check_of_batch batchCheckOK 11 rfl
theorem area26366 : StrictCut c26366 := physical c26366 f26366 t26366 check26366
theorem check26368 : FifthStrict.CornerKernel.rawCheck f26368 t26368 c26368.box = true := check_of_batch batchCheckOK 12 rfl
theorem area26368 : StrictCut c26368 := physical c26368 f26368 t26368 check26368
theorem check26369 : FifthStrict.CornerKernel.rawCheck f26369 t26369 c26369.box = true := check_of_batch batchCheckOK 13 rfl
theorem area26369 : StrictCut c26369 := physical c26369 f26369 t26369 check26369
theorem check26381 : FifthStrict.CornerKernel.rawCheck f26381 t26381 c26381.box = true := check_of_batch batchCheckOK 14 rfl
theorem area26381 : StrictCut c26381 := physical c26381 f26381 t26381 check26381
theorem check26383 : FifthStrict.CornerKernel.rawCheck f26383 t26383 c26383.box = true := check_of_batch batchCheckOK 15 rfl
theorem area26383 : StrictCut c26383 := physical c26383 f26383 t26383 check26383
theorem check26386 : FifthStrict.CornerKernel.rawCheck f26386 t26386 c26386.box = true := check_of_batch batchCheckOK 16 rfl
theorem area26386 : StrictCut c26386 := physical c26386 f26386 t26386 check26386
theorem check26391 : FifthStrict.CornerKernel.rawCheck f26391 t26391 c26391.box = true := check_of_batch batchCheckOK 17 rfl
theorem area26391 : StrictCut c26391 := physical c26391 f26391 t26391 check26391
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26289
  · exact area26299
  · exact area26301
  · exact area26311
  · exact area26318
  · exact area26319
  · exact area26326
  · exact area26337
  · exact area26363
  · exact area26364
  · exact area26365
  · exact area26366
  · exact area26368
  · exact area26369
  · exact area26381
  · exact area26383
  · exact area26386
  · exact area26391
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0523

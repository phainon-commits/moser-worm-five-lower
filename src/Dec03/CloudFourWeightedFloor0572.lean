import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0572
def c32472 : Cut := ⟨32472,[(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]⟩
def f32472 : AnnotatedLeaf := [⟨⟨26939466761650794,[9, 8, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17955379034464657,[4, 12, 9, 2, 5, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨25767719128565880,[2, 1, 11, 6, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨1395029113246602,[2, 1, 11, 4, 7, 12, 9]⟩,.terminal⟩]
def t32472 : CornerProof.Search := .done
def c32485 : Cut := ⟨32485,[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f32485 : AnnotatedLeaf := [⟨⟨18126610630143111,[0, 9, 8, 5, 10, 1, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨10634499824020739,[7, 0, 9, 8, 5, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨17552997449840878,[7, 0, 9, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨25743486133923206,[0, 9, 8, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t32485 : CornerProof.Search := .done
def c32487 : Cut := ⟨32487,[(0,4716158501352293),(120262041784483484,123799160660497704),(0,3537118876014220),(0,2719696793371278),(7534522176590839,8610882487532388),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,0),(2152720621883097,4305441243766194)]⟩
def f32487 : AnnotatedLeaf := [⟨⟨21748123849396964,[0, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26588562104417307,[0, 2, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6027725683548540,[0, 8, 10, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17693182400565124,[0, 8, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t32487 : CornerProof.Search := .done
def c32488 : Cut := ⟨32488,[(0,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,14148475504056880),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(1359848396685639,2719696793371278),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f32488 : AnnotatedLeaf := [⟨⟨21766920072801757,[0, 9, 5, 1, 11, 6, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8499493408710362,[0, 10, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8100915618316036,[4, 0, 10, 1, 6]⟩,.terminal⟩,⟨⟨33690264938099779,[0, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t32488 : CornerProof.Search := .done
def c32493 : Cut := ⟨32493,[(0,4716158501352293),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(8610882487532388,9687242798473936),(-3059658892542689,-2719696793371279),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]⟩
def f32493 : AnnotatedLeaf := [⟨⟨5326573444102937,[0, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12737141931256951,[0, 9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨38171379929999463,[0, 9, 8, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 7 true (.side 8 true) (.cut 3 6 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15822498732568584,[0, 9, 8, 2, 5, 10, 1, 11, 4, 7]⟩,(.rotate 9 .terminal)⟩]
def t32493 : CornerProof.Search := .done
def c32497 : Cut := ⟨32497,[(0,9432317002704587),(120262041784483484,127336279536511924),(0,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]⟩
def f32497 : AnnotatedLeaf := [⟨⟨13544507050769953,[0, 8, 5, 3, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨27839846664616909,[0, 9, 8, 2, 5, 3, 1, 11, 4, 7, 12]⟩,(.cut 3 9 true (.side 5 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12235518094215574,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18437722228325498,[0, 9, 8, 2, 5, 10, 1, 4, 7]⟩,(.cut 3 8 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t32497 : CornerProof.Search := .done
def c32500 : Cut := ⟨32500,[(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(5305678314021330,7074237752028440),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-339962099171410,0),(9687242798473936,10225422953944710),(-1359848396685640,0),(2152720621883097,3229080932824645)]⟩
def f32500 : AnnotatedLeaf := [⟨⟨21748123849396964,[0, 2, 10, 1, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨26588562104417307,[0, 2, 10, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6027725683548540,[0, 8, 10, 1, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17693182400565124,[0, 8, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩]
def t32500 : CornerProof.Search := .done
def c32504 : Cut := ⟨32504,[(2358079250676146,4716158501352293),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(10763603109415485,11653134652263316),(0,1359848396685639),(11839963420357033,12109053498092420),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f32504 : AnnotatedLeaf := [⟨⟨18604442208923593,[0, 9, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5832135366370291,[4, 12, 0, 2, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨29649286118913955,[4, 12, 0, 2, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17971730343720095,[4, 7, 0, 9, 2, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t32504 : CornerProof.Search := .done
def c32511 : Cut := ⟨32511,[(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,14148475504056880),(-2719696793371279,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]⟩
def f32511 : AnnotatedLeaf := [⟨⟨19663776824662788,[0, 9, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨7477025051884398,[0, 9, 8, 1, 11, 6, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16992986814730954,[0, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27923805346649793,[0, 2, 5, 10, 1, 11, 6, 4, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t32511 : CornerProof.Search := .done
def c32512 : Cut := ⟨32512,[(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(3537118876014220,10611356628042660),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f32512 : AnnotatedLeaf := [⟨⟨5326573444102937,[0, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12737141931256951,[0, 9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨38171379929999463,[0, 9, 8, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15822498732568584,[0, 9, 8, 2, 5, 10, 1, 11, 4, 7]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t32512 : CornerProof.Search := .done
def c32513 : Cut := ⟨32513,[(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,0),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]⟩
def f32513 : AnnotatedLeaf := [⟨⟨4516885313811947,[0, 8, 3, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨8695651320693331,[0, 8, 5, 3, 10, 1, 4, 7]⟩,(.cut 1 6 true (.side 5 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨27779539358383865,[0, 8, 5, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨31065518045038791,[0, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t32513 : CornerProof.Search := .done
def c32517 : Cut := ⟨32517,[(4716158501352293,9432317002704587),(120262041784483484,134410517288540364),(10611356628042660,14148475504056880),(0,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(4891188058213285,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f32517 : AnnotatedLeaf := [⟨⟨33815392700158467,[0, 9, 8, 5, 10, 1, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨30166608423398616,[4, 0, 9, 2, 10, 1, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨2542200201739211,[9, 2, 10, 1, 4, 7, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5533392712631640,[0, 9, 2, 5, 10, 1, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t32517 : CornerProof.Search := .done
def c32518 : Cut := ⟨32518,[(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(8610882487532388,9687242798473936),(-2719696793371279,0),(150157937911876,4305441243766194)]⟩
def f32518 : AnnotatedLeaf := [⟨⟨24016235340644577,[0, 9, 8, 2, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩,⟨⟨20182996950153744,[7, 0, 9, 8, 10, 1, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨25765834292310911,[0, 2, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨2092527454818702,[0, 9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t32518 : CornerProof.Search := .done
def c32538 : Cut := ⟨32538,[(14148475504056880,15327515129394953),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(5439393586742556,5609374636328260),(4305441243766194,5381801554707742),(-169981049585705,0),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]⟩
def f32538 : AnnotatedLeaf := [⟨⟨24406899477831282,[0, 9, 8, 5, 1, 11, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨12369994798690841,[0, 9, 8, 2, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨17583681230706891,[0, 9, 8, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 4 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨17697018530698921,[0, 8, 2, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t32538 : CornerProof.Search := .done
def c32549 : Cut := ⟨32549,[(14148475504056880,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(8839014578456653,9518938776799473),(3767261088295419,4305441243766194),(-1359848396685640,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]⟩
def f32549 : AnnotatedLeaf := [⟨⟨26064682715232082,[0, 9, 8, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨22291518957063451,[0, 9, 8, 10, 3, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14582473648000720,[0, 9, 2, 1, 11, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9118918717631682,[0, 9, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t32549 : CornerProof.Search := .done
def c32550 : Cut := ⟨32550,[(16506554754733027,17096074567402063),(159170349420639905,160938908858647015),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]⟩
def f32550 : AnnotatedLeaf := [⟨⟨12627877974998291,[0, 9, 2, 3, 1, 11, 6, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19132098406238279,[0, 9, 2, 1, 11, 6, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16585119054089896,[0, 8, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨23712498602601468,[4, 0, 9, 8, 10, 1]⟩,.terminal⟩]
def t32550 : CornerProof.Search := .done
def c32572 : Cut := ⟨32572,[(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,4305441243766194)]⟩
def f32572 : AnnotatedLeaf := [⟨⟨11961810145744190,[0, 9, 1, 3, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21624184427363757,[0, 9, 10, 1, 3, 6, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7019550619238177,[4, 12, 0, 8, 1, 6]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨31452048845581809,[0, 9, 8, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t32572 : CornerProof.Search := .done
def c32577 : Cut := ⟨32577,[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(0,2152720621883097)]⟩
def f32577 : AnnotatedLeaf := [⟨⟨30658482669724969,[9, 8, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨2446218191986199,[4, 0, 9, 8, 1, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨18764169232604076,[9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20188723943612690,[9, 2, 5, 1, 4, 7, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t32577 : CornerProof.Search := .done
def cuts : List Cut := [c32472,c32485,c32487,c32488,c32493,c32497,c32500,c32504,c32511,c32512,c32513,c32517,c32518,c32538,c32549,c32550,c32572,c32577]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32472,t32472,c32472.box),(f32485,t32485,c32485.box),(f32487,t32487,c32487.box),(f32488,t32488,c32488.box),(f32493,t32493,c32493.box),(f32497,t32497,c32497.box),(f32500,t32500,c32500.box),(f32504,t32504,c32504.box),(f32511,t32511,c32511.box),(f32512,t32512,c32512.box),(f32513,t32513,c32513.box),(f32517,t32517,c32517.box),(f32518,t32518,c32518.box),(f32538,t32538,c32538.box),(f32549,t32549,c32549.box),(f32550,t32550,c32550.box),(f32572,t32572,c32572.box),(f32577,t32577,c32577.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32472 : FifthStrict.CornerKernel.rawCheck f32472 t32472 c32472.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32472 : StrictCut c32472 := physical c32472 f32472 t32472 check32472
theorem check32485 : FifthStrict.CornerKernel.rawCheck f32485 t32485 c32485.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32485 : StrictCut c32485 := physical c32485 f32485 t32485 check32485
theorem check32487 : FifthStrict.CornerKernel.rawCheck f32487 t32487 c32487.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32487 : StrictCut c32487 := physical c32487 f32487 t32487 check32487
theorem check32488 : FifthStrict.CornerKernel.rawCheck f32488 t32488 c32488.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32488 : StrictCut c32488 := physical c32488 f32488 t32488 check32488
theorem check32493 : FifthStrict.CornerKernel.rawCheck f32493 t32493 c32493.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32493 : StrictCut c32493 := physical c32493 f32493 t32493 check32493
theorem check32497 : FifthStrict.CornerKernel.rawCheck f32497 t32497 c32497.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32497 : StrictCut c32497 := physical c32497 f32497 t32497 check32497
theorem check32500 : FifthStrict.CornerKernel.rawCheck f32500 t32500 c32500.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32500 : StrictCut c32500 := physical c32500 f32500 t32500 check32500
theorem check32504 : FifthStrict.CornerKernel.rawCheck f32504 t32504 c32504.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32504 : StrictCut c32504 := physical c32504 f32504 t32504 check32504
theorem check32511 : FifthStrict.CornerKernel.rawCheck f32511 t32511 c32511.box = true := check_of_batch batchCheckOK 8 rfl
theorem area32511 : StrictCut c32511 := physical c32511 f32511 t32511 check32511
theorem check32512 : FifthStrict.CornerKernel.rawCheck f32512 t32512 c32512.box = true := check_of_batch batchCheckOK 9 rfl
theorem area32512 : StrictCut c32512 := physical c32512 f32512 t32512 check32512
theorem check32513 : FifthStrict.CornerKernel.rawCheck f32513 t32513 c32513.box = true := check_of_batch batchCheckOK 10 rfl
theorem area32513 : StrictCut c32513 := physical c32513 f32513 t32513 check32513
theorem check32517 : FifthStrict.CornerKernel.rawCheck f32517 t32517 c32517.box = true := check_of_batch batchCheckOK 11 rfl
theorem area32517 : StrictCut c32517 := physical c32517 f32517 t32517 check32517
theorem check32518 : FifthStrict.CornerKernel.rawCheck f32518 t32518 c32518.box = true := check_of_batch batchCheckOK 12 rfl
theorem area32518 : StrictCut c32518 := physical c32518 f32518 t32518 check32518
theorem check32538 : FifthStrict.CornerKernel.rawCheck f32538 t32538 c32538.box = true := check_of_batch batchCheckOK 13 rfl
theorem area32538 : StrictCut c32538 := physical c32538 f32538 t32538 check32538
theorem check32549 : FifthStrict.CornerKernel.rawCheck f32549 t32549 c32549.box = true := check_of_batch batchCheckOK 14 rfl
theorem area32549 : StrictCut c32549 := physical c32549 f32549 t32549 check32549
theorem check32550 : FifthStrict.CornerKernel.rawCheck f32550 t32550 c32550.box = true := check_of_batch batchCheckOK 15 rfl
theorem area32550 : StrictCut c32550 := physical c32550 f32550 t32550 check32550
theorem check32572 : FifthStrict.CornerKernel.rawCheck f32572 t32572 c32572.box = true := check_of_batch batchCheckOK 16 rfl
theorem area32572 : StrictCut c32572 := physical c32572 f32572 t32572 check32572
theorem check32577 : FifthStrict.CornerKernel.rawCheck f32577 t32577 c32577.box = true := check_of_batch batchCheckOK 17 rfl
theorem area32577 : StrictCut c32577 := physical c32577 f32577 t32577 check32577
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32472
  · exact area32485
  · exact area32487
  · exact area32488
  · exact area32493
  · exact area32497
  · exact area32500
  · exact area32504
  · exact area32511
  · exact area32512
  · exact area32513
  · exact area32517
  · exact area32518
  · exact area32538
  · exact area32549
  · exact area32550
  · exact area32572
  · exact area32577
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0572

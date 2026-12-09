import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0571
def c32395 : Cut := ⟨32395,[(0,589519812669036),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-10538825074313705,-10198862975142295),(9687242798473936,10642836022959799),(-12408616619756459,-12238635570170754),(11839963420357033,12109053498092420),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]⟩
def f32395 : AnnotatedLeaf := [⟨⟨1487448018749350,[7, 12, 9, 2, 3, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨38254314723718289,[7, 12, 9, 2, 3, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨17596999906446297,[7, 0, 5, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨14718831389013997,[7, 12, 9, 8, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩]
def t32395 : CornerProof.Search := .done
def c32399 : Cut := ⟨32399,[(0,1179039625338073),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-3399620991714099,-3059658892542689),(9687242798473936,10763603109415485),(1359848396685639,2039772595028458),(10763603109415485,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]⟩
def f32399 : AnnotatedLeaf := [⟨⟨20415738511325421,[0, 8, 10, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨13656032259931624,[0, 9, 8, 5, 10, 1, 11, 6, 4, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨37616835134634705,[0, 9, 2, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨368988132036185,[0, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t32399 : CornerProof.Search := .done
def c32400 : Cut := ⟨32400,[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-679924198342820,0),(9687242798473936,10225422953944710),(2719696793371278,3399620991714097),(10225422953944710,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]⟩
def f32400 : AnnotatedLeaf := [⟨⟨32524210504633956,[4, 0, 9, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨19436408578614743,[4, 12, 0, 9, 8, 5, 10, 1, 6]⟩,(.rotate 8 .terminal)⟩,⟨⟨2407541206328747,[4, 12, 0, 9, 8, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨17689433748350488,[4, 12, 0, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t32400 : CornerProof.Search := .done
def c32401 : Cut := ⟨32401,[(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-679924198342820,0),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f32401 : AnnotatedLeaf := [⟨⟨19359752537795938,[0, 9, 8, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3338469905670491,[4, 0, 9, 1, 11, 6]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19848298413198525,[0, 9, 3, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨29511073181262980,[0, 9, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t32401 : CornerProof.Search := .done
def c32403 : Cut := ⟨32403,[(0,2358079250676146),(122914880941494149,123799160660497704),(5305678314021330,10611356628042660),(-679924198342820,0),(9687242798473936,10225422953944710),(2719696793371278,4079545190056917),(10225422953944710,10763603109415485),(-1359848396685640,0),(2152720621883097,3229080932824645)]⟩
def f32403 : AnnotatedLeaf := [⟨⟨32524210504633956,[4, 0, 9, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨19436408578614743,[4, 12, 0, 9, 8, 5, 10, 1, 6]⟩,(.rotate 8 .terminal)⟩,⟨⟨2407541206328747,[4, 12, 0, 9, 8, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨17689433748350488,[4, 12, 0, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t32403 : CornerProof.Search := .done
def c32404 : Cut := ⟨32404,[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-2039772595028460,-1359848396685640),(9687242798473936,10763603109415485),(2719696793371278,3399620991714097),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f32404 : AnnotatedLeaf := [⟨⟨19359752537795938,[0, 9, 8, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3338469905670491,[4, 0, 9, 1, 11, 6]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19848298413198525,[0, 9, 3, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨29511073181262980,[0, 9, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t32404 : CornerProof.Search := .done
def c32408 : Cut := ⟨32408,[(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,2152720621883097)]⟩
def f32408 : AnnotatedLeaf := [⟨⟨16828626091868433,[4, 0, 9, 2, 8, 3, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨34326463021127714,[0, 9, 2, 8, 3, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3361787746439634,[0, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨17540717178492153,[8, 3, 1, 6, 4, 7, 0, 9]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩]
def t32408 : CornerProof.Search := .done
def c32411 : Cut := ⟨32411,[(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-679924198342820,0),(9687242798473936,10763603109415485),(2719696793371278,3399620991714097),(11839963420357033,12378143575827807),(-1359848396685640,0),(2152720621883097,4305441243766194)]⟩
def f32411 : AnnotatedLeaf := [⟨⟨19359752537795938,[0, 9, 8, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨3338469905670491,[4, 0, 9, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19848298413198525,[0, 9, 3, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨29511073181262980,[0, 9, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t32411 : CornerProof.Search := .done
def c32414 : Cut := ⟨32414,[(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12666255056949358),(-4079545190056918,0),(2152720621883097,4305441243766194)]⟩
def f32414 : AnnotatedLeaf := [⟨⟨14630676431417204,[0, 9, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨6084068525133113,[0, 9, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26081551470053955,[4, 12, 0, 2, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨25261297611323663,[4, 0, 2, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t32414 : CornerProof.Search := .done
def c32429 : Cut := ⟨32429,[(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(-4079545190056918,-2719696793371279),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]⟩
def f32429 : AnnotatedLeaf := [⟨⟨26939466761650794,[9, 8, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17955379034464657,[4, 12, 9, 2, 5, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨25767719128565880,[2, 1, 11, 6, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨1395029113246602,[2, 1, 11, 4, 7, 12, 9]⟩,.terminal⟩]
def t32429 : CornerProof.Search := .done
def c32435 : Cut := ⟨32435,[(9432317002704587,14148475504056880),(116724922908469264,127336279536511924),(7074237752028440,8842797190035550),(-10878787173485114,-8159090380113836),(12916323731298582,13992684042240130),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f32435 : AnnotatedLeaf := [⟨⟨10653061139668969,[0, 1, 11, 4, 7, 12]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨26074533204509849,[9, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11307247608414937,[9, 8, 1, 11, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24022752085334180,[9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t32435 : CornerProof.Search := .done
def c32438 : Cut := ⟨32438,[(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(4305441243766194,6458161865649291),(-19037877553598949,-13598483966856393),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,2152720621883097)]⟩
def f32438 : AnnotatedLeaf := [⟨⟨15273006775085961,[9, 2, 8, 5, 10, 1, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨36160899305525878,[9, 2, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1948723125152248,[9, 2, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18674964832163847,[9, 2, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t32438 : CornerProof.Search := .done
def c32446 : Cut := ⟨32446,[(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f32446 : AnnotatedLeaf := [⟨⟨19153243058690363,[0, 9, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23513187513665341,[4, 7, 0, 9, 1, 11, 6]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21282735338674582,[0, 9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8108428126897648,[4, 7, 0, 9, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t32446 : CornerProof.Search := .done
def c32453 : Cut := ⟨32453,[(11790396253380733,12379916066049769),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-5779355685913967,-5439393586742557),(2152720621883097,2421810699618484)]⟩
def f32453 : AnnotatedLeaf := [⟨⟨15273006775085961,[9, 2, 8, 5, 10, 1, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨36160899305525878,[9, 2, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨1948723125152248,[9, 2, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18674964832163847,[9, 2, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩]
def t32453 : CornerProof.Search := .done
def c32454 : Cut := ⟨32454,[(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(6458161865649291,7534522176590839),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]⟩
def f32454 : AnnotatedLeaf := [⟨⟨25244434549051719,[9, 2, 1, 6, 4, 7, 12, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨16090927249533109,[9, 2, 5, 1, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5945523605249171,[9, 8, 1, 11, 6, 4, 12, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨24776708634093935,[9, 8, 1, 4, 7, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t32454 : CornerProof.Search := .done
def c32455 : Cut := ⟨32455,[(11790396253380733,14148475504056880),(130873398412526144,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]⟩
def f32455 : AnnotatedLeaf := [⟨⟨6452065367300183,[9, 2, 1, 11, 6, 4, 7, 12, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨24089775399654423,[9, 8, 5, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨18782567788929942,[9, 2, 3, 1, 11, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨22733185482043386,[9, 2, 10, 1, 6, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t32455 : CornerProof.Search := .done
def c32465 : Cut := ⟨32465,[(11790396253380733,12969435878718806),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839),(-8159090380113836,-6799241983428197),(6458161865649291,8610882487532388),(-4759469388399738,-4079545190056918),(2152720621883097,2690900777353871)]⟩
def f32465 : AnnotatedLeaf := [⟨⟨26939466761650794,[9, 8, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17955379034464657,[4, 12, 9, 2, 5, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨25767719128565880,[2, 1, 11, 6, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨1395029113246602,[2, 1, 11, 4, 7, 12, 9]⟩,.terminal⟩]
def t32465 : CornerProof.Search := .done
def c32471 : Cut := ⟨32471,[(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]⟩
def f32471 : AnnotatedLeaf := [⟨⟨26939466761650794,[9, 8, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17955379034464657,[4, 12, 9, 2, 5, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨25767719128565880,[2, 1, 11, 6, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨1395029113246602,[2, 1, 11, 4, 7, 12, 9]⟩,.terminal⟩]
def t32471 : CornerProof.Search := .done
def cuts : List Cut := [c32395,c32399,c32400,c32401,c32403,c32404,c32408,c32411,c32414,c32429,c32435,c32438,c32446,c32453,c32454,c32455,c32465,c32471]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32395,t32395,c32395.box),(f32399,t32399,c32399.box),(f32400,t32400,c32400.box),(f32401,t32401,c32401.box),(f32403,t32403,c32403.box),(f32404,t32404,c32404.box),(f32408,t32408,c32408.box),(f32411,t32411,c32411.box),(f32414,t32414,c32414.box),(f32429,t32429,c32429.box),(f32435,t32435,c32435.box),(f32438,t32438,c32438.box),(f32446,t32446,c32446.box),(f32453,t32453,c32453.box),(f32454,t32454,c32454.box),(f32455,t32455,c32455.box),(f32465,t32465,c32465.box),(f32471,t32471,c32471.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32395 : FifthStrict.CornerKernel.rawCheck f32395 t32395 c32395.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32395 : StrictCut c32395 := physical c32395 f32395 t32395 check32395
theorem check32399 : FifthStrict.CornerKernel.rawCheck f32399 t32399 c32399.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32399 : StrictCut c32399 := physical c32399 f32399 t32399 check32399
theorem check32400 : FifthStrict.CornerKernel.rawCheck f32400 t32400 c32400.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32400 : StrictCut c32400 := physical c32400 f32400 t32400 check32400
theorem check32401 : FifthStrict.CornerKernel.rawCheck f32401 t32401 c32401.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32401 : StrictCut c32401 := physical c32401 f32401 t32401 check32401
theorem check32403 : FifthStrict.CornerKernel.rawCheck f32403 t32403 c32403.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32403 : StrictCut c32403 := physical c32403 f32403 t32403 check32403
theorem check32404 : FifthStrict.CornerKernel.rawCheck f32404 t32404 c32404.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32404 : StrictCut c32404 := physical c32404 f32404 t32404 check32404
theorem check32408 : FifthStrict.CornerKernel.rawCheck f32408 t32408 c32408.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32408 : StrictCut c32408 := physical c32408 f32408 t32408 check32408
theorem check32411 : FifthStrict.CornerKernel.rawCheck f32411 t32411 c32411.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32411 : StrictCut c32411 := physical c32411 f32411 t32411 check32411
theorem check32414 : FifthStrict.CornerKernel.rawCheck f32414 t32414 c32414.box = true := check_of_batch batchCheckOK 8 rfl
theorem area32414 : StrictCut c32414 := physical c32414 f32414 t32414 check32414
theorem check32429 : FifthStrict.CornerKernel.rawCheck f32429 t32429 c32429.box = true := check_of_batch batchCheckOK 9 rfl
theorem area32429 : StrictCut c32429 := physical c32429 f32429 t32429 check32429
theorem check32435 : FifthStrict.CornerKernel.rawCheck f32435 t32435 c32435.box = true := check_of_batch batchCheckOK 10 rfl
theorem area32435 : StrictCut c32435 := physical c32435 f32435 t32435 check32435
theorem check32438 : FifthStrict.CornerKernel.rawCheck f32438 t32438 c32438.box = true := check_of_batch batchCheckOK 11 rfl
theorem area32438 : StrictCut c32438 := physical c32438 f32438 t32438 check32438
theorem check32446 : FifthStrict.CornerKernel.rawCheck f32446 t32446 c32446.box = true := check_of_batch batchCheckOK 12 rfl
theorem area32446 : StrictCut c32446 := physical c32446 f32446 t32446 check32446
theorem check32453 : FifthStrict.CornerKernel.rawCheck f32453 t32453 c32453.box = true := check_of_batch batchCheckOK 13 rfl
theorem area32453 : StrictCut c32453 := physical c32453 f32453 t32453 check32453
theorem check32454 : FifthStrict.CornerKernel.rawCheck f32454 t32454 c32454.box = true := check_of_batch batchCheckOK 14 rfl
theorem area32454 : StrictCut c32454 := physical c32454 f32454 t32454 check32454
theorem check32455 : FifthStrict.CornerKernel.rawCheck f32455 t32455 c32455.box = true := check_of_batch batchCheckOK 15 rfl
theorem area32455 : StrictCut c32455 := physical c32455 f32455 t32455 check32455
theorem check32465 : FifthStrict.CornerKernel.rawCheck f32465 t32465 c32465.box = true := check_of_batch batchCheckOK 16 rfl
theorem area32465 : StrictCut c32465 := physical c32465 f32465 t32465 check32465
theorem check32471 : FifthStrict.CornerKernel.rawCheck f32471 t32471 c32471.box = true := check_of_batch batchCheckOK 17 rfl
theorem area32471 : StrictCut c32471 := physical c32471 f32471 t32471 check32471
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32395
  · exact area32399
  · exact area32400
  · exact area32401
  · exact area32403
  · exact area32404
  · exact area32408
  · exact area32411
  · exact area32414
  · exact area32429
  · exact area32435
  · exact area32438
  · exact area32446
  · exact area32453
  · exact area32454
  · exact area32455
  · exact area32465
  · exact area32471
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0571

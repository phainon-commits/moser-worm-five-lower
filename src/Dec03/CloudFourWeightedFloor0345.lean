import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0345
def c29427 : Cut := ⟨29427,[(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f29427 : AnnotatedLeaf := [⟨⟨34027948224866939,[2, 8, 1, 6, 12, 0, 9]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22671548906579632,[0, 7, 2, 10, 1, 3, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15358096906481364,[0, 9, 7, 2, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t29427 : CornerProof.Search := .done
def c29428 : Cut := ⟨29428,[(64847179393594037,66026219018932111),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,0)]⟩
def f29428 : AnnotatedLeaf := [⟨⟨10700837414186342,[0, 2, 1, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15559548394190793,[2, 1, 6, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨45797208229550800,[2, 8, 10, 1, 3, 6, 12, 0, 9, 7]⟩,(.cut 2 7 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩]
def t29428 : CornerProof.Search := .done
def c29433 : Cut := ⟨29433,[(70742377520284405,75458536021636699),(208690013684838987,212227132560853208),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f29433 : AnnotatedLeaf := [⟨⟨19857515464015403,[0, 7, 2, 10, 1, 3, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22357111687879484,[0, 9, 7, 2, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨29842966886033048,[2, 8, 1, 6, 0, 9]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩]
def t29433 : CornerProof.Search := .done
def c29434 : Cut := ⟨29434,[(70742377520284405,75458536021636699),(208690013684838987,212227132560853208),(0,7074237752028440),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f29434 : AnnotatedLeaf := [⟨⟨20164085650771272,[0, 7, 2, 10, 1, 3, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26762926494009532,[2, 8, 10, 1, 6, 0, 9, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25130581893147130,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩]
def t29434 : CornerProof.Search := .done
def c29436 : Cut := ⟨29436,[(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-19037877553598949,-13598483966856393),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]⟩
def f29436 : AnnotatedLeaf := [⟨⟨13091678192232889,[11, 0, 8, 5, 12, 1, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨26857060229017672,[11, 2, 1, 9, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32108855616677373,[11, 0, 8, 5, 12, 1, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) .terminal)⟩]
def t29436 : CornerProof.Search := .done
def c29437 : Cut := ⟨29437,[(0,2358079250676146),(116724922908469264,127336279536511924),(222838489188895868,224607048626902978),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-13598483966856393),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]⟩
def f29437 : AnnotatedLeaf := [⟨⟨31899497136958471,[2, 12, 1, 6, 4, 7, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨25515239911270825,[2, 5, 12, 1, 4, 7, 11]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨14642856989698638,[2, 8, 5, 12, 1, 9, 6, 4, 7, 11]⟩,(.cut 2 7 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩]
def t29437 : CornerProof.Search := .done
def c29442 : Cut := ⟨29442,[(0,4716158501352293),(113187804032455044,134410517288540364),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(4305441243766194,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388)]⟩
def f29442 : AnnotatedLeaf := [⟨⟨24718026010373357,[2, 3, 12, 1, 4, 10, 11]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨34188172680723508,[4, 11, 2, 12, 1, 9]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨13151395346831069,[2, 3, 12, 1, 9, 4, 10, 11]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩]
def t29442 : CornerProof.Search := .done
def c29450 : Cut := ⟨29450,[(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,9518938776799473),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f29450 : AnnotatedLeaf := [⟨⟨45715189511485852,[0, 9, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16351349031229865,[0, 2, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9991055495212217,[0, 9, 8, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t29450 : CornerProof.Search := .done
def c29485 : Cut := ⟨29485,[(62489100142917890,63668139768255964),(336026293221350912,337794852659358022),(2652839157010665,3537118876014220),(-9518938776799475,-8839014578456656),(-3229080932824647,-2690900777353873),(-11218749272656524,-10878787173485114),(-4305441243766195,-3767261088295421),(-3399620991714099,-2719696793371279),(-538180155470775,0)]⟩
def f29485 : AnnotatedLeaf := [⟨⟨22454293098827458,[0, 6, 2, 10, 1, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨21851450620194868,[0, 6, 2, 10, 1, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨27751850318905608,[4, 12, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩]
def t29485 : CornerProof.Search := .done
def c29516 : Cut := ⟨29516,[(60131020892241743,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f29516 : AnnotatedLeaf := [⟨⟨27968955986600763,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13464250626575959,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨30624387424751212,[2, 7, 10, 1, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t29516 : CornerProof.Search := .done
def c29568 : Cut := ⟨29568,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-2224231298782277),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f29568 : AnnotatedLeaf := [⟨⟨14760434849696508,[9, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19543365231168943,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨37753793957062484,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t29568 : CornerProof.Search := .done
def c29599 : Cut := ⟨29599,[(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,6189958033024885),(-2039772595028460,-1359848396685640),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f29599 : AnnotatedLeaf := [⟨⟨27655579355658303,[2, 7, 10, 1, 11, 4, 0, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨4969598249741597,[0, 9, 2, 7, 10, 1, 11, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨39432416432528034,[2, 7, 10, 1, 11, 8, 5, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t29599 : CornerProof.Search := .done
def c29617 : Cut := ⟨29617,[(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(0,3537118876014220),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17187548426535867),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]⟩
def f29617 : AnnotatedLeaf := [⟨⟨5653052135285169,[4, 6, 0, 7, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11696363660251331,[2, 7, 10, 1, 11, 5, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨54708178242391435,[5, 9, 0, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t29617 : CornerProof.Search := .done
def c29618 : Cut := ⟨29618,[(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-14958332363542032),(15069044353181679,17180919848460318),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f29618 : AnnotatedLeaf := [⟨⟨4126009403873251,[0, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨37192115569699359,[2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30739469064355325,[5, 0, 7, 1, 11, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t29618 : CornerProof.Search := .done
def c29619 : Cut := ⟨29619,[(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-14958332363542032),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f29619 : AnnotatedLeaf := [⟨⟨4126009403873251,[0, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨37192115569699359,[2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30739469064355325,[5, 0, 7, 1, 11, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t29619 : CornerProof.Search := .done
def c29620 : Cut := ⟨29620,[(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-14958332363542032),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f29620 : AnnotatedLeaf := [⟨⟨4126009403873251,[0, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨37192115569699359,[2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30739469064355325,[5, 0, 7, 1, 11, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t29620 : CornerProof.Search := .done
def c29626 : Cut := ⟨29626,[(16506554754733027,18864634005409174),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-1076360310941549,0)]⟩
def f29626 : AnnotatedLeaf := [⟨⟨5363393356083450,[5, 0, 9, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨40756647043983252,[5, 9, 2, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25937553637861233,[2, 7, 1, 11, 4, 0, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t29626 : CornerProof.Search := .done
def c29627 : Cut := ⟨29627,[(56593902016227524,58951981266903670),(318340698841279812,339563412097365133),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(0,2719696793371278),(0,4305441243766194)]⟩
def f29627 : AnnotatedLeaf := [⟨⟨55160242006939511,[0, 6, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨59783591699883,[0, 2, 10, 1, 8, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16837568439288540,[0, 2, 10, 1, 5]⟩,.terminal⟩]
def t29627 : CornerProof.Search := .done
def cuts : List Cut := [c29427,c29428,c29433,c29434,c29436,c29437,c29442,c29450,c29485,c29516,c29568,c29599,c29617,c29618,c29619,c29620,c29626,c29627]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29427,t29427,c29427.box),(f29428,t29428,c29428.box),(f29433,t29433,c29433.box),(f29434,t29434,c29434.box),(f29436,t29436,c29436.box),(f29437,t29437,c29437.box),(f29442,t29442,c29442.box),(f29450,t29450,c29450.box),(f29485,t29485,c29485.box),(f29516,t29516,c29516.box),(f29568,t29568,c29568.box),(f29599,t29599,c29599.box),(f29617,t29617,c29617.box),(f29618,t29618,c29618.box),(f29619,t29619,c29619.box),(f29620,t29620,c29620.box),(f29626,t29626,c29626.box),(f29627,t29627,c29627.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29427 : FifthStrict.CornerKernel.rawCheck f29427 t29427 c29427.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29427 : StrictCut c29427 := physical c29427 f29427 t29427 check29427
theorem check29428 : FifthStrict.CornerKernel.rawCheck f29428 t29428 c29428.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29428 : StrictCut c29428 := physical c29428 f29428 t29428 check29428
theorem check29433 : FifthStrict.CornerKernel.rawCheck f29433 t29433 c29433.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29433 : StrictCut c29433 := physical c29433 f29433 t29433 check29433
theorem check29434 : FifthStrict.CornerKernel.rawCheck f29434 t29434 c29434.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29434 : StrictCut c29434 := physical c29434 f29434 t29434 check29434
theorem check29436 : FifthStrict.CornerKernel.rawCheck f29436 t29436 c29436.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29436 : StrictCut c29436 := physical c29436 f29436 t29436 check29436
theorem check29437 : FifthStrict.CornerKernel.rawCheck f29437 t29437 c29437.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29437 : StrictCut c29437 := physical c29437 f29437 t29437 check29437
theorem check29442 : FifthStrict.CornerKernel.rawCheck f29442 t29442 c29442.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29442 : StrictCut c29442 := physical c29442 f29442 t29442 check29442
theorem check29450 : FifthStrict.CornerKernel.rawCheck f29450 t29450 c29450.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29450 : StrictCut c29450 := physical c29450 f29450 t29450 check29450
theorem check29485 : FifthStrict.CornerKernel.rawCheck f29485 t29485 c29485.box = true := check_of_batch batchCheckOK 8 rfl
theorem area29485 : StrictCut c29485 := physical c29485 f29485 t29485 check29485
theorem check29516 : FifthStrict.CornerKernel.rawCheck f29516 t29516 c29516.box = true := check_of_batch batchCheckOK 9 rfl
theorem area29516 : StrictCut c29516 := physical c29516 f29516 t29516 check29516
theorem check29568 : FifthStrict.CornerKernel.rawCheck f29568 t29568 c29568.box = true := check_of_batch batchCheckOK 10 rfl
theorem area29568 : StrictCut c29568 := physical c29568 f29568 t29568 check29568
theorem check29599 : FifthStrict.CornerKernel.rawCheck f29599 t29599 c29599.box = true := check_of_batch batchCheckOK 11 rfl
theorem area29599 : StrictCut c29599 := physical c29599 f29599 t29599 check29599
theorem check29617 : FifthStrict.CornerKernel.rawCheck f29617 t29617 c29617.box = true := check_of_batch batchCheckOK 12 rfl
theorem area29617 : StrictCut c29617 := physical c29617 f29617 t29617 check29617
theorem check29618 : FifthStrict.CornerKernel.rawCheck f29618 t29618 c29618.box = true := check_of_batch batchCheckOK 13 rfl
theorem area29618 : StrictCut c29618 := physical c29618 f29618 t29618 check29618
theorem check29619 : FifthStrict.CornerKernel.rawCheck f29619 t29619 c29619.box = true := check_of_batch batchCheckOK 14 rfl
theorem area29619 : StrictCut c29619 := physical c29619 f29619 t29619 check29619
theorem check29620 : FifthStrict.CornerKernel.rawCheck f29620 t29620 c29620.box = true := check_of_batch batchCheckOK 15 rfl
theorem area29620 : StrictCut c29620 := physical c29620 f29620 t29620 check29620
theorem check29626 : FifthStrict.CornerKernel.rawCheck f29626 t29626 c29626.box = true := check_of_batch batchCheckOK 16 rfl
theorem area29626 : StrictCut c29626 := physical c29626 f29626 t29626 check29626
theorem check29627 : FifthStrict.CornerKernel.rawCheck f29627 t29627 c29627.box = true := check_of_batch batchCheckOK 17 rfl
theorem area29627 : StrictCut c29627 := physical c29627 f29627 t29627 check29627
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29427
  · exact area29428
  · exact area29433
  · exact area29434
  · exact area29436
  · exact area29437
  · exact area29442
  · exact area29450
  · exact area29485
  · exact area29516
  · exact area29568
  · exact area29599
  · exact area29617
  · exact area29618
  · exact area29619
  · exact area29620
  · exact area29626
  · exact area29627
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0345

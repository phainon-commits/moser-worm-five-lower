import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0524
def c26395 : Cut := ⟨26395,[(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-12238635570170754,-10878787173485114),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f26395 : AnnotatedLeaf := [⟨⟨18812637980600154,[0, 2, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10286792749462151,[0, 2, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6808220395674118,[4, 7, 0, 2, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨36149942912191511,[4, 7, 0, 2, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t26395 : CornerProof.Search := .done
def c26398 : Cut := ⟨26398,[(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194),(-8159090380113836,0),(2152720621883097,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f26398 : AnnotatedLeaf := [⟨⟨19015011752470686,[0, 9, 8, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨9168343534953798,[4, 0, 9, 8, 5, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨20803365657899574,[0, 9, 2, 5, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23070873092603876,[0, 9, 8, 3, 10, 1, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t26398 : CornerProof.Search := .done
def c26410 : Cut := ⟨26410,[(0,4716158501352293),(113187804032455044,120262041784483484),(0,14148475504056880),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,0),(12916323731298582,13992684042240130),(-5439393586742557,0),(0,8610882487532388)]⟩
def f26410 : AnnotatedLeaf := [⟨⟨10701270264153728,[0, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3378603034526731,[9, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19551608063009495,[0, 2, 5, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨38426112676237981,[0, 1, 6, 4, 7]⟩,.terminal⟩]
def t26410 : CornerProof.Search := .done
def c26412 : Cut := ⟨26412,[(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(0,2719696793371278),(7534522176590839,8610882487532388),(-5439393586742557,-4079545190056918),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f26412 : AnnotatedLeaf := [⟨⟨35880819075325340,[0, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7434423737555446,[0, 2, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7949820002882764,[0, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨20792531222164385,[0, 8, 2, 5, 3, 1, 11, 4, 7, 12]⟩,(.cut 3 8 true (.side 3 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t26412 : CornerProof.Search := .done
def c26418 : Cut := ⟨26418,[(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(0,679924198342819),(7534522176590839,8610882487532388),(-4759469388399738,-4079545190056918),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f26418 : AnnotatedLeaf := [⟨⟨39274257763051602,[0, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5684582598565709,[0, 2, 3, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5865066839800061,[0, 8, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨21233686836510562,[0, 8, 2, 5, 3, 10, 1, 11, 4, 7, 12]⟩,(.cut 3 8 true (.side 3 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩]
def t26418 : CornerProof.Search := .done
def c26454 : Cut := ⟨26454,[(9432317002704587,18864634005409174),(148558992792597245,152096111668611465),(14148475504056880,21222713256085320),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f26454 : AnnotatedLeaf := [⟨⟨11745066223394996,[0, 9, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨31601835367052179,[0, 9, 8, 3, 11, 4]⟩,.terminal⟩,⟨⟨7362856768878041,[0, 9, 2, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨21347835678602718,[0, 9, 2, 1, 4, 7]⟩,(.rotate 2 .terminal)⟩]
def t26454 : CornerProof.Search := .done
def c26456 : Cut := ⟨26456,[(14148475504056880,16506554754733027),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(0,1359848396685639),(2959990855089258,3229080932824645),(-5439393586742557,-2719696793371279),(4305441243766194,4574531321501581),(-2719696793371279,-1359848396685640),(0,2152720621883097)]⟩
def f26456 : AnnotatedLeaf := [⟨⟨8696293290494266,[2, 10, 1, 4, 7, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17174477106919792,[0, 9, 2, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29181149518078462,[0, 9, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨17005674122435414,[0, 9, 2, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 9 true) (.cut 2 6 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t26456 : CornerProof.Search := .done
def c26457 : Cut := ⟨26457,[(14148475504056880,16506554754733027),(134410517288540364,137947636164554584),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(3229080932824645,4305441243766194),(-2719696793371279,-1359848396685640),(4036351166030806,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]⟩
def f26457 : AnnotatedLeaf := [⟨⟨16353708756968070,[0, 9, 8, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨27094337239273284,[8, 10, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11339813749810003,[0, 9, 2, 3, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17269734291876577,[0, 9, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t26457 : CornerProof.Search := .done
def c26461 : Cut := ⟨26461,[(14148475504056880,16506554754733027),(137947636164554584,141484755040568805),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]⟩
def f26461 : AnnotatedLeaf := [⟨⟨16353708756968070,[0, 9, 8, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨27094337239273284,[8, 10, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11339813749810003,[0, 9, 2, 3, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17269734291876577,[0, 9, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t26461 : CornerProof.Search := .done
def c26463 : Cut := ⟨26463,[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(3537118876014220,10611356628042660),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]⟩
def f26463 : AnnotatedLeaf := [⟨⟨11845815361684042,[0, 9, 8, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11930991184831762,[0, 9, 8, 2, 10, 1, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨29838453990976046,[0, 9, 8, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨18442333500436084,[0, 2, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t26463 : CornerProof.Search := .done
def c26470 : Cut := ⟨26470,[(60720540704910780,61310060517579817),(208690013684838987,209132153544340764),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6727251943384680,-6458161865649292),(5439393586742556,7479166181771014),(-8072702332061615,-7803612254326228),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f26470 : AnnotatedLeaf := [⟨⟨22029230827974868,[0, 9, 2, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22005831493405338,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7258114794296089,[2, 8, 10, 1, 6, 12, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20764416922251640,[2, 10, 1, 4, 6, 12, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩]
def t26470 : CornerProof.Search := .done
def c26478 : Cut := ⟨26478,[(1179039625338073,2358079250676146),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(8072702332061613,8610882487532388),(12238635570170752,13598483966856391),(9687242798473936,10225422953944710),(0,4079545190056917),(1076360310941548,3229080932824645)]⟩
def f26478 : AnnotatedLeaf := [⟨⟨4879941885396597,[0, 2, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨15284678216549653,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨25897595494119340,[0, 9, 8, 5, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨25995378441862343,[0, 9, 8, 5, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t26478 : CornerProof.Search := .done
def c26485 : Cut := ⟨26485,[(4716158501352293,9432317002704587),(120262041784483484,141484755040568805),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(5381801554707742,6458161865649291)]⟩
def f26485 : AnnotatedLeaf := [⟨⟨21308243201252607,[0, 8, 1, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨19806187162651337,[0, 2, 3, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12789213041762554,[0, 9, 8, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18153950632261437,[0, 9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t26485 : CornerProof.Search := .done
def c26512 : Cut := ⟨26512,[(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f26512 : AnnotatedLeaf := [⟨⟨15362593645274707,[0, 7, 8, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨886631151743578,[0, 7, 8, 10, 3, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨23596728830810771,[0, 9, 7, 8, 1, 6, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨32211640410098878,[0, 9, 7, 8, 10, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t26512 : CornerProof.Search := .done
def c26517 : Cut := ⟨26517,[(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-5439393586742557,-4079545190056918),(4305441243766194,8610882487532388),(-8159090380113836,0),(4812496842068225,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]⟩
def f26517 : AnnotatedLeaf := [⟨⟨5038382334301593,[0, 2, 12, 1, 6, 4, 7, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23521352408182020,[0, 2, 5, 12, 1, 6, 4, 7, 10]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨22621979456212645,[0, 8, 12, 1, 9, 6, 4, 7, 10]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨20875879839231675,[0, 2, 5, 12, 1, 9, 4, 7, 10]⟩,(.cut 2 6 true (.side 12 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t26517 : CornerProof.Search := .done
def c26518 : Cut := ⟨26518,[(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,8842797190035550),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(0,2152720621883097)]⟩
def f26518 : AnnotatedLeaf := [⟨⟨27514975417539703,[0, 9, 2, 3, 10, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 3 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨21633349094094820,[4, 0, 8, 5, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8546562086200845,[0, 9, 8, 10, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14362707440092566,[0, 8, 5, 10, 11, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t26518 : CornerProof.Search := .done
def c26519 : Cut := ⟨26519,[(0,4716158501352293),(113187804032455044,141484755040568805),(17685594380071100,21222713256085320),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(0,2719696793371278),(4305441243766194,8610882487532388)]⟩
def f26519 : AnnotatedLeaf := [⟨⟨12647527072086117,[4, 0, 9, 3, 11]⟩,.terminal⟩,⟨⟨24520626393234275,[0, 9, 2, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10862511812950142,[0, 9, 1, 3, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24026928759657400,[0, 9, 3, 11, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t26519 : CornerProof.Search := .done
def c26521 : Cut := ⟨26521,[(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,2152720621883097)]⟩
def f26521 : AnnotatedLeaf := [⟨⟨27514975417539703,[0, 9, 2, 3, 10, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 3 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨21633349094094820,[4, 0, 8, 5, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8546562086200845,[0, 9, 8, 10, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14362707440092566,[0, 8, 5, 10, 11, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t26521 : CornerProof.Search := .done
def cuts : List Cut := [c26395,c26398,c26410,c26412,c26418,c26454,c26456,c26457,c26461,c26463,c26470,c26478,c26485,c26512,c26517,c26518,c26519,c26521]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26395,t26395,c26395.box),(f26398,t26398,c26398.box),(f26410,t26410,c26410.box),(f26412,t26412,c26412.box),(f26418,t26418,c26418.box),(f26454,t26454,c26454.box),(f26456,t26456,c26456.box),(f26457,t26457,c26457.box),(f26461,t26461,c26461.box),(f26463,t26463,c26463.box),(f26470,t26470,c26470.box),(f26478,t26478,c26478.box),(f26485,t26485,c26485.box),(f26512,t26512,c26512.box),(f26517,t26517,c26517.box),(f26518,t26518,c26518.box),(f26519,t26519,c26519.box),(f26521,t26521,c26521.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26395 : FifthStrict.CornerKernel.rawCheck f26395 t26395 c26395.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26395 : StrictCut c26395 := physical c26395 f26395 t26395 check26395
theorem check26398 : FifthStrict.CornerKernel.rawCheck f26398 t26398 c26398.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26398 : StrictCut c26398 := physical c26398 f26398 t26398 check26398
theorem check26410 : FifthStrict.CornerKernel.rawCheck f26410 t26410 c26410.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26410 : StrictCut c26410 := physical c26410 f26410 t26410 check26410
theorem check26412 : FifthStrict.CornerKernel.rawCheck f26412 t26412 c26412.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26412 : StrictCut c26412 := physical c26412 f26412 t26412 check26412
theorem check26418 : FifthStrict.CornerKernel.rawCheck f26418 t26418 c26418.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26418 : StrictCut c26418 := physical c26418 f26418 t26418 check26418
theorem check26454 : FifthStrict.CornerKernel.rawCheck f26454 t26454 c26454.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26454 : StrictCut c26454 := physical c26454 f26454 t26454 check26454
theorem check26456 : FifthStrict.CornerKernel.rawCheck f26456 t26456 c26456.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26456 : StrictCut c26456 := physical c26456 f26456 t26456 check26456
theorem check26457 : FifthStrict.CornerKernel.rawCheck f26457 t26457 c26457.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26457 : StrictCut c26457 := physical c26457 f26457 t26457 check26457
theorem check26461 : FifthStrict.CornerKernel.rawCheck f26461 t26461 c26461.box = true := check_of_batch batchCheckOK 8 rfl
theorem area26461 : StrictCut c26461 := physical c26461 f26461 t26461 check26461
theorem check26463 : FifthStrict.CornerKernel.rawCheck f26463 t26463 c26463.box = true := check_of_batch batchCheckOK 9 rfl
theorem area26463 : StrictCut c26463 := physical c26463 f26463 t26463 check26463
theorem check26470 : FifthStrict.CornerKernel.rawCheck f26470 t26470 c26470.box = true := check_of_batch batchCheckOK 10 rfl
theorem area26470 : StrictCut c26470 := physical c26470 f26470 t26470 check26470
theorem check26478 : FifthStrict.CornerKernel.rawCheck f26478 t26478 c26478.box = true := check_of_batch batchCheckOK 11 rfl
theorem area26478 : StrictCut c26478 := physical c26478 f26478 t26478 check26478
theorem check26485 : FifthStrict.CornerKernel.rawCheck f26485 t26485 c26485.box = true := check_of_batch batchCheckOK 12 rfl
theorem area26485 : StrictCut c26485 := physical c26485 f26485 t26485 check26485
theorem check26512 : FifthStrict.CornerKernel.rawCheck f26512 t26512 c26512.box = true := check_of_batch batchCheckOK 13 rfl
theorem area26512 : StrictCut c26512 := physical c26512 f26512 t26512 check26512
theorem check26517 : FifthStrict.CornerKernel.rawCheck f26517 t26517 c26517.box = true := check_of_batch batchCheckOK 14 rfl
theorem area26517 : StrictCut c26517 := physical c26517 f26517 t26517 check26517
theorem check26518 : FifthStrict.CornerKernel.rawCheck f26518 t26518 c26518.box = true := check_of_batch batchCheckOK 15 rfl
theorem area26518 : StrictCut c26518 := physical c26518 f26518 t26518 check26518
theorem check26519 : FifthStrict.CornerKernel.rawCheck f26519 t26519 c26519.box = true := check_of_batch batchCheckOK 16 rfl
theorem area26519 : StrictCut c26519 := physical c26519 f26519 t26519 check26519
theorem check26521 : FifthStrict.CornerKernel.rawCheck f26521 t26521 c26521.box = true := check_of_batch batchCheckOK 17 rfl
theorem area26521 : StrictCut c26521 := physical c26521 f26521 t26521 check26521
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26395
  · exact area26398
  · exact area26410
  · exact area26412
  · exact area26418
  · exact area26454
  · exact area26456
  · exact area26457
  · exact area26461
  · exact area26463
  · exact area26470
  · exact area26478
  · exact area26485
  · exact area26512
  · exact area26517
  · exact area26518
  · exact area26519
  · exact area26521
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0524

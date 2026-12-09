import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0545
def c29499 : Cut := ⟨29499,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-8159090380113836,-2719696793371279),(-6458161865649292,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f29499 : AnnotatedLeaf := [⟨⟨21515815188734451,[0, 2, 7, 10, 1, 11, 8, 5]⟩,.terminal⟩,⟨⟨643672832786598,[0, 2, 1, 11, 8, 5]⟩,.terminal⟩,⟨⟨28955385336839687,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20942720679567198,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t29499 : CornerProof.Search := .done
def c29507 : Cut := ⟨29507,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(4421398595017775,5305678314021330),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f29507 : AnnotatedLeaf := [⟨⟨11952490432704107,[0, 9, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13008980573859320,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨32075267266253286,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15020855765111221,[4, 0, 9, 6, 2, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t29507 : CornerProof.Search := .done
def c29519 : Cut := ⟨29519,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,1768559438007110),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,-769072862894625),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f29519 : AnnotatedLeaf := [⟨⟨11265738615196607,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15638040803433902,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20255263222984006,[2, 7, 10, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨24898551396313420,[2, 10, 1, 5, 12, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t29519 : CornerProof.Search := .done
def c29524 : Cut := ⟨29524,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-6458161865649292,-2219241310395150),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f29524 : AnnotatedLeaf := [⟨⟨15059554728334854,[9, 2, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨17352613207156745,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23355830157417947,[9, 6, 2, 7, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16289595945018388,[9, 6, 2, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t29524 : CornerProof.Search := .done
def c29535 : Cut := ⟨29535,[(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-1614540466412324,-1076360310941549),(-10198862975142295,-6799241983428197),(-3229080932824647,-1306578559285205),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f29535 : AnnotatedLeaf := [⟨⟨6850624985878121,[5, 0, 6, 2, 10, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨20123959350600976,[0, 9, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5035733064801844,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨40047276636646993,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t29535 : CornerProof.Search := .done
def c29545 : Cut := ⟨29545,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-8159090380113836,-7479166181771017),(-1614540466412324,-1076360310941549),(-10198862975142295,-6799241983428197),(-3229080932824647,-1246765712202142),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f29545 : AnnotatedLeaf := [⟨⟨14032723146630405,[0, 9, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2298084354188932,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨32680298815215453,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23046487721893145,[4, 0, 6, 2, 7, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t29545 : CornerProof.Search := .done
def c29550 : Cut := ⟨29550,[(60131020892241743,61310060517579817),(332489174345336692,337794852659358022),(4421398595017775,5305678314021330),(-3059658892542689,-2719696793371279),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f29550 : AnnotatedLeaf := [⟨⟨17597621348734280,[2, 7, 1, 11, 4, 12, 0, 9, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨20853087898998170,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1073983995605365,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨32532900794590118,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩]
def t29550 : CornerProof.Search := .done
def c29551 : Cut := ⟨29551,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(4421398595017775,5305678314021330),(-5439393586742557,-4759469388399738),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f29551 : AnnotatedLeaf := [⟨⟨1536855462510408,[0, 9, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20241441207353244,[0, 9, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28245662307884221,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22033635060180060,[4, 0, 6, 2, 10, 1, 11, 8]⟩,(.rotate 4 .terminal)⟩]
def t29551 : CornerProof.Search := .done
def c29552 : Cut := ⟨29552,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-7479166181771017,-6799241983428197),(-2152720621883098,-1076360310941549),(-10878787173485114,-6799241983428197),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]⟩
def f29552 : AnnotatedLeaf := [⟨⟨2306453839131899,[4, 0, 2, 7, 10, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨36615815901560388,[0, 6, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18072335030801558,[5, 0, 6, 2, 10, 1, 11]⟩,(.rotate 4 .terminal)⟩,⟨⟨15062989266434089,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t29552 : CornerProof.Search := .done
def c29557 : Cut := ⟨29557,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-1359848396685640,-679924198342820),(-538180155470775,0)]⟩
def f29557 : AnnotatedLeaf := [⟨⟨29805457089283822,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10944918895104550,[2, 7, 1, 11, 8, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨20189746296756901,[2, 10, 1, 5, 12, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11117471756782662,[2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def t29557 : CornerProof.Search := .done
def c29558 : Cut := ⟨29558,[(60131020892241743,61310060517579817),(332489174345336692,337794852659358022),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-538180155470775,0)]⟩
def f29558 : AnnotatedLeaf := [⟨⟨28373707471194407,[2, 7, 10, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15192471070240834,[2, 7, 10, 1, 11, 3, 4, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16123082214173512,[2, 10, 1, 11, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12368333282319181,[0, 9, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩]
def t29558 : CornerProof.Search := .done
def c29562 : Cut := ⟨29562,[(61310060517579817,63668139768255964),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(-8159090380113836,-7479166181771017),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f29562 : AnnotatedLeaf := [⟨⟨6254581796611981,[0, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4846099531953526,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨29289166661787484,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨31667746047574943,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t29562 : CornerProof.Search := .done
def c29563 : Cut := ⟨29563,[(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-679924198342820,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-1076360310941549,0)]⟩
def f29563 : AnnotatedLeaf := [⟨⟨1129842104625002,[2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨32792712343436499,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8999325296268360,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨29135714293598073,[0, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t29563 : CornerProof.Search := .done
def c29578 : Cut := ⟨29578,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-9518938776799475,-6799241983428197),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(0,1076360310941548)]⟩
def f29578 : AnnotatedLeaf := [⟨⟨18117954405310974,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18301610765585923,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9378636759135077,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26259392107895960,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩]
def t29578 : CornerProof.Search := .done
def c29584 : Cut := ⟨29584,[(61310060517579817,62489100142917890),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-6119317785085377,-5439393586742557),(-4305441243766195,-3229080932824647),(-9518938776799475,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f29584 : AnnotatedLeaf := [⟨⟨13926247516997913,[5, 0, 9, 6, 2, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21132498641812422,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12760681922250043,[2, 7, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨24238165956867556,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t29584 : CornerProof.Search := .done
def c29588 : Cut := ⟨29588,[(61310060517579817,62489100142917890),(335142013502347357,337794852659358022),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-3767261088295421,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1359848396685640,-679924198342820),(-1614540466412324,-1076360310941549)]⟩
def f29588 : AnnotatedLeaf := [⟨⟨26926489450255473,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1059171115998988,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11762755509785245,[0, 9, 2, 7, 10, 1, 11, 3, 4]⟩,.terminal⟩,⟨⟨32309177961888228,[2, 7, 10, 1, 11, 5, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t29588 : CornerProof.Search := .done
def c29589 : Cut := ⟨29589,[(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-6119317785085377,-5439393586742557),(-4305441243766195,-3229080932824647),(-9518938776799475,-5439393586742557),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f29589 : AnnotatedLeaf := [⟨⟨17361022976899317,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18775987038314266,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18340652885373975,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17579931137340375,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t29589 : CornerProof.Search := .done
def c29592 : Cut := ⟨29592,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1614540466412324)]⟩
def f29592 : AnnotatedLeaf := [⟨⟨12344738395807765,[9, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨21374532822368824,[9, 2, 7, 10, 1, 5, 0]⟩,.terminal⟩,⟨⟨15035896562887540,[2, 10, 1, 8, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23302426256863806,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩]
def t29592 : CornerProof.Search := .done
def cuts : List Cut := [c29499,c29507,c29519,c29524,c29535,c29545,c29550,c29551,c29552,c29557,c29558,c29562,c29563,c29578,c29584,c29588,c29589,c29592]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29499,t29499,c29499.box),(f29507,t29507,c29507.box),(f29519,t29519,c29519.box),(f29524,t29524,c29524.box),(f29535,t29535,c29535.box),(f29545,t29545,c29545.box),(f29550,t29550,c29550.box),(f29551,t29551,c29551.box),(f29552,t29552,c29552.box),(f29557,t29557,c29557.box),(f29558,t29558,c29558.box),(f29562,t29562,c29562.box),(f29563,t29563,c29563.box),(f29578,t29578,c29578.box),(f29584,t29584,c29584.box),(f29588,t29588,c29588.box),(f29589,t29589,c29589.box),(f29592,t29592,c29592.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29499 : FifthStrict.CornerKernel.rawCheck f29499 t29499 c29499.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29499 : StrictCut c29499 := physical c29499 f29499 t29499 check29499
theorem check29507 : FifthStrict.CornerKernel.rawCheck f29507 t29507 c29507.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29507 : StrictCut c29507 := physical c29507 f29507 t29507 check29507
theorem check29519 : FifthStrict.CornerKernel.rawCheck f29519 t29519 c29519.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29519 : StrictCut c29519 := physical c29519 f29519 t29519 check29519
theorem check29524 : FifthStrict.CornerKernel.rawCheck f29524 t29524 c29524.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29524 : StrictCut c29524 := physical c29524 f29524 t29524 check29524
theorem check29535 : FifthStrict.CornerKernel.rawCheck f29535 t29535 c29535.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29535 : StrictCut c29535 := physical c29535 f29535 t29535 check29535
theorem check29545 : FifthStrict.CornerKernel.rawCheck f29545 t29545 c29545.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29545 : StrictCut c29545 := physical c29545 f29545 t29545 check29545
theorem check29550 : FifthStrict.CornerKernel.rawCheck f29550 t29550 c29550.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29550 : StrictCut c29550 := physical c29550 f29550 t29550 check29550
theorem check29551 : FifthStrict.CornerKernel.rawCheck f29551 t29551 c29551.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29551 : StrictCut c29551 := physical c29551 f29551 t29551 check29551
theorem check29552 : FifthStrict.CornerKernel.rawCheck f29552 t29552 c29552.box = true := check_of_batch batchCheckOK 8 rfl
theorem area29552 : StrictCut c29552 := physical c29552 f29552 t29552 check29552
theorem check29557 : FifthStrict.CornerKernel.rawCheck f29557 t29557 c29557.box = true := check_of_batch batchCheckOK 9 rfl
theorem area29557 : StrictCut c29557 := physical c29557 f29557 t29557 check29557
theorem check29558 : FifthStrict.CornerKernel.rawCheck f29558 t29558 c29558.box = true := check_of_batch batchCheckOK 10 rfl
theorem area29558 : StrictCut c29558 := physical c29558 f29558 t29558 check29558
theorem check29562 : FifthStrict.CornerKernel.rawCheck f29562 t29562 c29562.box = true := check_of_batch batchCheckOK 11 rfl
theorem area29562 : StrictCut c29562 := physical c29562 f29562 t29562 check29562
theorem check29563 : FifthStrict.CornerKernel.rawCheck f29563 t29563 c29563.box = true := check_of_batch batchCheckOK 12 rfl
theorem area29563 : StrictCut c29563 := physical c29563 f29563 t29563 check29563
theorem check29578 : FifthStrict.CornerKernel.rawCheck f29578 t29578 c29578.box = true := check_of_batch batchCheckOK 13 rfl
theorem area29578 : StrictCut c29578 := physical c29578 f29578 t29578 check29578
theorem check29584 : FifthStrict.CornerKernel.rawCheck f29584 t29584 c29584.box = true := check_of_batch batchCheckOK 14 rfl
theorem area29584 : StrictCut c29584 := physical c29584 f29584 t29584 check29584
theorem check29588 : FifthStrict.CornerKernel.rawCheck f29588 t29588 c29588.box = true := check_of_batch batchCheckOK 15 rfl
theorem area29588 : StrictCut c29588 := physical c29588 f29588 t29588 check29588
theorem check29589 : FifthStrict.CornerKernel.rawCheck f29589 t29589 c29589.box = true := check_of_batch batchCheckOK 16 rfl
theorem area29589 : StrictCut c29589 := physical c29589 f29589 t29589 check29589
theorem check29592 : FifthStrict.CornerKernel.rawCheck f29592 t29592 c29592.box = true := check_of_batch batchCheckOK 17 rfl
theorem area29592 : StrictCut c29592 := physical c29592 f29592 t29592 check29592
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29499
  · exact area29507
  · exact area29519
  · exact area29524
  · exact area29535
  · exact area29545
  · exact area29550
  · exact area29551
  · exact area29552
  · exact area29557
  · exact area29558
  · exact area29562
  · exact area29563
  · exact area29578
  · exact area29584
  · exact area29588
  · exact area29589
  · exact area29592
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0545

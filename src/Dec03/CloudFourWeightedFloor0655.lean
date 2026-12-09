import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0655
def c20441 : Cut := ⟨20441,[(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(0,679924198342819),(-3229080932824647,-2959990855089260),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1529829446271345,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f20441 : AnnotatedLeaf := [⟨⟨8355103897374003,[0, 9, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨15520283706796368,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14932644731987434,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22069961094774431,[0, 9, 6, 2, 7, 1, 11, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨11179600606995698,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t20441 : CornerProof.Search := .done
def c20445 : Cut := ⟨20445,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-5381801554707744,-4843621399236970),(-4079545190056918,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f20445 : AnnotatedLeaf := [⟨⟨14083167325451142,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨22918570602646393,[2, 7, 10, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨3452168934670892,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨23847702332117357,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨7755984843042151,[0, 9, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t20445 : CornerProof.Search := .done
def c20448 : Cut := ⟨20448,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f20448 : AnnotatedLeaf := [⟨⟨30916211889870172,[0, 6, 2, 7, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨3791496510920068,[0, 9, 6, 2, 1, 11, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9639672041854431,[0, 9, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10793200128441418,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16917013466841844,[0, 9, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20448 : CornerProof.Search := .done
def c20449 : Cut := ⟨20449,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f20449 : AnnotatedLeaf := [⟨⟨4731526588338934,[0, 9, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨5585597508296789,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23817621625103550,[0, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11284603581546113,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26638244734642547,[0, 9, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩]
def t20449 : CornerProof.Search := .done
def c20457 : Cut := ⟨20457,[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,2719696793371278),(-4305441243766195,-3767261088295421),(-5439393586742557,-2719696793371279),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f20457 : AnnotatedLeaf := [⟨⟨11040956175574389,[0, 9, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨17988455109497350,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19344855802509853,[0, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨16860152081893561,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6823174868452779,[0, 9, 2, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t20457 : CornerProof.Search := .done
def c20459 : Cut := ⟨20459,[(61310060517579817,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4305441243766195,-4036351166030808),(-2719696793371279,-679924198342820),(-5650891632443131,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f20459 : AnnotatedLeaf := [⟨⟨6936881535671848,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9361398718522396,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨34377237756248194,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12379210172334757,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9002865855150739,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t20459 : CornerProof.Search := .done
def c20460 : Cut := ⟨20460,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-679924198342820,0),(-5381801554707744,-4305441243766195),(-4079545190056918,-1359848396685640),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f20460 : AnnotatedLeaf := [⟨⟨4591681321704665,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9786742312008853,[2, 7, 10, 1, 8, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨24006041592994855,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11205621768329920,[2, 7, 10, 1, 5, 0, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨22467507042889640,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20460 : CornerProof.Search := .done
def c20474 : Cut := ⟨20474,[(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]⟩
def f20474 : AnnotatedLeaf := [⟨⟨3795442889176690,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨321469824026937,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨34134535996217566,[0, 9, 6, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 8 true) .terminal .terminal))⟩,⟨⟨30641759646000001,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3164385682506740,[0, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t20474 : CornerProof.Search := .done
def c20475 : Cut := ⟨20475,[(61310060517579817,62489100142917890),(328952055469322472,332489174345336692),(5305678314021330,7074237752028440),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,0)]⟩
def f20475 : AnnotatedLeaf := [⟨⟨20525981678755444,[0, 2, 7, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨15948761235324740,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16708862784406558,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩,⟨⟨7660023742865218,[0, 9, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11213964596575974,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩]
def t20475 : CornerProof.Search := .done
def c20477 : Cut := ⟨20477,[(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1076360310941549,0)]⟩
def f20477 : AnnotatedLeaf := [⟨⟨32866450170053772,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨5284003191923619,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9035343590913263,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨21579711078364012,[0, 9, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3292086006673268,[0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20477 : CornerProof.Search := .done
def c20491 : Cut := ⟨20491,[(61899580330248853,62489100142917890),(327183496031315362,328952055469322472),(5305678314021330,5747818173523107),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-5381801554707744,-4665226972525389),(0,679924198342819),(-1076360310941549,0)]⟩
def f20491 : AnnotatedLeaf := [⟨⟨32866450170053772,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨5284003191923619,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9035343590913263,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨21579711078364012,[0, 9, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3292086006673268,[0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20491 : CornerProof.Search := .done
def c20502 : Cut := ⟨20502,[(56593902016227524,61310060517579817),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]⟩
def f20502 : AnnotatedLeaf := [⟨⟨2134524133833481,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36032679842418701,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13215691761530360,[0, 2, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9029142737680580,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11645555562464812,[0, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t20502 : CornerProof.Search := .done
def c20504 : Cut := ⟨20504,[(56593902016227524,61310060517579817),(316572139403272702,317456419122276257),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,4079545190056917),(-2152720621883098,0)]⟩
def f20504 : AnnotatedLeaf := [⟨⟨15818919255765831,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19980960478914954,[2, 7, 10, 1, 4, 12, 0, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9149465003458805,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13418060673109020,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13690188626679324,[0, 6, 2, 1, 3, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t20504 : CornerProof.Search := .done
def c20522 : Cut := ⟨20522,[(61310060517579817,62489100142917890),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-5381801554707744,-4843621399236970),(0,679924198342819),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f20522 : AnnotatedLeaf := [⟨⟨16747519649286410,[0, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4689819364679405,[0, 2, 10, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨3019265720175234,[0, 9, 2, 7, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10984276176507313,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨36616713127279571,[0, 9, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t20522 : CornerProof.Search := .done
def c20530 : Cut := ⟨20530,[(61310060517579817,66026219018932111),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-5919981710178518,-5381801554707744),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f20530 : AnnotatedLeaf := [⟨⟨16747519649286410,[0, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4689819364679405,[0, 2, 10, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨3019265720175234,[0, 9, 2, 7, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10984276176507313,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨36616713127279571,[0, 9, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t20530 : CornerProof.Search := .done
def c20561 : Cut := ⟨20561,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-6458161865649292,-2167313725827658),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f20561 : AnnotatedLeaf := [⟨⟨2305114002534812,[0, 6, 2, 12, 1, 5, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21016316724180557,[0, 6, 2, 7, 12, 1, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13035941859417334,[0, 6, 2, 1, 8, 5, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22575122515101987,[2, 7, 1, 9, 8, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13125098936693244,[11, 6, 2, 7, 1, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t20561 : CornerProof.Search := .done
def c20574 : Cut := ⟨20574,[(64847179393594037,66026219018932111),(313035020527258482,318340698841279812),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(10878787173485113,11558711371827932),(-11839963420357035,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f20574 : AnnotatedLeaf := [⟨⟨7118856785342691,[0, 9, 2, 7, 10, 1, 3, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨8563042937884406,[0, 9, 2, 7, 1, 3, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20413268212473344,[0, 9, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22111843684506004,[0, 6, 2, 7, 3, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13850582417721488,[0, 7, 10, 3, 11, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t20574 : CornerProof.Search := .done
def c20591 : Cut := ⟨20591,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f20591 : AnnotatedLeaf := [⟨⟨13668279312729498,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4073110482938127,[4, 0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨27412905952185191,[4, 0, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨8129713363715700,[0, 6, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal (.cut 1 3 true (.side 1 true) .terminal (.cut 0 4 true (.side 12 true) .terminal .terminal)))⟩,⟨⟨18773584926359418,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t20591 : CornerProof.Search := .done
def cuts : List Cut := [c20441,c20445,c20448,c20449,c20457,c20459,c20460,c20474,c20475,c20477,c20491,c20502,c20504,c20522,c20530,c20561,c20574,c20591]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20441,t20441,c20441.box),(f20445,t20445,c20445.box),(f20448,t20448,c20448.box),(f20449,t20449,c20449.box),(f20457,t20457,c20457.box),(f20459,t20459,c20459.box),(f20460,t20460,c20460.box),(f20474,t20474,c20474.box),(f20475,t20475,c20475.box),(f20477,t20477,c20477.box),(f20491,t20491,c20491.box),(f20502,t20502,c20502.box),(f20504,t20504,c20504.box),(f20522,t20522,c20522.box),(f20530,t20530,c20530.box),(f20561,t20561,c20561.box),(f20574,t20574,c20574.box),(f20591,t20591,c20591.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20441 : FifthStrict.CornerKernel.rawCheck f20441 t20441 c20441.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20441 : StrictCut c20441 := physical c20441 f20441 t20441 check20441
theorem check20445 : FifthStrict.CornerKernel.rawCheck f20445 t20445 c20445.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20445 : StrictCut c20445 := physical c20445 f20445 t20445 check20445
theorem check20448 : FifthStrict.CornerKernel.rawCheck f20448 t20448 c20448.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20448 : StrictCut c20448 := physical c20448 f20448 t20448 check20448
theorem check20449 : FifthStrict.CornerKernel.rawCheck f20449 t20449 c20449.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20449 : StrictCut c20449 := physical c20449 f20449 t20449 check20449
theorem check20457 : FifthStrict.CornerKernel.rawCheck f20457 t20457 c20457.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20457 : StrictCut c20457 := physical c20457 f20457 t20457 check20457
theorem check20459 : FifthStrict.CornerKernel.rawCheck f20459 t20459 c20459.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20459 : StrictCut c20459 := physical c20459 f20459 t20459 check20459
theorem check20460 : FifthStrict.CornerKernel.rawCheck f20460 t20460 c20460.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20460 : StrictCut c20460 := physical c20460 f20460 t20460 check20460
theorem check20474 : FifthStrict.CornerKernel.rawCheck f20474 t20474 c20474.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20474 : StrictCut c20474 := physical c20474 f20474 t20474 check20474
theorem check20475 : FifthStrict.CornerKernel.rawCheck f20475 t20475 c20475.box = true := check_of_batch batchCheckOK 8 rfl
theorem area20475 : StrictCut c20475 := physical c20475 f20475 t20475 check20475
theorem check20477 : FifthStrict.CornerKernel.rawCheck f20477 t20477 c20477.box = true := check_of_batch batchCheckOK 9 rfl
theorem area20477 : StrictCut c20477 := physical c20477 f20477 t20477 check20477
theorem check20491 : FifthStrict.CornerKernel.rawCheck f20491 t20491 c20491.box = true := check_of_batch batchCheckOK 10 rfl
theorem area20491 : StrictCut c20491 := physical c20491 f20491 t20491 check20491
theorem check20502 : FifthStrict.CornerKernel.rawCheck f20502 t20502 c20502.box = true := check_of_batch batchCheckOK 11 rfl
theorem area20502 : StrictCut c20502 := physical c20502 f20502 t20502 check20502
theorem check20504 : FifthStrict.CornerKernel.rawCheck f20504 t20504 c20504.box = true := check_of_batch batchCheckOK 12 rfl
theorem area20504 : StrictCut c20504 := physical c20504 f20504 t20504 check20504
theorem check20522 : FifthStrict.CornerKernel.rawCheck f20522 t20522 c20522.box = true := check_of_batch batchCheckOK 13 rfl
theorem area20522 : StrictCut c20522 := physical c20522 f20522 t20522 check20522
theorem check20530 : FifthStrict.CornerKernel.rawCheck f20530 t20530 c20530.box = true := check_of_batch batchCheckOK 14 rfl
theorem area20530 : StrictCut c20530 := physical c20530 f20530 t20530 check20530
theorem check20561 : FifthStrict.CornerKernel.rawCheck f20561 t20561 c20561.box = true := check_of_batch batchCheckOK 15 rfl
theorem area20561 : StrictCut c20561 := physical c20561 f20561 t20561 check20561
theorem check20574 : FifthStrict.CornerKernel.rawCheck f20574 t20574 c20574.box = true := check_of_batch batchCheckOK 16 rfl
theorem area20574 : StrictCut c20574 := physical c20574 f20574 t20574 check20574
theorem check20591 : FifthStrict.CornerKernel.rawCheck f20591 t20591 c20591.box = true := check_of_batch batchCheckOK 17 rfl
theorem area20591 : StrictCut c20591 := physical c20591 f20591 t20591 check20591
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20441
  · exact area20445
  · exact area20448
  · exact area20449
  · exact area20457
  · exact area20459
  · exact area20460
  · exact area20474
  · exact area20475
  · exact area20477
  · exact area20491
  · exact area20502
  · exact area20504
  · exact area20522
  · exact area20530
  · exact area20561
  · exact area20574
  · exact area20591
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0655

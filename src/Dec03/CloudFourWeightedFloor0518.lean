import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0518
def c21489 : Cut := ⟨21489,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098),(-5439393586742557,-4759469388399738),(-4305441243766195,-2690900777353873),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]⟩
def f21489 : AnnotatedLeaf := [⟨⟨13754435119156135,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11680895849172743,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23628368983661584,[0, 9, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22993894085937472,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t21489 : CornerProof.Search := .done
def c21510 : Cut := ⟨21510,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,2652839157010665),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2176361997911000),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f21510 : AnnotatedLeaf := [⟨⟨19436111432533042,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨7412328357185530,[2, 1, 8, 5, 12, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨23744147906914142,[2, 10, 1, 5, 12, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21465006341295219,[0, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t21510 : CornerProof.Search := .done
def c21534 : Cut := ⟨21534,[(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-9518938776799475,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-1076360310941549,-538180155470775)]⟩
def f21534 : AnnotatedLeaf := [⟨⟨28985195448333375,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14517064447876701,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13126461401681313,[0, 9, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15428872740036545,[2, 7, 10, 1, 3, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t21534 : CornerProof.Search := .done
def c21541 : Cut := ⟨21541,[(62489100142917890,63078619955586927),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-7479166181771017,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-679924198342820),(-1076360310941549,0)]⟩
def f21541 : AnnotatedLeaf := [⟨⟨7342353515775700,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25772636266730352,[2, 7, 10, 1, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17982522337532354,[2, 7, 10, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨20960081917889529,[2, 7, 1, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t21541 : CornerProof.Search := .done
def c21596 : Cut := ⟨21596,[(56593902016227524,66026219018932111),(337794852659358022,339563412097365133),(0,10611356628042660),(4079545190056917,4759469388399736),(-6996342021120067,-6458161865649292),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-3229080932824647,0)]⟩
def f21596 : AnnotatedLeaf := [⟨⟨3724438773368154,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35608963463307552,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16418665363343936,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨16305526437908293,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩]
def t21596 : CornerProof.Search := .done
def c21606 : Cut := ⟨21606,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(0,679924198342819),(-3767261088295421,-3229080932824647),(-4759469388399738,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f21606 : AnnotatedLeaf := [⟨⟨14709844092374042,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24940824488258928,[2, 10, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15484540041677012,[0, 9, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16922385415617952,[0, 9, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t21606 : CornerProof.Search := .done
def c21620 : Cut := ⟨21620,[(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f21620 : AnnotatedLeaf := [⟨⟨14972322525568479,[2, 7, 10, 1, 8, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨17073322584351755,[2, 10, 1, 11, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨26865436780209393,[2, 7, 10, 1, 11, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13146512147798307,[0, 9, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩]
def t21620 : CornerProof.Search := .done
def c21623 : Cut := ⟨21623,[(60720540704910780,61310060517579817),(333373454064340247,334257733783343802),(3537118876014220,5305678314021330),(0,679924198342819),(-3767261088295421,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]⟩
def f21623 : AnnotatedLeaf := [⟨⟨14709844092374042,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24940824488258928,[2, 10, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15484540041677012,[0, 9, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16922385415617952,[0, 9, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t21623 : CornerProof.Search := .done
def c21626 : Cut := ⟨21626,[(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,10611356628042660),(2719696793371278,3399620991714097),(-6458161865649292,-5919981710178518),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]⟩
def f21626 : AnnotatedLeaf := [⟨⟨3503447644056242,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨39171361641219005,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23221814777895230,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6160969974757458,[0, 9, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t21626 : CornerProof.Search := .done
def c21633 : Cut := ⟨21633,[(63668139768255964,66026219018932111),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-10878787173485114,-2719696793371279),(-6458161865649292,-2152720621883098),(0,1359848396685639),(-1076360310941549,0)]⟩
def f21633 : AnnotatedLeaf := [⟨⟨3210460385834116,[0, 6, 2, 10, 1, 11, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨7607539649838946,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨18675738063530503,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨42563855938724368,[2, 7, 10, 1, 11, 5, 0, 9, 6]⟩,(.rotate 5 .terminal)⟩]
def t21633 : CornerProof.Search := .done
def c21635 : Cut := ⟨21635,[(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-6458161865649292,-5919981710178518),(679924198342819,1359848396685639),(-2152720621883098,0)]⟩
def f21635 : AnnotatedLeaf := [⟨⟨4082562565778458,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16978177593068887,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨38203898153094493,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨12792955725986097,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t21635 : CornerProof.Search := .done
def c21637 : Cut := ⟨21637,[(64847179393594037,65436699206263074),(337352712799856244,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f21637 : AnnotatedLeaf := [⟨⟨24424693380103008,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3538601878056367,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3753228448317285,[0, 9, 2, 7, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨40341070331451274,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t21637 : CornerProof.Search := .done
def c21646 : Cut := ⟨21646,[(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(7074237752028440,10611356628042660),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f21646 : AnnotatedLeaf := [⟨⟨3563464338509373,[0, 6, 2, 7, 1, 11, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨30522665747771043,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨2653425421481170,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨35318038530166347,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t21646 : CornerProof.Search := .done
def c21648 : Cut := ⟨21648,[(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(7074237752028440,10611356628042660),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f21648 : AnnotatedLeaf := [⟨⟨5281685886472950,[2, 7, 1, 11, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨29681864048105156,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨18814202855369875,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18279841247979953,[0, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t21648 : CornerProof.Search := .done
def c21670 : Cut := ⟨21670,[(61310060517579817,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-4843621399236970),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f21670 : AnnotatedLeaf := [⟨⟨29288928511439188,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨30436804615369094,[0, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4819314283097748,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7512546628021904,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t21670 : CornerProof.Search := .done
def c21674 : Cut := ⟨21674,[(61310060517579817,63668139768255964),(318340698841279812,321877817717294032),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-4843621399236970),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f21674 : AnnotatedLeaf := [⟨⟨29288928511439188,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨30436804615369094,[0, 2, 7, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨4819314283097748,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7512546628021904,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t21674 : CornerProof.Search := .done
def c21681 : Cut := ⟨21681,[(62489100142917890,63668139768255964),(316572139403272702,318340698841279812),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2039772595028458,2379734694199868),(-2152720621883098,-1076360310941549)]⟩
def f21681 : AnnotatedLeaf := [⟨⟨14273591291440953,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17951543480787777,[2, 7, 10, 3, 4, 12, 0, 9, 6]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨11902843843178729,[0, 9, 6, 2, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27929615422520475,[2, 7, 10, 3, 5, 12, 0, 9]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩]
def t21681 : CornerProof.Search := .done
def c21686 : Cut := ⟨21686,[(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f21686 : AnnotatedLeaf := [⟨⟨1708491463361982,[0, 9, 6, 2, 10, 1, 11, 8, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13909363918311669,[0, 6, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10541921236007125,[0, 9, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨45897817420247158,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t21686 : CornerProof.Search := .done
def cuts : List Cut := [c21489,c21510,c21534,c21541,c21596,c21606,c21620,c21623,c21626,c21633,c21635,c21637,c21646,c21648,c21670,c21674,c21681,c21686]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f21489,t21489,c21489.box),(f21510,t21510,c21510.box),(f21534,t21534,c21534.box),(f21541,t21541,c21541.box),(f21596,t21596,c21596.box),(f21606,t21606,c21606.box),(f21620,t21620,c21620.box),(f21623,t21623,c21623.box),(f21626,t21626,c21626.box),(f21633,t21633,c21633.box),(f21635,t21635,c21635.box),(f21637,t21637,c21637.box),(f21646,t21646,c21646.box),(f21648,t21648,c21648.box),(f21670,t21670,c21670.box),(f21674,t21674,c21674.box),(f21681,t21681,c21681.box),(f21686,t21686,c21686.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check21489 : FifthStrict.CornerKernel.rawCheck f21489 t21489 c21489.box = true := check_of_batch batchCheckOK 0 rfl
theorem area21489 : StrictCut c21489 := physical c21489 f21489 t21489 check21489
theorem check21510 : FifthStrict.CornerKernel.rawCheck f21510 t21510 c21510.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21510 : StrictCut c21510 := physical c21510 f21510 t21510 check21510
theorem check21534 : FifthStrict.CornerKernel.rawCheck f21534 t21534 c21534.box = true := check_of_batch batchCheckOK 2 rfl
theorem area21534 : StrictCut c21534 := physical c21534 f21534 t21534 check21534
theorem check21541 : FifthStrict.CornerKernel.rawCheck f21541 t21541 c21541.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21541 : StrictCut c21541 := physical c21541 f21541 t21541 check21541
theorem check21596 : FifthStrict.CornerKernel.rawCheck f21596 t21596 c21596.box = true := check_of_batch batchCheckOK 4 rfl
theorem area21596 : StrictCut c21596 := physical c21596 f21596 t21596 check21596
theorem check21606 : FifthStrict.CornerKernel.rawCheck f21606 t21606 c21606.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21606 : StrictCut c21606 := physical c21606 f21606 t21606 check21606
theorem check21620 : FifthStrict.CornerKernel.rawCheck f21620 t21620 c21620.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21620 : StrictCut c21620 := physical c21620 f21620 t21620 check21620
theorem check21623 : FifthStrict.CornerKernel.rawCheck f21623 t21623 c21623.box = true := check_of_batch batchCheckOK 7 rfl
theorem area21623 : StrictCut c21623 := physical c21623 f21623 t21623 check21623
theorem check21626 : FifthStrict.CornerKernel.rawCheck f21626 t21626 c21626.box = true := check_of_batch batchCheckOK 8 rfl
theorem area21626 : StrictCut c21626 := physical c21626 f21626 t21626 check21626
theorem check21633 : FifthStrict.CornerKernel.rawCheck f21633 t21633 c21633.box = true := check_of_batch batchCheckOK 9 rfl
theorem area21633 : StrictCut c21633 := physical c21633 f21633 t21633 check21633
theorem check21635 : FifthStrict.CornerKernel.rawCheck f21635 t21635 c21635.box = true := check_of_batch batchCheckOK 10 rfl
theorem area21635 : StrictCut c21635 := physical c21635 f21635 t21635 check21635
theorem check21637 : FifthStrict.CornerKernel.rawCheck f21637 t21637 c21637.box = true := check_of_batch batchCheckOK 11 rfl
theorem area21637 : StrictCut c21637 := physical c21637 f21637 t21637 check21637
theorem check21646 : FifthStrict.CornerKernel.rawCheck f21646 t21646 c21646.box = true := check_of_batch batchCheckOK 12 rfl
theorem area21646 : StrictCut c21646 := physical c21646 f21646 t21646 check21646
theorem check21648 : FifthStrict.CornerKernel.rawCheck f21648 t21648 c21648.box = true := check_of_batch batchCheckOK 13 rfl
theorem area21648 : StrictCut c21648 := physical c21648 f21648 t21648 check21648
theorem check21670 : FifthStrict.CornerKernel.rawCheck f21670 t21670 c21670.box = true := check_of_batch batchCheckOK 14 rfl
theorem area21670 : StrictCut c21670 := physical c21670 f21670 t21670 check21670
theorem check21674 : FifthStrict.CornerKernel.rawCheck f21674 t21674 c21674.box = true := check_of_batch batchCheckOK 15 rfl
theorem area21674 : StrictCut c21674 := physical c21674 f21674 t21674 check21674
theorem check21681 : FifthStrict.CornerKernel.rawCheck f21681 t21681 c21681.box = true := check_of_batch batchCheckOK 16 rfl
theorem area21681 : StrictCut c21681 := physical c21681 f21681 t21681 check21681
theorem check21686 : FifthStrict.CornerKernel.rawCheck f21686 t21686 c21686.box = true := check_of_batch batchCheckOK 17 rfl
theorem area21686 : StrictCut c21686 := physical c21686 f21686 t21686 check21686
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area21489
  · exact area21510
  · exact area21534
  · exact area21541
  · exact area21596
  · exact area21606
  · exact area21620
  · exact area21623
  · exact area21626
  · exact area21633
  · exact area21635
  · exact area21637
  · exact area21646
  · exact area21648
  · exact area21670
  · exact area21674
  · exact area21681
  · exact area21686
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0518

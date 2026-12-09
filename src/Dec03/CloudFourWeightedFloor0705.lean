import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0705
def c34593 : Cut := ⟨34593,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(2652839157010665,3537118876014220),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-10878787173485114,-10198862975142295),(-5381801554707744,-4305441243766195),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f34593 : AnnotatedLeaf := [⟨⟨26269181590650969,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨10549796410459531,[2, 7, 10, 1, 11, 8, 4, 12, 0, 6]⟩,(.rotate 9 .terminal)⟩,⟨⟨1837917494720424,[2, 7, 1, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12342614858511467,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21058083683585543,[6, 2, 7, 1, 11, 5, 12, 0]⟩,.terminal⟩]
def t34593 : CornerProof.Search := .done
def c34608 : Cut := ⟨34608,[(61899580330248853,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-679924198342820,0),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1210905349809243,-1076360310941549)]⟩
def f34608 : AnnotatedLeaf := [⟨⟨2382668080171027,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9892517167612377,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25780456677419108,[2, 7, 10, 1, 11, 5, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2929095083710681,[0, 9, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨31072857029014741,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t34608 : CornerProof.Search := .done
def c34611 : Cut := ⟨34611,[(61899580330248853,62489100142917890),(336026293221350912,337794852659358022),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-4305441243766195,-3767261088295421),(-6119317785085377,-5439393586742557),(-4843621399236970,-4305441243766195),(-1699810495857050,-1359848396685640),(-1210905349809243,-1076360310941549)]⟩
def f34611 : AnnotatedLeaf := [⟨⟨3603339858088583,[5, 0, 9, 6, 2, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11279232469264887,[5, 0, 9, 6, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨26348967839703655,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4940612212908099,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨25885441657962709,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t34611 : CornerProof.Search := .done
def c34617 : Cut := ⟨34617,[(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,6189958033024885),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-4079545190056918,-3399620991714099),(-1614540466412324,-1076360310941549)]⟩
def f34617 : AnnotatedLeaf := [⟨⟨13161084355040597,[0, 9, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨467840702705086,[0, 9, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨15820185107339214,[0, 9, 6, 2, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27488932550560322,[0, 9, 6, 2, 7, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨15119551322282714,[4, 0, 9, 6, 2, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t34617 : CornerProof.Search := .done
def c34623 : Cut := ⟨34623,[(63668139768255964,64847179393594037),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(-679924198342820,0),(-4305441243766195,-3767261088295421),(-3399620991714099,-2719696793371279),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-1210905349809243,-1076360310941549)]⟩
def f34623 : AnnotatedLeaf := [⟨⟨2382668080171027,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨9892517167612377,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25780456677419108,[2, 7, 10, 1, 11, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2929095083710681,[0, 9, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨31072857029014741,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t34623 : CornerProof.Search := .done
def c34639 : Cut := ⟨34639,[(56593902016227524,61310060517579817),(323646377155301142,325414936593308252),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-4574531321501583,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f34639 : AnnotatedLeaf := [⟨⟨18686338725733460,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2849564246701232,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24579903899871326,[0, 9, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2171969869209637,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23769817296412279,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t34639 : CornerProof.Search := .done
def c34652 : Cut := ⟨34652,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(6119317785085375,6799241983428195),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-4305441243766195,-4036351166030808),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f34652 : AnnotatedLeaf := [⟨⟨3932332282042168,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨465754779472876,[0, 9, 2, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨18011596405822631,[2, 1, 3, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨38667420011843322,[0, 9, 2, 1, 11, 3, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10980490558746937,[0, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t34652 : CornerProof.Search := .done
def c34662 : Cut := ⟨34662,[(60131020892241743,61310060517579817),(334699873642845579,335142013502347357),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]⟩
def f34662 : AnnotatedLeaf := [⟨⟨8221032889388688,[0, 2, 10, 1, 11, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨606646326964257,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨33478182217081182,[2, 7, 10, 1, 4, 5, 12, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8576929021279310,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21174803583214495,[2, 1, 4, 5, 0, 9, 6]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩]
def t34662 : CornerProof.Search := .done
def c34670 : Cut := ⟨34670,[(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-4574531321501583,-4305441243766195),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]⟩
def f34670 : AnnotatedLeaf := [⟨⟨4308414488519801,[2, 7, 10, 1, 4, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1121444658982297,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20368827452708488,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨27320299144915014,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18938608292802333,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t34670 : CornerProof.Search := .done
def c34691 : Cut := ⟨34691,[(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]⟩
def f34691 : AnnotatedLeaf := [⟨⟨13775911813001545,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18893500940571922,[0, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6587718681540912,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15867774248284871,[2, 7, 1, 11, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16932688354528683,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t34691 : CornerProof.Search := .done
def c34719 : Cut := ⟨34719,[(63078619955586927,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(5439393586742556,5779355685913965),(-6458161865649292,-4305441243766195),(-169981049585705,0),(-6727251943384680,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f34719 : AnnotatedLeaf := [⟨⟨9001120629224261,[0, 9, 6, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23925194773843304,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨977109190697132,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16922995472132073,[0, 9, 6, 2, 7, 1, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨21231173972031164,[0, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t34719 : CornerProof.Search := .done
def c34742 : Cut := ⟨34742,[(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(10198862975142293,10878787173485113),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(2719696793371278,3399620991714097),(-2421810699618486,-2152720621883098)]⟩
def f34742 : AnnotatedLeaf := [⟨⟨20083634860237400,[0, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨26755234057615607,[0, 9, 6, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19951638318326843,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1484617742058177,[2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3782469059689906,[0, 9, 6, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal)))⟩]
def t34742 : CornerProof.Search := .done
def c34764 : Cut := ⟨34764,[(66026219018932111,67205258644270184),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f34764 : AnnotatedLeaf := [⟨⟨13557885002551051,[0, 9, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2060214597926894,[0, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8605097928660903,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16835613101252340,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨30998783407536746,[0, 6, 2, 7, 1, 11, 3, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩]
def t34764 : CornerProof.Search := .done
def c34771 : Cut := ⟨34771,[(66026219018932111,68384298269608258),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,4079545190056917),(-2152720621883098,0)]⟩
def f34771 : AnnotatedLeaf := [⟨⟨22725587274249277,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨16717531296260458,[0, 9, 6, 7, 1, 3, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨14340951652822739,[0, 6, 2, 1, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨14078363547970176,[0, 6, 7, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4195160266625283,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t34771 : CornerProof.Search := .done
def c34811 : Cut := ⟨34811,[(16506554754733027,18864634005409174),(254672559073023850,268821034577080730),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]⟩
def f34811 : AnnotatedLeaf := [⟨⟨16569583059957765,[0, 2, 8, 1, 9, 5, 10]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨13756528882909566,[0, 2, 3, 1, 9, 5, 10]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨27368020817145380,[0, 2, 8, 12, 1, 4, 10]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨12261084777073010,[2, 12, 1, 5, 10, 6]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2102376500842211,[2, 8, 12, 1, 5, 10, 6]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t34811 : CornerProof.Search := .done
def c34842 : Cut := ⟨34842,[(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(215764251436867428,219301370312881648),(-16318180760227671,-13598483966856393),(-538180155470775,0),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(4305441243766194,5381801554707742)]⟩
def f34842 : AnnotatedLeaf := [⟨⟨18832384859843089,[0, 6, 2, 7, 12, 1, 10, 11]⟩,(.rotate 6 .terminal)⟩,⟨⟨7066211946603001,[10, 11, 0, 6, 2, 1, 9, 8]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨12613412340937583,[0, 6, 2, 12, 1, 8, 10, 11]⟩,(.rotate 7 .terminal)⟩,⟨⟨4388472200569782,[2, 7, 1, 8, 4, 11, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨29157112689974478,[11, 0, 6, 2, 7, 12, 1, 5]⟩,.terminal⟩]
def t34842 : CornerProof.Search := .done
def c34844 : Cut := ⟨34844,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(218417090593878093,219301370312881648),(-16318180760227671,-14958332363542032),(-538180155470775,0),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(4305441243766194,5381801554707742)]⟩
def f34844 : AnnotatedLeaf := [⟨⟨18832384859843089,[0, 6, 2, 7, 12, 1, 10, 11]⟩,(.rotate 6 .terminal)⟩,⟨⟨7066211946603001,[10, 11, 0, 6, 2, 1, 9, 8]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨12613412340937583,[0, 6, 2, 12, 1, 8, 10, 11]⟩,(.rotate 7 .terminal)⟩,⟨⟨4388472200569782,[2, 7, 1, 8, 4, 11, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨29157112689974478,[11, 0, 6, 2, 7, 12, 1, 5]⟩,.terminal⟩]
def t34844 : CornerProof.Search := .done
def c34855 : Cut := ⟨34855,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(218417090593878093,219301370312881648),(-16318180760227671,-13598483966856393),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4293270716133189,0),(-4079545190056918,-2719696793371279),(4305441243766194,4843621399236968)]⟩
def f34855 : AnnotatedLeaf := [⟨⟨18832384859843089,[0, 6, 2, 7, 12, 1, 10, 11]⟩,(.rotate 6 .terminal)⟩,⟨⟨7066211946603001,[10, 11, 0, 6, 2, 1, 9, 8]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨12613412340937583,[0, 6, 2, 12, 1, 8, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4388472200569782,[2, 7, 1, 8, 4, 11, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨29157112689974478,[11, 0, 6, 2, 7, 12, 1, 5]⟩,.terminal⟩]
def t34855 : CornerProof.Search := .done
def cuts : List Cut := [c34593,c34608,c34611,c34617,c34623,c34639,c34652,c34662,c34670,c34691,c34719,c34742,c34764,c34771,c34811,c34842,c34844,c34855]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f34593,t34593,c34593.box),(f34608,t34608,c34608.box),(f34611,t34611,c34611.box),(f34617,t34617,c34617.box),(f34623,t34623,c34623.box),(f34639,t34639,c34639.box),(f34652,t34652,c34652.box),(f34662,t34662,c34662.box),(f34670,t34670,c34670.box),(f34691,t34691,c34691.box),(f34719,t34719,c34719.box),(f34742,t34742,c34742.box),(f34764,t34764,c34764.box),(f34771,t34771,c34771.box),(f34811,t34811,c34811.box),(f34842,t34842,c34842.box),(f34844,t34844,c34844.box),(f34855,t34855,c34855.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check34593 : FifthStrict.CornerKernel.rawCheck f34593 t34593 c34593.box = true := check_of_batch batchCheckOK 0 rfl
theorem area34593 : StrictCut c34593 := physical c34593 f34593 t34593 check34593
theorem check34608 : FifthStrict.CornerKernel.rawCheck f34608 t34608 c34608.box = true := check_of_batch batchCheckOK 1 rfl
theorem area34608 : StrictCut c34608 := physical c34608 f34608 t34608 check34608
theorem check34611 : FifthStrict.CornerKernel.rawCheck f34611 t34611 c34611.box = true := check_of_batch batchCheckOK 2 rfl
theorem area34611 : StrictCut c34611 := physical c34611 f34611 t34611 check34611
theorem check34617 : FifthStrict.CornerKernel.rawCheck f34617 t34617 c34617.box = true := check_of_batch batchCheckOK 3 rfl
theorem area34617 : StrictCut c34617 := physical c34617 f34617 t34617 check34617
theorem check34623 : FifthStrict.CornerKernel.rawCheck f34623 t34623 c34623.box = true := check_of_batch batchCheckOK 4 rfl
theorem area34623 : StrictCut c34623 := physical c34623 f34623 t34623 check34623
theorem check34639 : FifthStrict.CornerKernel.rawCheck f34639 t34639 c34639.box = true := check_of_batch batchCheckOK 5 rfl
theorem area34639 : StrictCut c34639 := physical c34639 f34639 t34639 check34639
theorem check34652 : FifthStrict.CornerKernel.rawCheck f34652 t34652 c34652.box = true := check_of_batch batchCheckOK 6 rfl
theorem area34652 : StrictCut c34652 := physical c34652 f34652 t34652 check34652
theorem check34662 : FifthStrict.CornerKernel.rawCheck f34662 t34662 c34662.box = true := check_of_batch batchCheckOK 7 rfl
theorem area34662 : StrictCut c34662 := physical c34662 f34662 t34662 check34662
theorem check34670 : FifthStrict.CornerKernel.rawCheck f34670 t34670 c34670.box = true := check_of_batch batchCheckOK 8 rfl
theorem area34670 : StrictCut c34670 := physical c34670 f34670 t34670 check34670
theorem check34691 : FifthStrict.CornerKernel.rawCheck f34691 t34691 c34691.box = true := check_of_batch batchCheckOK 9 rfl
theorem area34691 : StrictCut c34691 := physical c34691 f34691 t34691 check34691
theorem check34719 : FifthStrict.CornerKernel.rawCheck f34719 t34719 c34719.box = true := check_of_batch batchCheckOK 10 rfl
theorem area34719 : StrictCut c34719 := physical c34719 f34719 t34719 check34719
theorem check34742 : FifthStrict.CornerKernel.rawCheck f34742 t34742 c34742.box = true := check_of_batch batchCheckOK 11 rfl
theorem area34742 : StrictCut c34742 := physical c34742 f34742 t34742 check34742
theorem check34764 : FifthStrict.CornerKernel.rawCheck f34764 t34764 c34764.box = true := check_of_batch batchCheckOK 12 rfl
theorem area34764 : StrictCut c34764 := physical c34764 f34764 t34764 check34764
theorem check34771 : FifthStrict.CornerKernel.rawCheck f34771 t34771 c34771.box = true := check_of_batch batchCheckOK 13 rfl
theorem area34771 : StrictCut c34771 := physical c34771 f34771 t34771 check34771
theorem check34811 : FifthStrict.CornerKernel.rawCheck f34811 t34811 c34811.box = true := check_of_batch batchCheckOK 14 rfl
theorem area34811 : StrictCut c34811 := physical c34811 f34811 t34811 check34811
theorem check34842 : FifthStrict.CornerKernel.rawCheck f34842 t34842 c34842.box = true := check_of_batch batchCheckOK 15 rfl
theorem area34842 : StrictCut c34842 := physical c34842 f34842 t34842 check34842
theorem check34844 : FifthStrict.CornerKernel.rawCheck f34844 t34844 c34844.box = true := check_of_batch batchCheckOK 16 rfl
theorem area34844 : StrictCut c34844 := physical c34844 f34844 t34844 check34844
theorem check34855 : FifthStrict.CornerKernel.rawCheck f34855 t34855 c34855.box = true := check_of_batch batchCheckOK 17 rfl
theorem area34855 : StrictCut c34855 := physical c34855 f34855 t34855 check34855
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area34593
  · exact area34608
  · exact area34611
  · exact area34617
  · exact area34623
  · exact area34639
  · exact area34652
  · exact area34662
  · exact area34670
  · exact area34691
  · exact area34719
  · exact area34742
  · exact area34764
  · exact area34771
  · exact area34811
  · exact area34842
  · exact area34844
  · exact area34855
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0705

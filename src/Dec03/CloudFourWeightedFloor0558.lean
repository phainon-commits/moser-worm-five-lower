import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0558
def c30970 : Cut := ⟨30970,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,1768559438007110),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f30970 : AnnotatedLeaf := [⟨⟨11940974920541880,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3376549324415605,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨29630159511421371,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨27109910281549078,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t30970 : CornerProof.Search := .done
def c30976 : Cut := ⟨30976,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-6458161865649292,-2152720621883098),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]⟩
def f30976 : AnnotatedLeaf := [⟨⟨16628899879133054,[9, 6, 2, 7, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18887972105496580,[9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18720211145879584,[9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17820510907418716,[2, 7, 1, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩]
def t30976 : CornerProof.Search := .done
def c30978 : Cut := ⟨30978,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-5381801554707744,-4305441243766195),(-10878787173485114,-6799241983428197),(-6458161865649292,-4305441243766195),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]⟩
def f30978 : AnnotatedLeaf := [⟨⟨18310479848734504,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨12426129682059020,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17311308136929542,[0, 9, 6, 2, 7, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨24009676370204869,[2, 7, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t30978 : CornerProof.Search := .done
def c30981 : Cut := ⟨30981,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-854610991625169),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]⟩
def f30981 : AnnotatedLeaf := [⟨⟨19061845206412655,[9, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨32685082325915362,[9, 6, 2, 7, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨2527636860123188,[9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17783029645476729,[9, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t30981 : CornerProof.Search := .done
def c30993 : Cut := ⟨30993,[(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-5919981710178518,-4305441243766195),(-10878787173485114,-8159090380113836),(-7114856587186127,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f30993 : AnnotatedLeaf := [⟨⟨7092448772203006,[0, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38276254103847992,[0, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13039554768164356,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13649336393712580,[0, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t30993 : CornerProof.Search := .done
def c30995 : Cut := ⟨30995,[(58951981266903670,59541501079572706),(332489174345336692,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-9518938776799475,-8159090380113836),(-3229080932824647,-2690900777353873),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f30995 : AnnotatedLeaf := [⟨⟨19850719496148904,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18811723425616624,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10546989767171753,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22848161348990653,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t30995 : CornerProof.Search := .done
def c30997 : Cut := ⟨30997,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-7479166181771017,-6799241983428197),(-2690900777353873,-2152720621883098),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f30997 : AnnotatedLeaf := [⟨⟨19850719496148904,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18811723425616624,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10546989767171753,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22848161348990653,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t30997 : CornerProof.Search := .done
def c30998 : Cut := ⟨30998,[(58951981266903670,60131020892241743),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-4305441243766195,-3767261088295421),(-9518938776799475,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-538180155470775,0)]⟩
def f30998 : AnnotatedLeaf := [⟨⟨19850719496148904,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18811723425616624,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10546989767171753,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22848161348990653,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t30998 : CornerProof.Search := .done
def c31015 : Cut := ⟨31015,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-8159090380113836,-5439393586742557),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-538180155470775,0)]⟩
def f31015 : AnnotatedLeaf := [⟨⟨24117060415892673,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4836545631732820,[2, 10, 1, 11, 8, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19159408378493842,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23944579611808599,[2, 7, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t31015 : CornerProof.Search := .done
def c31016 : Cut := ⟨31016,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3229080932824647),(-8159090380113836,-5439393586742557),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-538180155470775,0)]⟩
def f31016 : AnnotatedLeaf := [⟨⟨24117060415892673,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4836545631732820,[2, 10, 1, 11, 8, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19159408378493842,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23944579611808599,[2, 7, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t31016 : CornerProof.Search := .done
def c31018 : Cut := ⟨31018,[(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f31018 : AnnotatedLeaf := [⟨⟨9061858902986432,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3967667236488140,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨29560766649638400,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨29467301248814962,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31018 : CornerProof.Search := .done
def c31020 : Cut := ⟨31020,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,2652839157010665),(-2039772595028460,-1699810495857050),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f31020 : AnnotatedLeaf := [⟨⟨25915654208049156,[0, 2, 7, 1, 8, 5, 12]⟩,.terminal⟩,⟨⟨23798845361652305,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨21704079221502033,[12, 0, 6, 2, 10, 1, 3, 5]⟩,.terminal⟩,⟨⟨639015246724441,[12, 0, 6, 2, 10, 1, 8, 5]⟩,.terminal⟩]
def t31020 : CornerProof.Search := .done
def c31026 : Cut := ⟨31026,[(60131020892241743,61310060517579817),(332489174345336692,337794852659358022),(3537118876014220,4421398595017775),(-2039772595028460,-1359848396685640),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-538180155470775,0)]⟩
def f31026 : AnnotatedLeaf := [⟨⟨1698191909459979,[0, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7737914311684984,[2, 10, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27167700922093043,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 8 .terminal)⟩,⟨⟨35453786894689929,[2, 7, 10, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t31026 : CornerProof.Search := .done
def c31028 : Cut := ⟨31028,[(60131020892241743,61310060517579817),(334257733783343802,337794852659358022),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-4305441243766195,-3767261088295421),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f31028 : AnnotatedLeaf := [⟨⟨9061858902986432,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3967667236488140,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨29560766649638400,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨29467301248814962,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31028 : CornerProof.Search := .done
def c31029 : Cut := ⟨31029,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-2039772595028460,-1359848396685640),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]⟩
def f31029 : AnnotatedLeaf := [⟨⟨6577383532885646,[0, 9, 2, 10, 1, 8, 5, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨18388359768428290,[0, 9, 2, 1, 8, 5, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨33273159987356798,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨13818690749257200,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 7 .terminal)⟩]
def t31029 : CornerProof.Search := .done
def c31031 : Cut := ⟨31031,[(60720540704910780,61310060517579817),(333373454064340247,336026293221350912),(2652839157010665,3537118876014220),(-2379734694199870,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2039772595028460,-1699810495857050),(-807270233206162,-538180155470775)]⟩
def f31031 : AnnotatedLeaf := [⟨⟨25824781079171232,[12, 0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨14709926526261621,[12, 0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,.terminal⟩,⟨⟨3526563143762857,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨27996323288732224,[2, 7, 10, 1, 5, 12, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩]
def t31031 : CornerProof.Search := .done
def c31038 : Cut := ⟨31038,[(62489100142917890,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-7479166181771017,-6799241983428197),(-2690900777353873,-2152720621883098),(-9518938776799475,-8159090380113836),(-4305441243766195,-2449574130313327),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]⟩
def f31038 : AnnotatedLeaf := [⟨⟨20284681456325930,[9, 6, 2, 7, 1, 3, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16502243957862212,[9, 2, 7, 1, 11, 5, 0]⟩,.terminal⟩,⟨⟨10592926483370932,[5, 0, 9, 6, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24677742140368859,[2, 10, 1, 11, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t31038 : CornerProof.Search := .done
def c31043 : Cut := ⟨31043,[(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098),(-8159090380113836,-2719696793371279),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f31043 : AnnotatedLeaf := [⟨⟨32015499062863028,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14495802975568879,[2, 7, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6389667873534841,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19156624125961187,[2, 7, 1, 8, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t31043 : CornerProof.Search := .done
def cuts : List Cut := [c30970,c30976,c30978,c30981,c30993,c30995,c30997,c30998,c31015,c31016,c31018,c31020,c31026,c31028,c31029,c31031,c31038,c31043]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30970,t30970,c30970.box),(f30976,t30976,c30976.box),(f30978,t30978,c30978.box),(f30981,t30981,c30981.box),(f30993,t30993,c30993.box),(f30995,t30995,c30995.box),(f30997,t30997,c30997.box),(f30998,t30998,c30998.box),(f31015,t31015,c31015.box),(f31016,t31016,c31016.box),(f31018,t31018,c31018.box),(f31020,t31020,c31020.box),(f31026,t31026,c31026.box),(f31028,t31028,c31028.box),(f31029,t31029,c31029.box),(f31031,t31031,c31031.box),(f31038,t31038,c31038.box),(f31043,t31043,c31043.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30970 : FifthStrict.CornerKernel.rawCheck f30970 t30970 c30970.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30970 : StrictCut c30970 := physical c30970 f30970 t30970 check30970
theorem check30976 : FifthStrict.CornerKernel.rawCheck f30976 t30976 c30976.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30976 : StrictCut c30976 := physical c30976 f30976 t30976 check30976
theorem check30978 : FifthStrict.CornerKernel.rawCheck f30978 t30978 c30978.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30978 : StrictCut c30978 := physical c30978 f30978 t30978 check30978
theorem check30981 : FifthStrict.CornerKernel.rawCheck f30981 t30981 c30981.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30981 : StrictCut c30981 := physical c30981 f30981 t30981 check30981
theorem check30993 : FifthStrict.CornerKernel.rawCheck f30993 t30993 c30993.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30993 : StrictCut c30993 := physical c30993 f30993 t30993 check30993
theorem check30995 : FifthStrict.CornerKernel.rawCheck f30995 t30995 c30995.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30995 : StrictCut c30995 := physical c30995 f30995 t30995 check30995
theorem check30997 : FifthStrict.CornerKernel.rawCheck f30997 t30997 c30997.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30997 : StrictCut c30997 := physical c30997 f30997 t30997 check30997
theorem check30998 : FifthStrict.CornerKernel.rawCheck f30998 t30998 c30998.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30998 : StrictCut c30998 := physical c30998 f30998 t30998 check30998
theorem check31015 : FifthStrict.CornerKernel.rawCheck f31015 t31015 c31015.box = true := check_of_batch batchCheckOK 8 rfl
theorem area31015 : StrictCut c31015 := physical c31015 f31015 t31015 check31015
theorem check31016 : FifthStrict.CornerKernel.rawCheck f31016 t31016 c31016.box = true := check_of_batch batchCheckOK 9 rfl
theorem area31016 : StrictCut c31016 := physical c31016 f31016 t31016 check31016
theorem check31018 : FifthStrict.CornerKernel.rawCheck f31018 t31018 c31018.box = true := check_of_batch batchCheckOK 10 rfl
theorem area31018 : StrictCut c31018 := physical c31018 f31018 t31018 check31018
theorem check31020 : FifthStrict.CornerKernel.rawCheck f31020 t31020 c31020.box = true := check_of_batch batchCheckOK 11 rfl
theorem area31020 : StrictCut c31020 := physical c31020 f31020 t31020 check31020
theorem check31026 : FifthStrict.CornerKernel.rawCheck f31026 t31026 c31026.box = true := check_of_batch batchCheckOK 12 rfl
theorem area31026 : StrictCut c31026 := physical c31026 f31026 t31026 check31026
theorem check31028 : FifthStrict.CornerKernel.rawCheck f31028 t31028 c31028.box = true := check_of_batch batchCheckOK 13 rfl
theorem area31028 : StrictCut c31028 := physical c31028 f31028 t31028 check31028
theorem check31029 : FifthStrict.CornerKernel.rawCheck f31029 t31029 c31029.box = true := check_of_batch batchCheckOK 14 rfl
theorem area31029 : StrictCut c31029 := physical c31029 f31029 t31029 check31029
theorem check31031 : FifthStrict.CornerKernel.rawCheck f31031 t31031 c31031.box = true := check_of_batch batchCheckOK 15 rfl
theorem area31031 : StrictCut c31031 := physical c31031 f31031 t31031 check31031
theorem check31038 : FifthStrict.CornerKernel.rawCheck f31038 t31038 c31038.box = true := check_of_batch batchCheckOK 16 rfl
theorem area31038 : StrictCut c31038 := physical c31038 f31038 t31038 check31038
theorem check31043 : FifthStrict.CornerKernel.rawCheck f31043 t31043 c31043.box = true := check_of_batch batchCheckOK 17 rfl
theorem area31043 : StrictCut c31043 := physical c31043 f31043 t31043 check31043
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30970
  · exact area30976
  · exact area30978
  · exact area30981
  · exact area30993
  · exact area30995
  · exact area30997
  · exact area30998
  · exact area31015
  · exact area31016
  · exact area31018
  · exact area31020
  · exact area31026
  · exact area31028
  · exact area31029
  · exact area31031
  · exact area31038
  · exact area31043
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0558

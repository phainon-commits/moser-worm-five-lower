import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0576
def c32821 : Cut := ⟨32821,[(60131020892241743,61310060517579817),(330720614907329582,336026293221350912),(1768559438007110,3537118876014220),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]⟩
def f32821 : AnnotatedLeaf := [⟨⟨16684443025538994,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16794606692916811,[2, 10, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5675632535298458,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨32902911784173672,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 7 .terminal)⟩]
def t32821 : CornerProof.Search := .done
def c32822 : Cut := ⟨32822,[(60131020892241743,61310060517579817),(330720614907329582,336026293221350912),(1768559438007110,3537118876014220),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f32822 : AnnotatedLeaf := [⟨⟨21985423535809274,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18553269390495936,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23912666504475633,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7606234607147091,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t32822 : CornerProof.Search := .done
def c32835 : Cut := ⟨32835,[(60131020892241743,61310060517579817),(334257733783343802,337794852659358022),(3537118876014220,5305678314021330),(-3399620991714099,-3059658892542689),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]⟩
def f32835 : AnnotatedLeaf := [⟨⟨18079875713894898,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35465602538660482,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5742826235995999,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12769289549376554,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t32835 : CornerProof.Search := .done
def c32837 : Cut := ⟨32837,[(60131020892241743,61310060517579817),(334257733783343802,337794852659358022),(3537118876014220,5305678314021330),(-3059658892542689,-2719696793371279),(-3767261088295421,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]⟩
def f32837 : AnnotatedLeaf := [⟨⟨18079875713894898,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35465602538660482,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5742826235995999,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12769289549376554,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t32837 : CornerProof.Search := .done
def c32840 : Cut := ⟨32840,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195),(-1359848396685640,-679924198342820),(-538180155470775,0)]⟩
def f32840 : AnnotatedLeaf := [⟨⟨49990570465099078,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12851955822614050,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1437827213989415,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7777240536225391,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t32840 : CornerProof.Search := .done
def c32848 : Cut := ⟨32848,[(61015300611245298,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,4421398595017775),(-2039772595028460,-1359848396685640),(-4008748423770669,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3373006609428181),(-2209753644614165,-2039772595028460),(-807270233206162,-538180155470775)]⟩
def f32848 : AnnotatedLeaf := [⟨⟨19552455945166083,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19954305005812694,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨10892709338278877,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 8 .terminal)⟩,⟨⟨21658123748670280,[2, 7, 10, 1, 4, 12, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩]
def t32848 : CornerProof.Search := .done
def c32849 : Cut := ⟨32849,[(61015300611245298,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-3739583090885509,-3399620991714099),(-4305441243766195,-3767261088295421),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195),(-1359848396685640,-1274857871892788),(-1076360310941549,0)]⟩
def f32849 : AnnotatedLeaf := [⟨⟨8281101180642616,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14203912376366220,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4076436229133354,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨45496144251785745,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t32849 : CornerProof.Search := .done
def c32852 : Cut := ⟨32852,[(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f32852 : AnnotatedLeaf := [⟨⟨26234735178397078,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3177343580305413,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 8 .terminal)⟩,⟨⟨15966522767787982,[0, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26678992511437461,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t32852 : CornerProof.Search := .done
def c32858 : Cut := ⟨32858,[(61310060517579817,62489100142917890),(334257733783343802,339563412097365133),(5305678314021330,7074237752028440),(-3399620991714099,-2719696793371279),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195),(-2039772595028460,-1359848396685640),(-1614540466412324,-1076360310941549)]⟩
def f32858 : AnnotatedLeaf := [⟨⟨13468440271270296,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8903778385629052,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨17413085398638340,[0, 9, 6, 2, 7, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨32272289982390246,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t32858 : CornerProof.Search := .done
def c32859 : Cut := ⟨32859,[(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-3399620991714099,-2719696793371279),(-4305441243766195,-3767261088295421),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195),(-2039772595028460,-1359848396685640),(-1614540466412324,-1076360310941549)]⟩
def f32859 : AnnotatedLeaf := [⟨⟨31454382863110292,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13974906424984657,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨13781430632071316,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨12846874117761669,[2, 1, 11, 5, 0, 9, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t32859 : CornerProof.Search := .done
def c32860 : Cut := ⟨32860,[(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-1359848396685640,-679924198342820),(-3229080932824647,-2959990855089260),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,0)]⟩
def f32860 : AnnotatedLeaf := [⟨⟨26234735178397078,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3177343580305413,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨15966522767787982,[0, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26678992511437461,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t32860 : CornerProof.Search := .done
def c32864 : Cut := ⟨32864,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-538180155470775,0)]⟩
def f32864 : AnnotatedLeaf := [⟨⟨22382827457924552,[0, 9, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9993194082554614,[0, 9, 2, 1, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨909982496842110,[2, 7, 1, 11, 8, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨38771590000606659,[2, 7, 1, 11, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t32864 : CornerProof.Search := .done
def c32873 : Cut := ⟨32873,[(62489100142917890,63668139768255964),(336026293221350912,337794852659358022),(5305678314021330,6189958033024885),(-3399620991714099,-3059658892542689),(-4305441243766195,-3767261088295421),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195),(-2379734694199870,-2039772595028460),(-1345450388676937,-1076360310941549)]⟩
def f32873 : AnnotatedLeaf := [⟨⟨14710329184097105,[9, 6, 2, 7, 1, 11, 5, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17857715612314785,[2, 1, 11, 8, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨23059435367631362,[9, 6, 2, 7, 1, 4, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨16430113873884682,[9, 6, 2, 7, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩]
def t32873 : CornerProof.Search := .done
def c32874 : Cut := ⟨32874,[(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,6189958033024885),(-3059658892542689,-2719696793371279),(-4305441243766195,-3767261088295421),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195),(-2719696793371279,-2039772595028460),(-1614540466412324,-1076360310941549)]⟩
def f32874 : AnnotatedLeaf := [⟨⟨14710329184097105,[9, 6, 2, 7, 1, 11, 5, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17857715612314785,[2, 1, 11, 8, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨23059435367631362,[9, 6, 2, 7, 1, 4, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨16430113873884682,[9, 6, 2, 7, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩]
def t32874 : CornerProof.Search := .done
def c32875 : Cut := ⟨32875,[(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f32875 : AnnotatedLeaf := [⟨⟨18381397347519563,[0, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16629657492676769,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19286669079151445,[0, 9, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨17759870118580157,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t32875 : CornerProof.Search := .done
def c32894 : Cut := ⟨32894,[(2358079250676146,4716158501352293),(312813950597507593,313035020527258482),(7074237752028440,8842797190035550),(-19207858603184654,-19037877553598949),(9418152720738549,9687242798473936),(-12238635570170754,-11558711371827934),(12145849348199918,12916323731298582),(-5439393586742557,-4759469388399738),(1076360310941548,2152720621883097)]⟩
def f32894 : AnnotatedLeaf := [⟨⟨7992224808160354,[4, 12, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨14784071268510858,[4, 12, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨36889692801883531,[5, 2, 7, 10, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨12391605159373191,[2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t32894 : CornerProof.Search := .done
def c32905 : Cut := ⟨32905,[(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def f32905 : AnnotatedLeaf := [⟨⟨24556799424999703,[9, 2, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17601560503625991,[5, 12, 9, 1, 11]⟩,.terminal⟩,⟨⟨3438688832337321,[9, 0, 2, 7, 1, 11, 4, 6]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨26460545276964919,[9, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t32905 : CornerProof.Search := .done
def c32909 : Cut := ⟨32909,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-12238635570170754,-10878787173485114),(-2152720621883098,-1076360310941549),(-4759469388399738,-4419507289228328),(0,1076360310941548)]⟩
def f32909 : AnnotatedLeaf := [⟨⟨24500343308933759,[4, 12, 9, 6, 2, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨5164958487689259,[2, 7, 10, 1, 8, 4, 12, 9, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨27239473095929214,[9, 6, 2, 7, 1, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨15152819145375701,[2, 7, 1, 3, 4, 12, 9, 6]⟩,(.rotate 5 .terminal)⟩]
def t32909 : CornerProof.Search := .done
def cuts : List Cut := [c32821,c32822,c32835,c32837,c32840,c32848,c32849,c32852,c32858,c32859,c32860,c32864,c32873,c32874,c32875,c32894,c32905,c32909]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32821,t32821,c32821.box),(f32822,t32822,c32822.box),(f32835,t32835,c32835.box),(f32837,t32837,c32837.box),(f32840,t32840,c32840.box),(f32848,t32848,c32848.box),(f32849,t32849,c32849.box),(f32852,t32852,c32852.box),(f32858,t32858,c32858.box),(f32859,t32859,c32859.box),(f32860,t32860,c32860.box),(f32864,t32864,c32864.box),(f32873,t32873,c32873.box),(f32874,t32874,c32874.box),(f32875,t32875,c32875.box),(f32894,t32894,c32894.box),(f32905,t32905,c32905.box),(f32909,t32909,c32909.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32821 : FifthStrict.CornerKernel.rawCheck f32821 t32821 c32821.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32821 : StrictCut c32821 := physical c32821 f32821 t32821 check32821
theorem check32822 : FifthStrict.CornerKernel.rawCheck f32822 t32822 c32822.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32822 : StrictCut c32822 := physical c32822 f32822 t32822 check32822
theorem check32835 : FifthStrict.CornerKernel.rawCheck f32835 t32835 c32835.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32835 : StrictCut c32835 := physical c32835 f32835 t32835 check32835
theorem check32837 : FifthStrict.CornerKernel.rawCheck f32837 t32837 c32837.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32837 : StrictCut c32837 := physical c32837 f32837 t32837 check32837
theorem check32840 : FifthStrict.CornerKernel.rawCheck f32840 t32840 c32840.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32840 : StrictCut c32840 := physical c32840 f32840 t32840 check32840
theorem check32848 : FifthStrict.CornerKernel.rawCheck f32848 t32848 c32848.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32848 : StrictCut c32848 := physical c32848 f32848 t32848 check32848
theorem check32849 : FifthStrict.CornerKernel.rawCheck f32849 t32849 c32849.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32849 : StrictCut c32849 := physical c32849 f32849 t32849 check32849
theorem check32852 : FifthStrict.CornerKernel.rawCheck f32852 t32852 c32852.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32852 : StrictCut c32852 := physical c32852 f32852 t32852 check32852
theorem check32858 : FifthStrict.CornerKernel.rawCheck f32858 t32858 c32858.box = true := check_of_batch batchCheckOK 8 rfl
theorem area32858 : StrictCut c32858 := physical c32858 f32858 t32858 check32858
theorem check32859 : FifthStrict.CornerKernel.rawCheck f32859 t32859 c32859.box = true := check_of_batch batchCheckOK 9 rfl
theorem area32859 : StrictCut c32859 := physical c32859 f32859 t32859 check32859
theorem check32860 : FifthStrict.CornerKernel.rawCheck f32860 t32860 c32860.box = true := check_of_batch batchCheckOK 10 rfl
theorem area32860 : StrictCut c32860 := physical c32860 f32860 t32860 check32860
theorem check32864 : FifthStrict.CornerKernel.rawCheck f32864 t32864 c32864.box = true := check_of_batch batchCheckOK 11 rfl
theorem area32864 : StrictCut c32864 := physical c32864 f32864 t32864 check32864
theorem check32873 : FifthStrict.CornerKernel.rawCheck f32873 t32873 c32873.box = true := check_of_batch batchCheckOK 12 rfl
theorem area32873 : StrictCut c32873 := physical c32873 f32873 t32873 check32873
theorem check32874 : FifthStrict.CornerKernel.rawCheck f32874 t32874 c32874.box = true := check_of_batch batchCheckOK 13 rfl
theorem area32874 : StrictCut c32874 := physical c32874 f32874 t32874 check32874
theorem check32875 : FifthStrict.CornerKernel.rawCheck f32875 t32875 c32875.box = true := check_of_batch batchCheckOK 14 rfl
theorem area32875 : StrictCut c32875 := physical c32875 f32875 t32875 check32875
theorem check32894 : FifthStrict.CornerKernel.rawCheck f32894 t32894 c32894.box = true := check_of_batch batchCheckOK 15 rfl
theorem area32894 : StrictCut c32894 := physical c32894 f32894 t32894 check32894
theorem check32905 : FifthStrict.CornerKernel.rawCheck f32905 t32905 c32905.box = true := check_of_batch batchCheckOK 16 rfl
theorem area32905 : StrictCut c32905 := physical c32905 f32905 t32905 check32905
theorem check32909 : FifthStrict.CornerKernel.rawCheck f32909 t32909 c32909.box = true := check_of_batch batchCheckOK 17 rfl
theorem area32909 : StrictCut c32909 := physical c32909 f32909 t32909 check32909
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32821
  · exact area32822
  · exact area32835
  · exact area32837
  · exact area32840
  · exact area32848
  · exact area32849
  · exact area32852
  · exact area32858
  · exact area32859
  · exact area32860
  · exact area32864
  · exact area32873
  · exact area32874
  · exact area32875
  · exact area32894
  · exact area32905
  · exact area32909
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0576

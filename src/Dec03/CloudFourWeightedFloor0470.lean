import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0470
def c11985 : Cut := ⟨11985,[(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f11985 : AnnotatedLeaf := [⟨⟨7874994949063400,[0, 2, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨3797819268977205,[0, 9, 2, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27912942032051076,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨32471837787836253,[0, 9, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11985 : CornerProof.Search := .done
def c11986 : Cut := ⟨11986,[(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f11986 : AnnotatedLeaf := [⟨⟨7874994949063400,[0, 2, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨3797819268977205,[0, 9, 2, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27912942032051076,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨32471837787836253,[0, 9, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11986 : CornerProof.Search := .done
def c11998 : Cut := ⟨11998,[(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f11998 : AnnotatedLeaf := [⟨⟨10026437925621606,[0, 2, 10, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨14229238098654760,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨35546161739281390,[2, 10, 1, 11, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12255756274370178,[2, 7, 10, 1, 11, 8, 4, 12, 0, 9]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t11998 : CornerProof.Search := .done
def c12003 : Cut := ⟨12003,[(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(679924198342819,1019886297514229),(-3229080932824647,-2959990855089260),(-4079545190056918,-2719696793371279),(-4305441243766195,-3309242844464019),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f12003 : AnnotatedLeaf := [⟨⟨22641419703598755,[0, 9, 6, 2, 1, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨23259859337309670,[0, 9, 2, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9551101729478201,[2, 7, 1, 11, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16605213267541308,[0, 9, 2, 7, 1, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩]
def t12003 : CornerProof.Search := .done
def c12004 : Cut := ⟨12004,[(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(679924198342819,1019886297514229),(-3229080932824647,-2959990855089260),(-4079545190056918,-2719696793371279),(-4305441243766195,-3309242844464019),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f12004 : AnnotatedLeaf := [⟨⟨5346650707414536,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36391493370119137,[0, 9, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨17645300921960455,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12674149038433806,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩]
def t12004 : CornerProof.Search := .done
def c12006 : Cut := ⟨12006,[(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(0,3537118876014220),(679924198342819,1019886297514229),(-3229080932824647,-2959990855089260),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f12006 : AnnotatedLeaf := [⟨⟨4247107883203918,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨45340209528617442,[0, 2, 10, 1, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨10722514284027990,[0, 2, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11747762342078585,[0, 6, 2, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t12006 : CornerProof.Search := .done
def c12008 : Cut := ⟨12008,[(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(679924198342819,1019886297514229),(-3229080932824647,-2959990855089260),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f12008 : AnnotatedLeaf := [⟨⟨22641419703598755,[0, 9, 6, 2, 1, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨23259859337309670,[0, 9, 2, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9551101729478201,[2, 7, 1, 11, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16605213267541308,[0, 9, 2, 7, 1, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩]
def t12008 : CornerProof.Search := .done
def c12012 : Cut := ⟨12012,[(61310060517579817,62489100142917890),(336026293221350912,337794852659358022),(0,3537118876014220),(679924198342819,1019886297514229),(-3229080932824647,-2959990855089260),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f12012 : AnnotatedLeaf := [⟨⟨4247107883203918,[0, 2, 10, 1, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨45340209528617442,[0, 2, 10, 1, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨10722514284027990,[0, 2, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11747762342078585,[0, 6, 2, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t12012 : CornerProof.Search := .done
def c12019 : Cut := ⟨12019,[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-12916323731298583,-11839963420357035),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]⟩
def f12019 : AnnotatedLeaf := [⟨⟨9948111258792895,[0, 9, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨5077197104194425,[0, 9, 2, 1, 11, 5, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨9955538523248188,[0, 9, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨47076747151692426,[0, 9, 6, 7, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t12019 : CornerProof.Search := .done
def c12021 : Cut := ⟨12021,[(61310060517579817,63668139768255964),(312150740808254927,313035020527258482),(4421398595017775,5305678314021330),(15638256561884849,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f12021 : AnnotatedLeaf := [⟨⟨2632600848882628,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨70749820692983,[0, 9, 6, 2, 10, 3, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨51162631258143872,[0, 9, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨18191612110208451,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t12021 : CornerProof.Search := .done
def c12023 : Cut := ⟨12023,[(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]⟩
def f12023 : AnnotatedLeaf := [⟨⟨9948111258792895,[0, 9, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨5077197104194425,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9955538523248188,[0, 9, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨47076747151692426,[0, 9, 6, 7, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t12023 : CornerProof.Search := .done
def c12034 : Cut := ⟨12034,[(63078619955586927,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-12916323731298583,-11839963420357035),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]⟩
def f12034 : AnnotatedLeaf := [⟨⟨9948111258792895,[0, 9, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨5077197104194425,[0, 9, 2, 1, 11, 5, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨9955538523248188,[0, 9, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨47076747151692426,[0, 9, 6, 7, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t12034 : CornerProof.Search := .done
def c12039 : Cut := ⟨12039,[(63668139768255964,66026219018932111),(312150740808254927,313035020527258482),(4421398595017775,5305678314021330),(14958332363542030,15638256561884849),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f12039 : AnnotatedLeaf := [⟨⟨4965650862682605,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22824505417328753,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28032006713702964,[0, 9, 6, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16235431044213612,[0, 9, 2, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t12039 : CornerProof.Search := .done
def c12083 : Cut := ⟨12083,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f12083 : AnnotatedLeaf := [⟨⟨22050022664396519,[0, 9, 6, 2, 7, 1, 3, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14889874932156347,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20753958678471798,[0, 9, 6, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal)))⟩,⟨⟨14363737762903269,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t12083 : CornerProof.Search := .done
def c12086 : Cut := ⟨12086,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f12086 : AnnotatedLeaf := [⟨⟨22050022664396519,[0, 9, 6, 2, 7, 1, 3, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14889874932156347,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20753958678471798,[0, 9, 6, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal)))⟩,⟨⟨14363737762903269,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t12086 : CornerProof.Search := .done
def c12098 : Cut := ⟨12098,[(66026219018932111,68384298269608258),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-1076360310941549,0)]⟩
def f12098 : AnnotatedLeaf := [⟨⟨26541919557542607,[0, 2, 10, 1, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨11377936529133772,[0, 9, 6, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨3265640214585276,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨30872097736666279,[0, 9, 6, 7, 1, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t12098 : CornerProof.Search := .done
def c12114 : Cut := ⟨12114,[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f12114 : AnnotatedLeaf := [⟨⟨14125908719657561,[2, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨37509844846188473,[2, 7, 1, 3, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7597686919178078,[0, 9, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12824153552903822,[0, 9, 6, 2, 7, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t12114 : CornerProof.Search := .done
def c12128 : Cut := ⟨12128,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f12128 : AnnotatedLeaf := [⟨⟨7760361276532390,[0, 6, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12859084794333639,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19764055703448355,[0, 9, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨31674092263613549,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t12128 : CornerProof.Search := .done
def cuts : List Cut := [c11985,c11986,c11998,c12003,c12004,c12006,c12008,c12012,c12019,c12021,c12023,c12034,c12039,c12083,c12086,c12098,c12114,c12128]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11985,t11985,c11985.box),(f11986,t11986,c11986.box),(f11998,t11998,c11998.box),(f12003,t12003,c12003.box),(f12004,t12004,c12004.box),(f12006,t12006,c12006.box),(f12008,t12008,c12008.box),(f12012,t12012,c12012.box),(f12019,t12019,c12019.box),(f12021,t12021,c12021.box),(f12023,t12023,c12023.box),(f12034,t12034,c12034.box),(f12039,t12039,c12039.box),(f12083,t12083,c12083.box),(f12086,t12086,c12086.box),(f12098,t12098,c12098.box),(f12114,t12114,c12114.box),(f12128,t12128,c12128.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11985 : FifthStrict.CornerKernel.rawCheck f11985 t11985 c11985.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11985 : StrictCut c11985 := physical c11985 f11985 t11985 check11985
theorem check11986 : FifthStrict.CornerKernel.rawCheck f11986 t11986 c11986.box = true := check_of_batch batchCheckOK 1 rfl
theorem area11986 : StrictCut c11986 := physical c11986 f11986 t11986 check11986
theorem check11998 : FifthStrict.CornerKernel.rawCheck f11998 t11998 c11998.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11998 : StrictCut c11998 := physical c11998 f11998 t11998 check11998
theorem check12003 : FifthStrict.CornerKernel.rawCheck f12003 t12003 c12003.box = true := check_of_batch batchCheckOK 3 rfl
theorem area12003 : StrictCut c12003 := physical c12003 f12003 t12003 check12003
theorem check12004 : FifthStrict.CornerKernel.rawCheck f12004 t12004 c12004.box = true := check_of_batch batchCheckOK 4 rfl
theorem area12004 : StrictCut c12004 := physical c12004 f12004 t12004 check12004
theorem check12006 : FifthStrict.CornerKernel.rawCheck f12006 t12006 c12006.box = true := check_of_batch batchCheckOK 5 rfl
theorem area12006 : StrictCut c12006 := physical c12006 f12006 t12006 check12006
theorem check12008 : FifthStrict.CornerKernel.rawCheck f12008 t12008 c12008.box = true := check_of_batch batchCheckOK 6 rfl
theorem area12008 : StrictCut c12008 := physical c12008 f12008 t12008 check12008
theorem check12012 : FifthStrict.CornerKernel.rawCheck f12012 t12012 c12012.box = true := check_of_batch batchCheckOK 7 rfl
theorem area12012 : StrictCut c12012 := physical c12012 f12012 t12012 check12012
theorem check12019 : FifthStrict.CornerKernel.rawCheck f12019 t12019 c12019.box = true := check_of_batch batchCheckOK 8 rfl
theorem area12019 : StrictCut c12019 := physical c12019 f12019 t12019 check12019
theorem check12021 : FifthStrict.CornerKernel.rawCheck f12021 t12021 c12021.box = true := check_of_batch batchCheckOK 9 rfl
theorem area12021 : StrictCut c12021 := physical c12021 f12021 t12021 check12021
theorem check12023 : FifthStrict.CornerKernel.rawCheck f12023 t12023 c12023.box = true := check_of_batch batchCheckOK 10 rfl
theorem area12023 : StrictCut c12023 := physical c12023 f12023 t12023 check12023
theorem check12034 : FifthStrict.CornerKernel.rawCheck f12034 t12034 c12034.box = true := check_of_batch batchCheckOK 11 rfl
theorem area12034 : StrictCut c12034 := physical c12034 f12034 t12034 check12034
theorem check12039 : FifthStrict.CornerKernel.rawCheck f12039 t12039 c12039.box = true := check_of_batch batchCheckOK 12 rfl
theorem area12039 : StrictCut c12039 := physical c12039 f12039 t12039 check12039
theorem check12083 : FifthStrict.CornerKernel.rawCheck f12083 t12083 c12083.box = true := check_of_batch batchCheckOK 13 rfl
theorem area12083 : StrictCut c12083 := physical c12083 f12083 t12083 check12083
theorem check12086 : FifthStrict.CornerKernel.rawCheck f12086 t12086 c12086.box = true := check_of_batch batchCheckOK 14 rfl
theorem area12086 : StrictCut c12086 := physical c12086 f12086 t12086 check12086
theorem check12098 : FifthStrict.CornerKernel.rawCheck f12098 t12098 c12098.box = true := check_of_batch batchCheckOK 15 rfl
theorem area12098 : StrictCut c12098 := physical c12098 f12098 t12098 check12098
theorem check12114 : FifthStrict.CornerKernel.rawCheck f12114 t12114 c12114.box = true := check_of_batch batchCheckOK 16 rfl
theorem area12114 : StrictCut c12114 := physical c12114 f12114 t12114 check12114
theorem check12128 : FifthStrict.CornerKernel.rawCheck f12128 t12128 c12128.box = true := check_of_batch batchCheckOK 17 rfl
theorem area12128 : StrictCut c12128 := physical c12128 f12128 t12128 check12128
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11985
  · exact area11986
  · exact area11998
  · exact area12003
  · exact area12004
  · exact area12006
  · exact area12008
  · exact area12012
  · exact area12019
  · exact area12021
  · exact area12023
  · exact area12034
  · exact area12039
  · exact area12083
  · exact area12086
  · exact area12098
  · exact area12114
  · exact area12128
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0470

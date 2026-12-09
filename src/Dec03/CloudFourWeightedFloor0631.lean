import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0631
def c11897 : Cut := ⟨11897,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]⟩
def f11897 : AnnotatedLeaf := [⟨⟨2291493315821792,[4, 0, 2, 1, 11, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨21114499663628064,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13348947365781542,[0, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨17609447224895003,[0, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨17693206467801532,[4, 0, 6, 2, 10, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t11897 : CornerProof.Search := .done
def c11919 : Cut := ⟨11919,[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]⟩
def f11919 : AnnotatedLeaf := [⟨⟨13836962465434992,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22366088478829541,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4445349493329333,[0, 9, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4578674489043574,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26830519111290494,[2, 7, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t11919 : CornerProof.Search := .done
def c11929 : Cut := ⟨11929,[(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]⟩
def f11929 : AnnotatedLeaf := [⟨⟨6675743524517448,[0, 9, 2, 10, 1, 8, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨3040608606109124,[2, 1, 8, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6306383646984261,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨28975887869944977,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨27058970390372123,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩]
def t11929 : CornerProof.Search := .done
def c11945 : Cut := ⟨11945,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f11945 : AnnotatedLeaf := [⟨⟨26333377818961169,[4, 0, 9, 2, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7585013429551360,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨1309017275188807,[4, 0, 9, 6, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨20948830587074752,[5, 0, 9, 2, 10, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15881354927151845,[0, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩]
def t11945 : CornerProof.Search := .done
def c11955 : Cut := ⟨11955,[(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f11955 : AnnotatedLeaf := [⟨⟨3416953815455973,[0, 7, 2, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨36881263864820944,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7513748692805645,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨18210238512055709,[0, 9, 2, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6035389152789662,[0, 9, 7, 8, 1, 6, 12]⟩,(.rotate 4 .terminal)⟩]
def t11955 : CornerProof.Search := .done
def c11968 : Cut := ⟨11968,[(58951981266903670,61310060517579817),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-4843621399236970),(6119317785085375,6799241983428195),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f11968 : AnnotatedLeaf := [⟨⟨7785439048664924,[0, 9, 7, 1, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨8544810438145625,[0, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13950333214100988,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7424731198514117,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨34352280138502279,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t11968 : CornerProof.Search := .done
def c11973 : Cut := ⟨11973,[(58951981266903670,61310060517579817),(310382181370247816,311266461089251372),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-5381801554707744,-4843621399236970),(6119317785085375,6799241983428195),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f11973 : AnnotatedLeaf := [⟨⟨7785439048664924,[0, 9, 7, 1, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨8544810438145625,[0, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13950333214100988,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7424731198514117,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨34352280138502279,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t11973 : CornerProof.Search := .done
def c11977 : Cut := ⟨11977,[(58951981266903670,61310060517579817),(310824321229749594,311266461089251372),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-5112711476972357),(6119317785085375,6459279884256785),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]⟩
def f11977 : AnnotatedLeaf := [⟨⟨7785439048664924,[0, 9, 7, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8544810438145625,[0, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13950333214100988,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7424731198514117,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨34352280138502279,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t11977 : CornerProof.Search := .done
def c11978 : Cut := ⟨11978,[(58951981266903670,61310060517579817),(310824321229749594,311266461089251372),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-5112711476972357),(6459279884256785,6799241983428195),(-10573528867286299,-9065041326627117),(1359848396685639,2719696793371278),(-2152720621883098,-46017420704501)]⟩
def f11978 : AnnotatedLeaf := [⟨⟨7785439048664924,[0, 9, 7, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8544810438145625,[0, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13950333214100988,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7424731198514117,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨34352280138502279,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t11978 : CornerProof.Search := .done
def c11987 : Cut := ⟨11987,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(0,1359848396685639),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f11987 : AnnotatedLeaf := [⟨⟨24464982870599840,[5, 0, 6, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10812544483170858,[2, 10, 1, 11, 8, 5, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20504378863594485,[0, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4398853466085232,[0, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11876834354477519,[0, 9, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t11987 : CornerProof.Search := .done
def c12017 : Cut := ⟨12017,[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-11839963420357035,-10763603109415486),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]⟩
def f12017 : AnnotatedLeaf := [⟨⟨12995140183542080,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14651364454895869,[0, 9, 7, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11857828587589263,[7, 1, 11, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21264569114814462,[2, 1, 5, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨11288691697086260,[7, 3, 4, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩]
def t12017 : CornerProof.Search := .done
def c12077 : Cut := ⟨12077,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f12077 : AnnotatedLeaf := [⟨⟨410793498138793,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨22901661950835993,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨23788628891854419,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2250623545520172,[0, 9, 6, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal)))⟩,⟨⟨22705886151578555,[0, 9, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t12077 : CornerProof.Search := .done
def c12087 : Cut := ⟨12087,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]⟩
def f12087 : AnnotatedLeaf := [⟨⟨18621775481828010,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨9368607278803749,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24412072468095192,[0, 9, 6, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18796338173744466,[0, 9, 6, 2, 7, 1, 3, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨858800635456516,[0, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t12087 : CornerProof.Search := .done
def c12092 : Cut := ⟨12092,[(62489100142917890,63668139768255964),(335584153361849134,336026293221350912),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-6189071787913905,-5919981710178518),(2719696793371278,5439393586742556),(-6458161865649292,-6189071787913905),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f12092 : AnnotatedLeaf := [⟨⟨24632023326334051,[0, 9, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9181465718062920,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13935360568858296,[0, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13134074718836985,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11174669705835682,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t12092 : CornerProof.Search := .done
def c12134 : Cut := ⟨12134,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f12134 : AnnotatedLeaf := [⟨⟨5482767430494588,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14343978432060302,[0, 6, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨19990349098995899,[0, 9, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨15635321926295663,[0, 9, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨16605177150081482,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t12134 : CornerProof.Search := .done
def c12139 : Cut := ⟨12139,[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f12139 : AnnotatedLeaf := [⟨⟨47513768749806,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21376596573238667,[2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26978765532326498,[2, 7, 10, 1, 11, 4, 0, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15982410906795004,[0, 6, 2, 10, 1, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7672307256817959,[2, 10, 1, 8, 4, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t12139 : CornerProof.Search := .done
def c12151 : Cut := ⟨12151,[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f12151 : AnnotatedLeaf := [⟨⟨47513768749806,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21376596573238667,[2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26978765532326498,[2, 7, 10, 1, 11, 4, 0, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15982410906795004,[0, 6, 2, 10, 1, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7672307256817959,[2, 10, 1, 8, 4, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t12151 : CornerProof.Search := .done
def c12189 : Cut := ⟨12189,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,14148475504056880),(-19717801751941769,-19037877553598949),(-8610882487532389,-7534522176590841),(-17678029156913310,-16998104958570491),(-10225422953944712,-9687242798473938),(-5439393586742557,-1359848396685640),(-4305441243766195,-1076360310941549)]⟩
def f12189 : AnnotatedLeaf := [⟨⟨16206982434064044,[4, 9, 6, 2, 7, 1, 11, 3]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15659383701986567,[4, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1039916174990466,[4, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7107430698939978,[4, 0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 2 6 true (.side 6 true) .terminal (.cut 3 6 true (.side 4 true) .terminal .terminal))⟩,⟨⟨32043881027946879,[4, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t12189 : CornerProof.Search := .done
def cuts : List Cut := [c11897,c11919,c11929,c11945,c11955,c11968,c11973,c11977,c11978,c11987,c12017,c12077,c12087,c12092,c12134,c12139,c12151,c12189]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11897,t11897,c11897.box),(f11919,t11919,c11919.box),(f11929,t11929,c11929.box),(f11945,t11945,c11945.box),(f11955,t11955,c11955.box),(f11968,t11968,c11968.box),(f11973,t11973,c11973.box),(f11977,t11977,c11977.box),(f11978,t11978,c11978.box),(f11987,t11987,c11987.box),(f12017,t12017,c12017.box),(f12077,t12077,c12077.box),(f12087,t12087,c12087.box),(f12092,t12092,c12092.box),(f12134,t12134,c12134.box),(f12139,t12139,c12139.box),(f12151,t12151,c12151.box),(f12189,t12189,c12189.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11897 : FifthStrict.CornerKernel.rawCheck f11897 t11897 c11897.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11897 : StrictCut c11897 := physical c11897 f11897 t11897 check11897
theorem check11919 : FifthStrict.CornerKernel.rawCheck f11919 t11919 c11919.box = true := check_of_batch batchCheckOK 1 rfl
theorem area11919 : StrictCut c11919 := physical c11919 f11919 t11919 check11919
theorem check11929 : FifthStrict.CornerKernel.rawCheck f11929 t11929 c11929.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11929 : StrictCut c11929 := physical c11929 f11929 t11929 check11929
theorem check11945 : FifthStrict.CornerKernel.rawCheck f11945 t11945 c11945.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11945 : StrictCut c11945 := physical c11945 f11945 t11945 check11945
theorem check11955 : FifthStrict.CornerKernel.rawCheck f11955 t11955 c11955.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11955 : StrictCut c11955 := physical c11955 f11955 t11955 check11955
theorem check11968 : FifthStrict.CornerKernel.rawCheck f11968 t11968 c11968.box = true := check_of_batch batchCheckOK 5 rfl
theorem area11968 : StrictCut c11968 := physical c11968 f11968 t11968 check11968
theorem check11973 : FifthStrict.CornerKernel.rawCheck f11973 t11973 c11973.box = true := check_of_batch batchCheckOK 6 rfl
theorem area11973 : StrictCut c11973 := physical c11973 f11973 t11973 check11973
theorem check11977 : FifthStrict.CornerKernel.rawCheck f11977 t11977 c11977.box = true := check_of_batch batchCheckOK 7 rfl
theorem area11977 : StrictCut c11977 := physical c11977 f11977 t11977 check11977
theorem check11978 : FifthStrict.CornerKernel.rawCheck f11978 t11978 c11978.box = true := check_of_batch batchCheckOK 8 rfl
theorem area11978 : StrictCut c11978 := physical c11978 f11978 t11978 check11978
theorem check11987 : FifthStrict.CornerKernel.rawCheck f11987 t11987 c11987.box = true := check_of_batch batchCheckOK 9 rfl
theorem area11987 : StrictCut c11987 := physical c11987 f11987 t11987 check11987
theorem check12017 : FifthStrict.CornerKernel.rawCheck f12017 t12017 c12017.box = true := check_of_batch batchCheckOK 10 rfl
theorem area12017 : StrictCut c12017 := physical c12017 f12017 t12017 check12017
theorem check12077 : FifthStrict.CornerKernel.rawCheck f12077 t12077 c12077.box = true := check_of_batch batchCheckOK 11 rfl
theorem area12077 : StrictCut c12077 := physical c12077 f12077 t12077 check12077
theorem check12087 : FifthStrict.CornerKernel.rawCheck f12087 t12087 c12087.box = true := check_of_batch batchCheckOK 12 rfl
theorem area12087 : StrictCut c12087 := physical c12087 f12087 t12087 check12087
theorem check12092 : FifthStrict.CornerKernel.rawCheck f12092 t12092 c12092.box = true := check_of_batch batchCheckOK 13 rfl
theorem area12092 : StrictCut c12092 := physical c12092 f12092 t12092 check12092
theorem check12134 : FifthStrict.CornerKernel.rawCheck f12134 t12134 c12134.box = true := check_of_batch batchCheckOK 14 rfl
theorem area12134 : StrictCut c12134 := physical c12134 f12134 t12134 check12134
theorem check12139 : FifthStrict.CornerKernel.rawCheck f12139 t12139 c12139.box = true := check_of_batch batchCheckOK 15 rfl
theorem area12139 : StrictCut c12139 := physical c12139 f12139 t12139 check12139
theorem check12151 : FifthStrict.CornerKernel.rawCheck f12151 t12151 c12151.box = true := check_of_batch batchCheckOK 16 rfl
theorem area12151 : StrictCut c12151 := physical c12151 f12151 t12151 check12151
theorem check12189 : FifthStrict.CornerKernel.rawCheck f12189 t12189 c12189.box = true := check_of_batch batchCheckOK 17 rfl
theorem area12189 : StrictCut c12189 := physical c12189 f12189 t12189 check12189
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11897
  · exact area11919
  · exact area11929
  · exact area11945
  · exact area11955
  · exact area11968
  · exact area11973
  · exact area11977
  · exact area11978
  · exact area11987
  · exact area12017
  · exact area12077
  · exact area12087
  · exact area12092
  · exact area12134
  · exact area12139
  · exact area12151
  · exact area12189
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0631
